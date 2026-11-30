#!/usr/bin/env bun
/**
 * GPU-HW-42A: Assurance Hardening Verification
 * Closes Audit Defects 1A, 1D, and 2 with live Lean 4.35, redb cache, Clang 21, and NaN negative controls:
 *
 *  1. Defect 1A (Lean 4.35 Target-Proposition & Axiom Allowlist):
 *     - Positive control: real `noble-egglog-worker` + Lean 4.35 certifies `ngraph-i64/0` kernel.
 *     - Hostile `theorem egg_p1_bridge : True := True.intro` -> FAIL CLOSED (`E_LEAN_WRONG_PROPOSITION`).
 *     - Hostile wrong-equality theorem (`in_0 + in_1 = in_0 + in_1`) -> FAIL CLOSED (`E_LEAN_WRONG_PROPOSITION`).
 *     - Hostile custom `axiom fake` -> FAIL CLOSED (`E_LEAN_FORBIDDEN_AXIOM`).
 *     - Hostile `sorry` / `sorryAx` -> FAIL CLOSED (`E_LEAN_FORBIDDEN_AXIOM`).
 *     - Hostile `Classical.choice` -> FAIL CLOSED (`E_LEAN_FORBIDDEN_AXIOM`).
 *     - Hostile `#exit` directive bypass -> FAIL CLOSED (`E_LEAN_FORBIDDEN_DIRECTIVE`).
 *
 *  2. Defect 1D (Domain-Keyed F32 Cert Cache & `input_bounds` in `F32ErrorCertificate`):
 *     - Certify `x * x` on `--f32-bound -1:1` (cold PASS, cert carries `input_bounds`).
 *     - Re-run `--f32-bound -1:1` on SAME `--db` (warm `cache_hit: true`).
 *     - Run `--f32-bound -1e30:1e30` on SAME `--db` -> MUST MISS cache & FAIL CLOSED on FP32 overflow!
 *     - Run `--f32-bound -2:2` on SAME `--db` -> cold PASS with distinct `f32_domain_blake3` & `certificate_blake3`;
 *       both `[-1, 1]` and `[-2, 2]` subsequently hit their own cached certs!
 *
 *  3. Defect 2 (FP32 `eps` Validation + `NaN` Fail-Closed):
 *     - Rust certifier (`lower-rwkv7-layer`) on exact reviewer counterexample (`eps = 1e-46`, seed `2618`, `1 1 1 1`)
 *       -> FAIL CLOSED (`E_EPS_UNDERFLOW_F32`).
 *     - Compiled C runner (`emit_rwkv7_cpu_ref_c`) on valid `2618 1 1 1 1 1e-4 1` -> PASS (`exit 0`).
 *     - Compiled C runner on exact reviewer counterexample `2618 1 1 1 1 1e-46 1`
 *       -> FAIL CLOSED (`exit 2`, `E_EPS_UNDERFLOW_F32`).
 *     - Direct `NaN` injection into compiled C comparator -> FAIL CLOSED (`exit 1`, `nonfinite_count: 1`, `E_NONFINITE_OUTPUT`).
 *     - Defense-in-depth: `eps`-guard-bypassed copy on `2618 1 1 1 1 1e-46 1` -> comparator catches `0 * inf = NaN`
 *       and FAILS CLOSED (`exit 1`, `nonfinite_count >= 1`, `E_NONFINITE_OUTPUT`).
 */

import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const REPO_ROOT = path.resolve(import.meta.dir, '../..');
const TARGET_DIR = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target-hw42a';

function pickBin(envKey, candidates) {
  if (process.env[envKey] && fs.existsSync(process.env[envKey])) {
    return process.env[envKey];
  }
  for (const c of candidates) {
    if (fs.existsSync(c)) return c;
  }
  throw new Error(`Could not locate binary for ${envKey}; tried: ${candidates.join(', ')}`);
}

const LOWER_BIN = pickBin('NOBLE_GPU_LOWER_BIN', [
  `${TARGET_DIR}/release/noble-gpu-lower`,
  `${TARGET_DIR}/debug/noble-gpu-lower`,
]);
const CODEBASE_BIN = pickBin('NOBLE_CODEBASE_BIN', [
  `${TARGET_DIR}/release/noble-codebase`,
  '/home/brittonr/.cargo-target/release/noble-codebase',
]);
const WORKER_BIN = pickBin('NOBLE_EGGLOG_WORKER', [
  `${TARGET_DIR}/release/noble-egglog-worker`,
  '/home/brittonr/.cargo-target/release/noble-egglog-worker',
]);
const LEAN_BIN = pickBin('NOBLE_LEAN', [
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean',
]);
const CLANG_BIN = pickBin('NOBLE_CLANG_BIN', [
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang',
]);

function runCmd(bin, args, opts = {}) {
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 32 * 1024 * 1024,
    ...opts,
  });
  if (res.error) throw res.error;
  return res;
}

function makeMockWorker(dir, name, leanTheorem) {
  const p = path.join(dir, `mock_worker_${name}.sh`);
  const payload = JSON.stringify({
    schema: 'noble-egglog-worker/v1',
    status: 'ok',
    category: 'checked-candidate',
    lean_theorem: leanTheorem,
  });
  // Read stdin so parent write_all never hits EPIPE, then emit mock JSON.
  const script = `#!/usr/bin/env bash
cat >/dev/null
cat <<'__NOBLE_MOCK_EOF__'
${payload}
__NOBLE_MOCK_EOF__
`;
  fs.writeFileSync(p, script, { mode: 0o755 });
  return p;
}

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw42a-'));
const results = {};

try {
  const baseEnv = {
    ...process.env,
    CARGO_TARGET_DIR: TARGET_DIR,
    NOBLE_CODEBASE_BIN: CODEBASE_BIN,
    NOBLE_EGGLOG_WORKER: WORKER_BIN,
    NOBLE_LEAN: LEAN_BIN,
    NOBLE_CLANG_BIN: CLANG_BIN,
    // Keep certify-kernel focused on Lean 4.35 + NGRAPH-ERR-01 (no Alive2 required here)
    COMPILER_LAB_BIN: '',
    ALIVE_TV_BIN: '',
  };

  // =========================================================================
  // 1. Defect 1A: Lean 4.35 Target-Proposition & Axiom Allowlist Controls
  // =========================================================================
  {
    const i64NgPath = path.join(tmpDir, 'affine_i64.ngraph');
    fs.writeFileSync(
      i64NgPath,
      [
        'ngraph-ir/0 ngraph-i64/0',
        'subject authored-name hw42a_affine_i64',
        'slot input i64',
        'slot input i64',
        '%0 = input 0',
        '%1 = input 1',
        '%2 = const i64 2',
        '%3 = i64.add %0 %1',
        '%4 = i64.mul %3 %2',
        'out %4',
        '',
      ].join('\n'),
    );

    // 1A.1 Positive control with real egglog-worker + real Lean 4.35
    const posDb = path.join(tmpDir, 'pos_i64.redb');
    const posExport = path.join(tmpDir, 'pos_i64_export');
    const posRun = runCmd(
      LOWER_BIN,
      [
        'certify-kernel',
        i64NgPath,
        '--db',
        posDb,
        '--backend',
        'redb',
        '--workspace',
        REPO_ROOT,
        '--export-dir',
        posExport,
      ],
      { env: baseEnv },
    );
    assert.equal(
      posRun.status,
      0,
      `1A positive control failed:\nSTDOUT:\n${posRun.stdout}\nSTDERR:\n${posRun.stderr}`,
    );
    const posJson = JSON.parse(posRun.stdout.trim());
    assert.equal(posJson.status, 'ok');
    assert.equal(posJson.cache_hit, false);
    const leanMlirFile = posJson.exported_files['cert:lean_4_35_mlir'];
    assert.ok(leanMlirFile && fs.existsSync(leanMlirFile), 'exported Lean MLIR cert missing');
    const leanMlirSrc = fs.readFileSync(leanMlirFile, 'utf8');
    assert.ok(
      leanMlirSrc.includes('__noble_consumer_target_check') &&
        leanMlirSrc.includes('@_root_.egg_p1_bridge') &&
        leanMlirSrc.includes('#print axioms __noble_consumer_target_check'),
      'exported Lean cert missing consumer-owned verification footer',
    );

    // 1A.2..1A.7 Live negative controls against real Lean 4.35
    const hostileCases = [
      {
        name: 'true_intro',
        expectedErr: 'E_LEAN_WRONG_PROPOSITION',
        theorem: 'theorem egg_p1_bridge : True := True.intro\n',
      },
      {
        name: 'wrong_equality_expr',
        expectedErr: 'E_LEAN_WRONG_PROPOSITION',
        theorem:
          'theorem egg_p1_bridge (in_0 : BitVec 64) (in_1 : BitVec 64) : (in_0 + in_1) = (in_0 + in_1) := rfl\n',
      },
      {
        name: 'custom_axiom_fake',
        expectedErr: 'E_LEAN_FORBIDDEN_AXIOM',
        theorem: [
          'axiom fake : ∀ (in_0 : BitVec 64) (in_1 : BitVec 64), ((in_0 + in_1) * (BitVec.ofInt 64 (2))) = ((in_0 + in_1) * (BitVec.ofInt 64 (2)))',
          'theorem egg_p1_bridge (in_0 : BitVec 64) (in_1 : BitVec 64) : ((in_0 + in_1) * (BitVec.ofInt 64 (2))) = ((in_0 + in_1) * (BitVec.ofInt 64 (2))) := fake in_0 in_1',
          '',
        ].join('\n'),
      },
      {
        name: 'sorry_ax',
        expectedErr: 'E_LEAN_FORBIDDEN_AXIOM',
        theorem:
          'theorem egg_p1_bridge (in_0 : BitVec 64) (in_1 : BitVec 64) : ((in_0 + in_1) * (BitVec.ofInt 64 (2))) = ((in_0 + in_1) * (BitVec.ofInt 64 (2))) := sorry\n',
      },
      {
        name: 'classical_choice',
        expectedErr: 'E_LEAN_FORBIDDEN_AXIOM',
        theorem: [
          'theorem egg_p1_bridge (in_0 : BitVec 64) (in_1 : BitVec 64) : ((in_0 + in_1) * (BitVec.ofInt 64 (2))) = ((in_0 + in_1) * (BitVec.ofInt 64 (2))) :=',
          '  let _ : Unit := Classical.choice ⟨()⟩',
          '  rfl',
          '',
        ].join('\n'),
      },
      {
        name: 'exit_directive',
        expectedErr: 'E_LEAN_FORBIDDEN_DIRECTIVE',
        theorem: 'theorem egg_p1_bridge : True := True.intro\n#exit\n',
      },
    ];

    const hostileVerdicts = {};
    for (const hc of hostileCases) {
      const mockBin = makeMockWorker(tmpDir, hc.name, hc.theorem);
      const dbPath = path.join(tmpDir, `hostile_${hc.name}.redb`);
      const res = runCmd(
        LOWER_BIN,
        ['certify-kernel', i64NgPath, '--db', dbPath, '--backend', 'redb', '--workspace', REPO_ROOT],
        { env: { ...baseEnv, NOBLE_EGGLOG_WORKER: mockBin } },
      );
      assert.notEqual(
        res.status,
        0,
        `Hostile Lean attack '${hc.name}' MUST fail closed, but exited 0:\n${res.stdout}`,
      );
      const combined = `${res.stdout}\n${res.stderr}`;
      assert.ok(
        combined.includes(hc.expectedErr),
        `Hostile Lean attack '${hc.name}' expected ${hc.expectedErr}, got:\n${combined}`,
      );
      hostileVerdicts[hc.name] = { rejected: true, error_code: hc.expectedErr };
    }

    results.defect_1a_lean_target_and_axioms = {
      status: 'passed',
      positive_control_axioms: posJson.bundle.hardware_verdicts.lean_4_35_mlir,
      hostile_controls: hostileVerdicts,
    };
  }

  // =========================================================================
  // 2. Defect 1D: Domain-Keyed F32 Cert Cache (`[-1, 1]` vs `[-1e30, 1e30]`)
  // =========================================================================
  {
    const sqNgPath = path.join(tmpDir, 'sq_f32.ngraph');
    fs.writeFileSync(
      sqNgPath,
      [
        'ngraph-ir/0 ngraph-f32/0',
        'subject authored-name hw42a_sq_f32',
        'slot input f32',
        '%0 = input 0',
        '%1 = f32.mul %0 %0',
        'out %1',
        '',
      ].join('\n'),
    );
    const f32Db = path.join(tmpDir, 'f32_domain_cache.redb');
    const exp1 = path.join(tmpDir, 'f32_exp_1');
    const exp2 = path.join(tmpDir, 'f32_exp_2');

    // 1D.1 Cold certification on [-1, 1]
    const cold1 = runCmd(
      LOWER_BIN,
      [
        'certify-kernel',
        sqNgPath,
        '--db',
        f32Db,
        '--backend',
        'redb',
        '--workspace',
        REPO_ROOT,
        '--f32-bound',
        '-1:1',
        '--export-dir',
        exp1,
      ],
      { env: baseEnv },
    );
    assert.equal(cold1.status, 0, `1D cold [-1,1] failed:\n${cold1.stdout}\n${cold1.stderr}`);
    const jCold1 = JSON.parse(cold1.stdout.trim());
    assert.equal(jCold1.status, 'ok');
    assert.equal(jCold1.cache_hit, false);
    const cert1Path = jCold1.exported_files['cert:ngraph_err01_cert'];
    assert.ok(cert1Path && fs.existsSync(cert1Path), 'missing exported f32 cert for [-1,1]');
    const cert1 = JSON.parse(fs.readFileSync(cert1Path, 'utf8'));
    assert.deepEqual(cert1.input_bounds, [{ slot: 0, min_val: -1, max_val: 1 }]);
    assert.equal(cert1.input_relation.kind, 'exact-dyadic');
    assert.equal(cert1.certificate_blake3.length, 64);

    // 1D.2 Warm cache hit on [-1, 1]
    const warm1 = runCmd(
      LOWER_BIN,
      [
        'certify-kernel',
        sqNgPath,
        '--db',
        f32Db,
        '--backend',
        'redb',
        '--workspace',
        REPO_ROOT,
        '--f32-bound',
        '-1:1',
      ],
      { env: baseEnv },
    );
    assert.equal(warm1.status, 0, `1D warm [-1,1] failed:\n${warm1.stdout}\n${warm1.stderr}`);
    const jWarm1 = JSON.parse(warm1.stdout.trim());
    assert.equal(jWarm1.status, 'ok');
    assert.equal(jWarm1.cache_hit, true, 're-running [-1,1] MUST be a warm cache hit');
    assert.equal(jWarm1.bundle.bundle_blake3, jCold1.bundle.bundle_blake3);
    assert.equal(jWarm1.f32_domain_blake3, jCold1.f32_domain_blake3);

    // 1D.3 Attack: [-1e30, 1e30] on the SAME --db MUST MISS cache and FAIL CLOSED on FP32 overflow!
    const overflowRun = runCmd(
      LOWER_BIN,
      [
        'certify-kernel',
        sqNgPath,
        '--db',
        f32Db,
        '--backend',
        'redb',
        '--workspace',
        REPO_ROOT,
        '--f32-bound',
        '-1e30:1e30',
      ],
      { env: baseEnv },
    );
    assert.notEqual(
      overflowRun.status,
      0,
      `1D overflow [-1e30,1e30] on warm [-1,1] DB MUST FAIL CLOSED, got exit 0:\n${overflowRun.stdout}`,
    );
    const overflowOut = `${overflowRun.stdout}\n${overflowRun.stderr}`;
    assert.ok(
      overflowOut.includes('overflow'),
      `1D overflow [-1e30,1e30] expected overflow refusal, got:\n${overflowOut}`,
    );

    // 1D.4 Distinct valid domain [-2, 2] on SAME --db -> cold miss, distinct domain/cert hashes, independent warm hit
    const cold2 = runCmd(
      LOWER_BIN,
      [
        'certify-kernel',
        sqNgPath,
        '--db',
        f32Db,
        '--backend',
        'redb',
        '--workspace',
        REPO_ROOT,
        '--f32-bound',
        '-2:2',
        '--export-dir',
        exp2,
      ],
      { env: baseEnv },
    );
    assert.equal(cold2.status, 0, `1D cold [-2,2] failed:\n${cold2.stdout}\n${cold2.stderr}`);
    const jCold2 = JSON.parse(cold2.stdout.trim());
    assert.equal(jCold2.cache_hit, false, '[-2,2] MUST miss [-1,1] cache');
    assert.notEqual(jCold2.f32_domain_blake3, jCold1.f32_domain_blake3);
    const cert2 = JSON.parse(fs.readFileSync(jCold2.exported_files['cert:ngraph_err01_cert'], 'utf8'));
    assert.deepEqual(cert2.input_bounds, [{ slot: 0, min_val: -2, max_val: 2 }]);
    assert.notEqual(cert2.certificate_blake3, cert1.certificate_blake3);

    const warm1Again = runCmd(
      LOWER_BIN,
      [
        'certify-kernel',
        sqNgPath,
        '--db',
        f32Db,
        '--backend',
        'redb',
        '--workspace',
        REPO_ROOT,
        '--f32-bound',
        '-1:1',
      ],
      { env: baseEnv },
    );
    assert.equal(warm1Again.status, 0);
    assert.equal(JSON.parse(warm1Again.stdout.trim()).cache_hit, true);

    results.defect_1d_domain_keyed_f32_cache = {
      status: 'passed',
      cold_neg1_1_cache_hit: jCold1.cache_hit,
      warm_neg1_1_cache_hit: jWarm1.cache_hit,
      overflow_neg1e30_1e30_rejected: true,
      distinct_neg2_2_cache_hit: jCold2.cache_hit,
      domain_b3_neg1_1: jCold1.f32_domain_blake3.slice(0, 16),
      domain_b3_neg2_2: jCold2.f32_domain_blake3.slice(0, 16),
    };
  }

  // =========================================================================
  // 3. Defect 2: FP32 `eps` Validation + `NaN` Fail-Closed
  // =========================================================================
  {
    // 2.1 Rust certifier on exact audit counterexample (`2618 1 1 1 1 1e-46 1`)
    const badCfgReq = JSON.stringify({
      mode: 'lower-rwkv7-layer',
      seed: 2618,
      input_relation: { kind: 'exact-dyadic' },
      config: {
        seq_len: 1,
        d_model: 1,
        n_heads: 1,
        d_ffn: 1,
        eps: 1e-46,
        max_abs_x: 0.5,
        max_abs_w: 0.00390625,
        max_abs_gamma: 1.0,
      },
    });
    const rustBad = runCmd(LOWER_BIN, [], { input: badCfgReq });
    assert.notEqual(
      rustBad.status,
      0,
      `Rust certifier MUST reject eps=1e-46 fail-closed, got exit 0:\n${rustBad.stdout}`,
    );
    assert.ok(
      rustBad.stdout.includes('E_EPS_UNDERFLOW_F32'),
      `Rust certifier expected E_EPS_UNDERFLOW_F32, got:\n${rustBad.stdout}`,
    );

    // 2.2 Positive control: emit RWKV-7 layer bundle with valid eps=1e-4 and compile cpu_ref_driver_c
    const goodCfgReq = JSON.stringify({
      mode: 'lower-rwkv7-layer',
      seed: 2618,
      input_relation: { kind: 'exact-dyadic' },
      config: {
        seq_len: 1,
        d_model: 1,
        n_heads: 1,
        d_ffn: 1,
        eps: 1e-4,
        max_abs_x: 0.5,
        max_abs_w: 0.00390625,
        max_abs_gamma: 1.0,
      },
    });
    const rustGood = runCmd(LOWER_BIN, [], { input: goodCfgReq });
    assert.equal(rustGood.status, 0, `valid lower-rwkv7-layer failed:\n${rustGood.stdout}\n${rustGood.stderr}`);
    const bundleResp = JSON.parse(rustGood.stdout.trim());
    assert.equal(bundleResp.schema, 'noble-rwkv7-layer-bundle/v1');
    const cpuRefC = bundleResp.cpu_ref_driver_c;

    const refCPath = path.join(tmpDir, 'rwkv7_cpu_ref.c');
    const refExePath = path.join(tmpDir, 'rwkv7_cpu_ref');
    fs.writeFileSync(refCPath, cpuRefC);
    const cc1 = runCmd(CLANG_BIN, ['-O2', refCPath, '-lm', '-o', refExePath]);
    assert.equal(cc1.status, 0, `clang compile cpu_ref_driver_c failed:\n${cc1.stderr}`);

    // Valid run with eps=1e-4 passes
    const validRun = runCmd(refExePath, [], { input: '2618 1 1 1 1 1e-4 1\n' });
    assert.equal(validRun.status, 0, `valid C runner failed:\n${validRun.stdout}\n${validRun.stderr}`);
    const validOut = JSON.parse(validRun.stdout.trim());
    assert.ok(Number.isFinite(validOut.max_err) && validOut.max_err >= 0);

    // 2.3 Exact reviewer counterexample against unmodified compiled C runner: `2618 1 1 1 1 1e-46 1`
    const epsUnderflowRun = runCmd(refExePath, [], { input: '2618 1 1 1 1 1e-46 1\n' });
    assert.equal(
      epsUnderflowRun.status,
      2,
      `C runner on '2618 1 1 1 1 1e-46 1' MUST exit 2, got ${epsUnderflowRun.status}:\n${epsUnderflowRun.stdout}`,
    );
    const epsOut = JSON.parse(epsUnderflowRun.stdout.trim());
    assert.equal(epsOut.status, 'failed');
    assert.equal(epsOut.error, 'E_EPS_UNDERFLOW_F32');

    // 2.4 Direct NaN injection into comparator loop (`Yout[0] = NAN;`)
    const marker = 'uint64_t csum = 0xcbf29ce484222325ULL;';
    assert.ok(cpuRefC.includes(marker), 'expected comparator marker in cpu_ref_driver_c');
    const nanInjectedC = cpuRefC.replace(marker, `Yout[0] = NAN;\n  ${marker}`);
    const nanCPath = path.join(tmpDir, 'rwkv7_cpu_ref_nan.c');
    const nanExePath = path.join(tmpDir, 'rwkv7_cpu_ref_nan');
    fs.writeFileSync(nanCPath, nanInjectedC);
    const cc2 = runCmd(CLANG_BIN, ['-O2', nanCPath, '-lm', '-o', nanExePath]);
    assert.equal(cc2.status, 0, `clang compile nan-injected runner failed:\n${cc2.stderr}`);
    const nanRun = runCmd(nanExePath, [], { input: '2618 1 1 1 1 1e-4 1\n' });
    assert.equal(
      nanRun.status,
      1,
      `NaN-injected comparator MUST exit 1, got ${nanRun.status}:\n${nanRun.stdout}`,
    );
    const nanOut = JSON.parse(nanRun.stdout.trim());
    assert.equal(nanOut.status, 'failed');
    assert.equal(nanOut.error, 'E_NONFINITE_OUTPUT');
    assert.equal(nanOut.nonfinite_count, 1);

    // 2.5 Defense-in-depth: even if eps guard were bypassed on `2618 1 1 1 1 1e-46 1`,
    // the comparator itself catches `0 * inf = NaN` and exits 1 with E_NONFINITE_OUTPUT!
    const epsGuardSnippet =
      'if (!isfinite(eps) || !(eps > 0.0) || !isfinite(eps_f) || !(eps_f > 0.0f) || !isfinite(1.0f / sqrtf(eps_f)))';
    assert.ok(cpuRefC.includes(epsGuardSnippet), 'expected eps guard in cpu_ref_driver_c');
    const bypassedC = cpuRefC.replace(epsGuardSnippet, 'if (0)');
    const bypassCPath = path.join(tmpDir, 'rwkv7_cpu_ref_bypass_eps.c');
    const bypassExePath = path.join(tmpDir, 'rwkv7_cpu_ref_bypass_eps');
    fs.writeFileSync(bypassCPath, bypassedC);
    const cc3 = runCmd(CLANG_BIN, ['-O2', bypassCPath, '-lm', '-o', bypassExePath]);
    assert.equal(cc3.status, 0, `clang compile bypass-eps runner failed:\n${cc3.stderr}`);
    const bypassRun = runCmd(bypassExePath, [], { input: '2618 1 1 1 1 1e-46 1\n' });
    assert.equal(
      bypassRun.status,
      1,
      `Comparator defense-in-depth on '2618 1 1 1 1 1e-46 1' MUST exit 1, got ${bypassRun.status}:\n${bypassRun.stdout}`,
    );
    const bypassOut = JSON.parse(bypassRun.stdout.trim());
    assert.equal(bypassOut.status, 'failed');
    assert.equal(bypassOut.error, 'E_NONFINITE_OUTPUT');
    assert.ok(bypassOut.nonfinite_count >= 1, `expected nonfinite_count >= 1, got ${bypassOut.nonfinite_count}`);

    results.defect_2_eps_and_nan_fail_closed = {
      status: 'passed',
      rust_certifier_eps_1e46_rejected: true,
      c_runner_valid_max_err: validOut.max_err,
      c_runner_eps_1e46_exit_code: epsUnderflowRun.status,
      c_runner_eps_1e46_error: epsOut.error,
      c_runner_nan_injection_exit_code: nanRun.status,
      c_runner_nan_injection_nonfinite_count: nanOut.nonfinite_count,
      c_runner_comparator_defense_in_depth_exit_code: bypassRun.status,
      c_runner_comparator_defense_in_depth_nonfinite_count: bypassOut.nonfinite_count,
    };
  }

  console.log(
    JSON.stringify(
      {
        milestone: 'GPU-HW-42A',
        status: 'passed',
        results,
      },
      null,
      2,
    ),
  );
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
