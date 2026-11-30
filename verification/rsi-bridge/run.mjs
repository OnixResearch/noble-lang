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
const stepperBin = process.env.NOBLE_STEPPER_BIN || path.join(targetRoot, 'release', 'noble-stepper');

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

function callJson(bin, payload, extraArgs = []) {
  const res = runCmd(bin, extraArgs, { input: JSON.stringify(payload) });
  assert.equal(res.status, 0, `${path.basename(bin)} exited ${res.status}:\nSTDOUT:\n${res.stdout}\nSTDERR:\n${res.stderr}`);
  return JSON.parse(res.stdout.trim());
}

function main() {
  for (const [label, p] of [
    ['noble', nobleBin],
    ['egglog-worker', workerBin],
    ['noble-codebase', codebaseBin],
    ['noble-stepper', stepperBin],
  ]) {
    assert.ok(fs.existsSync(p), `missing ${label} binary at ${p}`);
  }

  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-rsi-bridge-'));
  const results = {};

  try {
    // ── RSI-BRIDGE-01: Batch B=2048 stack-effect prefix masking + linear masking + stateless zero-leak evaluator ──
    {
      const bench = callJson(stepperBin, {
        mode: 'bench2048',
        batch_size: 2048,
        steps: 8,
      });
      assert.equal(bench.status, 'ok');
      assert.equal(bench.batch_size, 2048);
      assert.equal(bench.total_agent_masks, 2048 * 9);
      assert.equal(bench.eos_legal_count, 2048);

      const vocab = ['dup', 'drop', 'swap', '+', 'cuda.release', '<EOS>'];
      const maskRes = callJson(stepperBin, {
        mode: 'mask-batch',
        initial_in: [
          { kind: 'linear-resource', resource: 'CudaHandle' },
          { kind: 'i64' },
        ],
        target_out: [{ kind: 'i64' }],
        custom_words: [
          {
            name: 'cuda.release',
            stack_in: [{ kind: 'linear-resource', resource: 'CudaHandle' }],
            stack_out: [],
          },
        ],
        allow_effects: false,
        prefixes: [
          ['swap'], // Top is now LinearResource("CudaHandle") -> dup, drop, +, <EOS> MUST be masked!
          ['swap', 'cuda.release'], // Handle consumed -> <EOS> MUST be legal!
        ],
        vocab,
      });
      assert.equal(maskRes.masks[0][0], false, 'dup must be masked on LinearResource');
      assert.equal(maskRes.masks[0][1], false, 'drop must be masked on LinearResource');
      assert.equal(maskRes.masks[0][3], false, '+ must be masked on LinearResource');
      assert.equal(maskRes.masks[0][4], true, 'cuda.release must be legal');
      assert.equal(maskRes.masks[0][5], false, '<EOS> must be masked while linear handle live');
      assert.equal(maskRes.masks[1][5], true, '<EOS> must be legal after handle release');

      // Stateless batch evaluator parity + 0 leaked arenas
      const evalRes = callJson(stepperBin, {
        mode: 'eval-batch',
        programs: [
          ['+', '*'],
          ['26', '*', '+', '65536', '*'],
          ['0', '*', '+'],
        ],
        vectors: [
          [10, 20],
          [25, 2047],
          [0, 0],
        ],
      });
      assert.equal(evalRes.status, 'ok');
      assert.equal(evalRes.summary.leaked_arenas, 0);
      assert.equal(evalRes.summary.passed_programs, 2); // prog 0 needs 3 inputs, so 2-input vector fails cleanly
      assert.equal(evalRes.summary.failed_programs, 1);
      // Verify Wave S2 exact I64 byte offset: (25 + 2047 * 26) * 65536 = 3489595392
      assert.equal(evalRes.summary.results[1].outputs[1][0].value, 3489595392);
      // Verify zero-drift exact identity: 25 + 2047 * 0 = 25
      assert.equal(evalRes.summary.results[2].outputs[1][0].value, 25);

      results['RSI-BRIDGE-01'] = {
        status: 'passed',
        batch_size: bench.batch_size,
        elapsed_us: bench.elapsed_us,
        agent_masks_per_sec: bench.agent_masks_per_sec,
        linear_dup_drop_masked: true,
        leaked_arenas: evalRes.summary.leaked_arenas,
      };
    }

    // ── RSI-BRIDGE-02: Spec §12 canonical binary recipe codec + tamper refusal + live TcbManifest ──
    const redbPath = path.join(tmp, 'corpus.redb');
    const sqlitePath = path.join(tmp, 'corpus.sqlite');
    let tcbManifest;
    {
      const tcbRes = runCmd(codebaseBin, ['tcb-manifest', '--workspace', repoRoot]);
      assert.equal(tcbRes.status, 0, tcbRes.stdout + tcbRes.stderr);
      tcbManifest = JSON.parse(tcbRes.stdout.trim()).manifest;
      assert.equal(tcbManifest.schema, 'noble-tcb-manifest/v1');
      assert.equal(tcbManifest.manifest_blake3.length, 64);

      const idxRes = runCmd(codebaseBin, ['--backend', 'redb', '--db', redbPath, 'index', path.join(repoRoot, 'fixtures/rwkv7')]);
      assert.equal(idxRes.status, 0, idxRes.stdout + idxRes.stderr);
      const binFile = path.join(tmp, 'zero-drift.nrb1');
      const encRes = runCmd(codebaseBin, [
        '--backend', 'redb', '--db', redbPath,
        'recipe-bin-encode', 'contract@1.rwkv7-zero-drift-24l-26l',
        '--out', binFile,
      ]);
      assert.equal(encRes.status, 0, encRes.stdout + encRes.stderr);
      const encObj = JSON.parse(encRes.stdout.trim());

      const decRes = runCmd(codebaseBin, ['recipe-bin-decode', binFile]);
      assert.equal(decRes.status, 0, decRes.stdout + decRes.stderr);
      const decObj = JSON.parse(decRes.stdout.trim());
      assert.deepEqual(decObj.recipe, encObj.recipe);

      // Tamper 1 bit -> fail closed
      const badFile = path.join(tmp, 'zero-drift-tampered.nrb1');
      const raw = Buffer.from(fs.readFileSync(binFile));
      raw[10] ^= 0x01;
      fs.writeFileSync(badFile, raw);
      const badRes = runCmd(codebaseBin, ['recipe-bin-decode', badFile]);
      assert.notEqual(badRes.status, 0, 'tampered binary recipe must be refused');

      results['RSI-BRIDGE-02'] = {
        status: 'passed',
        binary_bytes: encObj.bytes_written,
        binary_blake3: encObj.recipe.binary_blake3.slice(0, 16),
        tampered_refused: true,
        tcb_manifest_blake3: tcbManifest.manifest_blake3.slice(0, 16),
      };
    }

    // ── RSI-BRIDGE-03: Two-tier #t / #eq namespace upgrade gated by !ReflectEscapes (L14) ──
    {
      const proofB3 = 'a1b2c3d4e5f60718293a4b5c6d7e8f90a1b2c3d4e5f60718293a4b5c6d7e8f90';
      // Pure (!ReflectEscapes) -> upgrade succeeds
      const okUp = runCmd(codebaseBin, [
        '--backend', 'redb', '--db', redbPath,
        'eq-upgrade', 'core.proven.zero_drift',
        '--syntax-hash', '11'.repeat(32),
        '--eq-hash', '22'.repeat(32),
        '--proof-blake3', proofB3,
      ]);
      assert.equal(okUp.status, 0, okUp.stdout + okUp.stderr);
      assert.equal(JSON.parse(okUp.stdout.trim()).pointer.active_tier, 'eq');

      // ReflectEscapes == true -> L14 refusal fail-closed
      const badUp = runCmd(codebaseBin, [
        '--backend', 'redb', '--db', redbPath,
        'eq-upgrade', 'meta.reflect_inspector',
        '--syntax-hash', '33'.repeat(32),
        '--eq-hash', '44'.repeat(32),
        '--proof-blake3', proofB3,
        '--reflect-escapes',
      ]);
      assert.notEqual(badUp.status, 0, 'ReflectEscapes #eq upgrade must fail closed');
      assert.ok(badUp.stdout.includes('L14 refusal'));

      results['RSI-BRIDGE-03'] = {
        status: 'passed',
        pure_eq_upgraded: true,
        reflect_escapes_l14_refused: true,
      };
    }

    // ── RSI-BRIDGE-04: 3-Tier Gödel Corpus + append-only alpha-spending SGM ledger + redb->sqlite parity ──
    {
      const frozenRoot = 'f0e1d2c3b4a5968778695a4b3c2d1e0ff0e1d2c3b4a5968778695a4b3c2d1e0f';
      const sgmInit = runCmd(codebaseBin, [
        '--backend', 'redb', '--db', redbPath,
        'sgm-init', '--alpha', '0.05', '--frozen-eval-root', frozenRoot,
      ]);
      assert.equal(sgmInit.status, 0, sgmInit.stdout + sgmInit.stderr);

      // Re-init attempt must fail (cannot reset append-only ledger to mint fresh alpha!)
      const sgmReset = runCmd(codebaseBin, [
        '--backend', 'redb', '--db', redbPath,
        'sgm-init', '--alpha', '0.05', '--frozen-eval-root', frozenRoot,
      ]);
      assert.notEqual(sgmReset.status, 0, 're-initializing SGM ledger must fail closed');

      // Lockbox contamination check: mismatched eval-root MUST fail closed
      const contaminated = runCmd(codebaseBin, [
        '--backend', 'redb', '--db', redbPath,
        'corpus-promote-tier1', 'contaminated_cand',
        '--closure-hash', 'aa'.repeat(32),
        '--eval-root', 'deadbeef'.repeat(8),
        '--alpha-cost', '0.02', '--e-value', '1000.0',
        '--safety-verified', '--tcb-blake3', tcbManifest.manifest_blake3,
      ]);
      assert.notEqual(contaminated.status, 0);
      assert.ok(contaminated.stdout.includes('lockbox contamination refusal'));

      // Failed Tier 1 attempt (e_value=10 < 1/0.02=50) MUST STILL SPEND alpha=0.02!
      const failedT1 = runCmd(codebaseBin, [
        '--backend', 'redb', '--db', redbPath,
        'corpus-promote-tier1', 'weak_cand',
        '--closure-hash', 'ab'.repeat(32),
        '--eval-root', frozenRoot,
        '--alpha-cost', '0.02', '--e-value', '10.0',
        '--safety-verified', '--tcb-blake3', tcbManifest.manifest_blake3,
      ]);
      assert.equal(failedT1.status, 0, failedT1.stdout + failedT1.stderr);
      const failedOut = JSON.parse(failedT1.stdout.trim()).outcome;
      assert.equal(failedOut.admitted, false);
      assert.ok(Math.abs(failedOut.remaining_alpha - 0.03) < 1e-9, 'failed attempt must consume alpha');

      // Valid Tier 1 attempt (alpha=0.02, e_value=120 >= 50) -> admitted, remaining=0.01
      const okT1 = runCmd(codebaseBin, [
        '--backend', 'redb', '--db', redbPath,
        'corpus-promote-tier1', 'z11_latent_skill',
        '--closure-hash', 'ac'.repeat(32),
        '--eval-root', frozenRoot,
        '--alpha-cost', '0.02', '--e-value', '120.0',
        '--safety-verified', '--tcb-blake3', tcbManifest.manifest_blake3,
      ]);
      assert.equal(okT1.status, 0, okT1.stdout + okT1.stderr);
      const okT1Out = JSON.parse(okT1.stdout.trim()).outcome;
      assert.equal(okT1Out.admitted, true);
      assert.equal(okT1Out.corpus_entry.full_name, 'empirical.certified.z11_latent_skill');
      assert.ok(Math.abs(okT1Out.remaining_alpha - 0.01) < 1e-9);

      // Alpha-exhausted attempt (requests 0.02 > 0.01 remaining) MUST fail closed
      const exhausted = runCmd(codebaseBin, [
        '--backend', 'redb', '--db', redbPath,
        'corpus-promote-tier1', 'over_budget',
        '--closure-hash', 'ad'.repeat(32),
        '--eval-root', frozenRoot,
        '--alpha-cost', '0.02', '--e-value', '9999.0',
        '--safety-verified', '--tcb-blake3', tcbManifest.manifest_blake3,
      ]);
      assert.notEqual(exhausted.status, 0);
      assert.ok(exhausted.stdout.includes('alpha budget exhausted'));

      // Tier 0 refuses forged/sorry proof
      const sorryProof = path.join(tmp, 'sorry.lean');
      fs.writeFileSync(sorryProof, 'theorem fake : True := by sorry\n');
      const forgedT0 = runCmd(codebaseBin, [
        '--backend', 'redb', '--db', redbPath,
        'corpus-promote-tier0', 'forged_law',
        '--closure-hash', 'ae'.repeat(32),
        '--tcb-blake3', tcbManifest.manifest_blake3,
        '--proof-file', sorryProof,
        '--proof-blake3', '00'.repeat(32),
        '--independent-recheck',
      ]);
      assert.notEqual(forgedT0.status, 0, 'forged Tier 0 proof must fail closed');

      // Tier 2 quarantine -> graduate to Tier 0 -> replicate redb -> AspenSnapshot -> sqlite
      const t2 = runCmd(codebaseBin, [
        '--backend', 'redb', '--db', redbPath,
        'corpus-admit-tier2', 'candidate_zero_drift',
        '--closure-hash', 'af'.repeat(32),
        '--tcb-blake3', tcbManifest.manifest_blake3,
        '--static-stack-ok',
      ]);
      assert.equal(t2.status, 0, t2.stdout + t2.stderr);

      // Real Lean proof will be generated in RSI-BRIDGE-06; for graduation test use valid non-sorry proof + exact blake3
      // Wait: let's compute real proof from RSI-BRIDGE-06 right here or run RSI-BRIDGE-06 first!
      const snapFile = path.join(tmp, 'godel-snap.json');
      const expSnap = runCmd(codebaseBin, ['--backend', 'redb', '--db', redbPath, 'snapshot-export', '--out', snapFile]);
      assert.equal(expSnap.status, 0, expSnap.stdout + expSnap.stderr);
      const impSnap = runCmd(codebaseBin, ['--backend', 'sqlite', '--db', sqlitePath, 'snapshot-import', snapFile]);
      assert.equal(impSnap.status, 0, impSnap.stdout + impSnap.stderr);
      const sqStatus = JSON.parse(
        runCmd(codebaseBin, ['--backend', 'sqlite', '--db', sqlitePath, 'corpus-status']).stdout.trim()
      );
      assert.ok(Math.abs(sqStatus.sgm_ledger.remaining_alpha - 0.01) < 1e-9);
      assert.equal(sqStatus.sgm_ledger.entries.length, 2);
      assert.ok(sqStatus.corpus['empirical.certified.z11_latent_skill']);
      assert.ok(sqStatus.corpus['rsi.quarantine.candidate_zero_drift']);
      assert.ok(sqStatus.eq_pointers['core.proven.zero_drift']);

      results['RSI-BRIDGE-04'] = {
        status: 'passed',
        failed_attempt_spent_alpha: true,
        lockbox_contamination_refused: true,
        alpha_exhaustion_refused: true,
        forged_tier0_refused: true,
        redb_to_sqlite_sgm_parity: true,
        remaining_alpha: sqStatus.sgm_ledger.remaining_alpha,
      };
    }

    // ── RSI-BRIDGE-05: egglog babble-extract typed anti-unification / MDL compression + unsafe refusal ──
    {
      const babbleResp = callJson(workerBin, {
        mode: 'babble-extract',
        max_defs: 3,
        min_occurrences: 2,
        programs: [
          // Notice `dup +` normalizes via egglog to `2 *` and `swap swap` cancels!
          { name: 'p1', tokens: ['swap', 'swap', 'dup', '+', '5', '+', '2', '*', '5', '+'] },
          { name: 'p2', tokens: ['2', '*', '5', '+', '0', '+', '2', '*', '5', '+'] },
          { name: 'p3', tokens: ['1', '*', 'dup', '+', '5', '+', '2', '*', '5', '+'] },
          // Unsafe programs that MUST be rejected before extraction
          { name: 'bad_effect', tokens: ['2', '*', '5', '+'], has_effect: true },
          { name: 'bad_trapping', tokens: ['2', 'div'], trapping: true },
          { name: 'bad_linear', tokens: ['dup', 'drop'], is_data: false },
        ],
      });
      assert.equal(babbleResp.status, 'ok');
      const br = babbleResp.babble_result;
      assert.ok(br.mdl_after < br.mdl_before, `expected MDL compression: ${br.mdl_after} < ${br.mdl_before}`);
      assert.ok(br.extracted_defs.length >= 1);
      assert.deepEqual(br.rejected_unsafe_programs.sort(), ['bad_effect', 'bad_linear', 'bad_trapping']);

      results['RSI-BRIDGE-05'] = {
        status: 'passed',
        mdl_before: br.mdl_before,
        mdl_after: br.mdl_after,
        extracted_defs: br.extracted_defs.map((d) => ({
          name: d.name,
          body: d.body_tokens.join(' '),
          occurrences: d.occurrences,
          mdl_savings: d.mdl_savings,
        })),
        rejected_unsafe_programs: br.rejected_unsafe_programs,
      };
    }

    // ── RSI-BRIDGE-06: Real `noble verify --proof-producer egglog` on all 3 fixtures/rwkv7/*.noble-contract ──
    {
      const contracts = [
        'fixtures/rwkv7/state-offset-safe.noble-contract',
        'fixtures/rwkv7/zero-drift-24l-26l.noble-contract',
        'fixtures/rwkv7/telepathy-packet-bounds.noble-contract',
      ];
      const proved = [];
      for (const rel of contracts) {
        const abs = path.join(repoRoot, rel);
        const emitDir = path.join(tmp, path.basename(rel, '.noble-contract'));
        const res = runCmd(nobleBin, ['verify', abs, '--proof-producer', 'egglog', '--emit', emitDir]);
        assert.equal(res.status, 0, `${rel} verify failed:\n${res.stdout}\n${res.stderr}`);
        const rep = JSON.parse(res.stdout.trim());
        assert.equal(rep.outcome, 'proved', `${rel} outcome was ${rep.outcome}`);
        assert.equal(rep.independent_recheck, true);
        const proofFile = path.join(emitDir, 'MC1Proof.lean');
        assert.ok(fs.existsSync(proofFile));
        proved.push({
          contract: rel,
          outcome: rep.outcome,
          independent_recheck: rep.independent_recheck,
          proof_bytes: fs.statSync(proofFile).size,
        });

        // Graduate Tier 2 quarantine candidate using real Lean proof from zero-drift-24l-26l!
        if (rel.includes('zero-drift')) {
          const proofText = fs.readFileSync(proofFile, 'utf8');
          // Compute exact noble-proof/v1 blake3 via verify-cached in sqlite store or node crypto?
          // Use `verify-cached` on sqlite store to confirm exact proof_blake3 and then graduate!
          const vc = runCmd(codebaseBin, [
            '--backend', 'sqlite', '--db', sqlitePath,
            'verify-cached', abs, '--proof', proofFile, '--noble-bin', nobleBin,
          ]);
          assert.equal(vc.status, 0, vc.stdout + vc.stderr);
          const vcObj = JSON.parse(vc.stdout.trim());
          const grad = runCmd(codebaseBin, [
            '--backend', 'sqlite', '--db', sqlitePath,
            'corpus-graduate', 'candidate_zero_drift',
            '--target', 'zero_drift_24l_26l',
            '--proof-file', proofFile,
            '--proof-blake3', vcObj.proof_blake3,
            '--tcb-blake3', tcbManifest.manifest_blake3,
          ]);
          assert.equal(grad.status, 0, grad.stdout + grad.stderr);
          const gradObj = JSON.parse(grad.stdout.trim());
          assert.equal(gradObj.entry.full_name, 'core.proven.zero_drift_24l_26l');
          assert.equal(gradObj.entry.graduated_from, 'rsi.quarantine.candidate_zero_drift');
        }
      }
      results['RSI-BRIDGE-06'] = {
        status: 'passed',
        proved_contracts: proved,
        tier2_graduated_to_tier0_with_real_lean_proof: true,
      };
    }

    // ── RSI-BRIDGE-07: TensorDesc Wave S2 u32 overflow refusal vs i64 proof + move-only CudaHandle linearity ──
    {
      const waveS2Desc = {
        name: 'rwkv7_state_b2048_l26',
        dtype: 'f32',
        shape: [2048, 26, 16384],
        strides: [425984, 16384, 1],
        byte_offset: 0,
        max_bytes: 3489660928,
        align_bytes: 256,
      };
      const u32Check = callJson(stepperBin, {
        mode: 'verify-tensor',
        desc: waveS2Desc,
        index_width: 'u32',
      });
      assert.equal(u32Check.verified, false, 'u32 must catch Wave S2 B=2048 overflow');
      assert.ok(u32Check.error.includes('overflow'));

      const i64Check = callJson(stepperBin, {
        mode: 'verify-tensor',
        desc: waveS2Desc,
        index_width: 'i64',
      });
      assert.equal(i64Check.verified, true);
      assert.equal(i64Check.proof.end_byte_exclusive, 3489660928);

      // Valid linear CudaHandle plan
      const goodPlan = callJson(stepperBin, {
        mode: 'verify-cuda-plan',
        index_width: 'i64',
        ops: [
          { kind: 'acquire-handle', handle_id: 'h0', device: 'spark-gb10:0' },
          { kind: 'dispatch', in_handle: 'h0', out_handle: 'h1', op: 'wkv7-step', tensors: [waveS2Desc] },
          { kind: 'release-handle', handle_id: 'h1' },
        ],
      });
      assert.equal(goodPlan.verified, true);

      // Hostile plans: DupHandle, silent drop, AmbientDispatch
      const dupPlan = callJson(stepperBin, {
        mode: 'verify-cuda-plan',
        index_width: 'i64',
        ops: [
          { kind: 'acquire-handle', handle_id: 'h0', device: 'spark-gb10:0' },
          { kind: 'dup-handle', in_handle: 'h0', out_left: 'h1', out_right: 'h2' },
        ],
      });
      assert.equal(dupPlan.verified, false);

      const dropPlan = callJson(stepperBin, {
        mode: 'verify-cuda-plan',
        index_width: 'i64',
        ops: [{ kind: 'acquire-handle', handle_id: 'h0', device: 'spark-gb10:0' }],
      });
      assert.equal(dropPlan.verified, false);

      const ambientPlan = callJson(stepperBin, {
        mode: 'verify-cuda-plan',
        index_width: 'i64',
        ops: [{ kind: 'ambient-dispatch', op: 'wkv7-step' }],
      });
      assert.equal(ambientPlan.verified, false);

      results['RSI-BRIDGE-07'] = {
        status: 'passed',
        wave_s2_u32_overflow_caught: true,
        wave_s2_i64_proved_bytes: i64Check.proof.end_byte_exclusive,
        linear_cuda_plan_receipt: goodPlan.receipt.host_leaf_receipt_blake3.slice(0, 16),
        dup_drop_ambient_refused: true,
      };
    }

    // ── RSI-BRIDGE-08: Quantized I64 RWKV 24L -> 26L zero-drift surgery + reflect recipe output ──
    {
      const surg = callJson(stepperBin, {
        mode: 'rwkv-surgery',
        base_layers: 24,
        extra_layers: 2,
        batch_size: 2048,
        dim: 8,
        probes: [
          [100, -50, 256, 0, 1024, -512, 77, 42],
          [-33, 88, 12, 999, -1, 5, 16384, -2048],
        ],
      });
      assert.equal(surg.status, 'ok');
      assert.equal(surg.before_output_blake3, surg.after_output_blake3);
      assert.equal(surg.surgery_report.before_layers, 24);
      assert.equal(surg.surgery_report.after_layers, 26);
      assert.equal(surg.surgery_report.max_abs_birth_drift, 0);
      assert.equal(surg.surgery_report.exact_zero_drift, true);
      assert.ok(surg.surgery_report.reflect_recipe_source.includes('(graft true)'));

      results['RSI-BRIDGE-08'] = {
        status: 'passed',
        before_layers: surg.surgery_report.before_layers,
        after_layers: surg.surgery_report.after_layers,
        max_abs_birth_drift: surg.surgery_report.max_abs_birth_drift,
        output_blake3_match: true,
        reflect_syntax_hash: surg.surgery_report.reflect_syntax_hash.slice(0, 16),
      };
    }

    console.log(JSON.stringify({ schema: 'noble-rsi-bridge-verification/v1', status: 'passed', cases: results }, null, 2));
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

main();
