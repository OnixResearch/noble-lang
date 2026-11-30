#!/usr/bin/env bun
// End-to-end verification and benchmark harness for `egglog-verified-rewrites`
// executing EGG-CASE-01 through EGG-CASE-10 against real built `noble`,
// sandboxed `noble-egglog-worker` (bwrap + prlimit + systemd-run), and pinned Lean 4.35.0.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const nobleBin = process.env.NOBLE_BIN || path.join(os.homedir(), '.cargo-target/debug/noble');
const workerBin = process.env.NOBLE_EGGLOG_WORKER || path.join(os.homedir(), '.cargo-target/release/noble-egglog-worker');
const leanBin = process.env.NOBLE_LEAN || '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';
const bwrapBin = process.env.NOBLE_BWRAP || '/nix/store/3hqwbwxij9lxhyrf2amsm2xg24xszmmx-bubblewrap-0.12.0/bin/bwrap';
const prlimitBin = process.env.NOBLE_PRLIMIT || '/run/current-system/sw/bin/prlimit';
const systemdRunBin = process.env.NOBLE_SYSTEMD_RUN || '/run/current-system/sw/bin/systemd-run';
const rustcBin = process.env.RUSTC || '/nix/store/1yvh3d6y3fj3xk2dgwczrp1dj5svd92c-rust-default-1.96.0-nightly-2026-03-21/bin/rustc';
const contractLib = process.env.NOBLE_CONTRACT_LIBRARY || path.join(root, 'proofs/mc1');

const baseEnv = {
  ...process.env,
  NOBLE_LEAN: leanBin,
  NOBLE_BWRAP: bwrapBin,
  NOBLE_PRLIMIT: prlimitBin,
  NOBLE_SYSTEMD_RUN: systemdRunBin,
  NOBLE_CONTRACT_LIBRARY: contractLib,
  NOBLE_EGGLOG_WORKER: workerBin,
};

const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-egglog-e2e-'));

function runCmd(cmd, args, opts = {}) {
  return spawnSync(cmd, args, {
    encoding: 'utf8',
    env: opts.env ?? baseEnv,
    input: opts.input,
    maxBuffer: 8 * 1024 * 1024,
  });
}

function workerCall(payload) {
  const res = runCmd(workerBin, [], { input: JSON.stringify(payload) });
  assert.equal(res.status, 0, `worker failed: ${res.stderr}`);
  return JSON.parse(res.stdout.trim());
}

function checkLeanStrict(theoremText) {
  const code = `${theoremText}\n#print axioms egg_p1_bridge\n`;
  // Run Lean with NOBLE_EGGLOG_WORKER explicitly deleted to prove replay independence!
  const replayEnv = { ...baseEnv };
  delete replayEnv.NOBLE_EGGLOG_WORKER;
  const res = runCmd(leanBin, ['--stdin'], { input: code, env: replayEnv });
  assert.equal(res.status, 0, `Lean 4.35.0 rejected proof:\n${code}\nstderr:\n${res.stderr}\nstdout:\n${res.stdout}`);
  const m = res.stdout.match(/depends on axioms: \[(.*)\]/);
  const allowed = new Set(['propext', 'Classical.choice', 'Quot.sound']);
  if (m) {
    const axioms = m[1].split(',').map(s => s.trim()).filter(Boolean);
    for (const ax of axioms) {
      assert.ok(allowed.has(ax), `forbidden Lean axiom: ${ax}`);
    }
    return axioms;
  }
  return [];
}

const results = {};

try {
  // ── EGG-CASE-01 & EGG-CASE-04: Multi-step BitVec 64 + contextual Datalog Eq/Lt/Le + replay independence ──
  {
    const req1 = {
      mode: 'egg-p1',
      target: 'mc1',
      vars: ['a', 'b', 'c'],
      goal: {
        kind: 'eq',
        lhs: { op: 'mul', left: { op: 'add', left: { op: 'var', name: 'a' }, right: { op: 'var', name: 'b' } }, right: { op: 'var', name: 'c' } },
        rhs: { op: 'add', left: { op: 'mul', left: { op: 'var', name: 'c' }, right: { op: 'var', name: 'b' } }, right: { op: 'mul', left: { op: 'var', name: 'c' }, right: { op: 'var', name: 'a' } } },
      },
    };
    const r1 = workerCall(req1);
    assert.equal(r1.status, 'ok');
    const ax1 = checkLeanStrict(r1.lean_theorem);

    // Contextual Datalog Eq + Lt + Le bridge
    const req2 = {
      mode: 'egg-p1',
      target: 'mc1',
      vars: ['a', 'b', 'x', 'y', 'z'],
      goal: { kind: 'lt', lhs: { op: 'var', name: 'x' }, rhs: { op: 'var', name: 'z' } },
      hypotheses: [
        { kind: 'eq', name: 'h0', lhs: { op: 'var', name: 'y' }, rhs: { op: 'add', left: { op: 'var', name: 'a' }, right: { op: 'var', name: 'b' } } },
        { kind: 'lt', name: 'h1', lhs: { op: 'var', name: 'x' }, rhs: { op: 'add', left: { op: 'var', name: 'b' }, right: { op: 'var', name: 'a' } } },
        { kind: 'le', name: 'h2', lhs: { op: 'var', name: 'y' }, rhs: { op: 'var', name: 'z' } },
      ],
    };
    const r2 = workerCall(req2);
    assert.equal(r2.status, 'ok');
    const ax2 = checkLeanStrict(r2.lean_theorem);

    // preuse-r3 term synthesis using reviewed bv64_algebra@1 lemma module + independent verify-module replay without egglog!
    const preuseReq = {
      mode: 'egg-p1',
      target: 'preuse-r3',
      vars: ['a', 'b', 'c'],
      goal: {
        kind: 'eq',
        lhs: { op: 'mul', left: { op: 'var', name: 'a' }, right: { op: 'add', left: { op: 'var', name: 'b' }, right: { op: 'var', name: 'c' } } },
        rhs: { op: 'add', left: { op: 'mul', left: { op: 'var', name: 'a' }, right: { op: 'var', name: 'c' } }, right: { op: 'mul', left: { op: 'var', name: 'a' }, right: { op: 'var', name: 'b' } } },
      },
      lemma_module: 'bv64_algebra@1',
    };
    const rp = workerCall(preuseReq);
    assert.equal(rp.status, 'ok');
    assert.ok(rp.preuse_term.includes('bv-mul-add'));

    // Verify fixtures/bv64-algebra.noble with NOBLE_EGGLOG_WORKER completely absent!
    const noEggEnv = { ...baseEnv };
    delete noEggEnv.NOBLE_EGGLOG_WORKER;
    const vm = runCmd(nobleBin, ['verify-module', path.join(root, 'fixtures/bv64-algebra.noble')], { env: noEggEnv });
    assert.equal(vm.status, 0, `verify-module bv64-algebra failed:\n${vm.stdout}\n${vm.stderr}`);
    const vmJson = JSON.parse(vm.stdout.trim());
    assert.equal(vmJson.outcome, 'proved');

    results['EGG-CASE-01'] = { status: 'passed', lean_replay_without_egglog: true, bv64_algebra_proved: true, axioms: ax1 };
    results['EGG-CASE-04'] = { status: 'passed', mc1_axioms: ax1, contextual_lt_le_axioms: ax2, preuse_term_bytes: rp.preuse_term.length };
  }

  // ── EGG-CASE-02: Producer exhaustion distinct from checker failure ──
  {
    const gPath = path.join(tmp, 'exhaust.ngraph');
    fs.writeFileSync(gPath, [
      'ngraph-ir/0 ngraph-i64/0',
      'subject authored-name exhaust-test',
      'slot input i64',
      '%0 = input 0',
      '%1 = const i64 2',
      '%2 = i64.mul %0 %1',
      'out %2',
    ].join('\n') + '\n');
    const res = runCmd(nobleBin, [
      'ngraph', 'optimize', gPath,
      '--out', path.join(tmp, 'exhaust.opt'),
      '--max-enodes', '1',
    ]);
    assert.notEqual(res.status, 0);
    const line = JSON.parse(res.stdout.trim());
    assert.equal(line.outcome, 'exhausted', `unexpected line: ${res.stdout}`);
    assert.equal(line.code, 'producer-exhausted');
    assert.equal(fs.existsSync(path.join(tmp, 'exhaust.opt')), false);
    results['EGG-CASE-02'] = { status: 'passed', outcome: line.outcome, code: line.code };
  }

  // ── EGG-CASE-03: Adversarial tampered sidecar ELF rejected fail-closed ──
  {
    const tamperSrc = path.join(tmp, 'tamper.rs');
    const tamperBin = path.join(tmp, 'tampered-worker');
    fs.writeFileSync(tamperSrc, `fn main() {
      println!(r#"{{"schema":"noble-egglog-worker/v1","status":"ok","category":"checked-candidate","ngraph_cert_steps":[{{"rule_token":10,"rule_name":"cancel-sub-self","node":2,"operands":[0,1],"aux":0,"first_bits":0,"second_bits":0,"claimed":0}}],"prune_unreachable":false,"stats":{{"iterations":1,"enodes":1,"elapsed_ms":1,"rules_used":["cancel-sub-self"]}}}}"#);
    }\n`);
    const comp = runCmd(rustcBin, ['-O', tamperSrc, '-o', tamperBin]);
    assert.equal(comp.status, 0, `compile tampered fixture failed: ${comp.stderr}`);

    const gPath = path.join(tmp, 'tamper.ngraph');
    fs.writeFileSync(gPath, [
      'ngraph-ir/0 ngraph-i64/0',
      'subject authored-name tamper-test',
      'slot input i64',
      '%0 = input 0',
      '%1 = const i64 0',
      '%2 = i64.add %0 %1',
      'out %2',
    ].join('\n') + '\n');
    const outPath = path.join(tmp, 'tamper.opt');
    const certPath = path.join(tmp, 'tamper.cert');
    const tamperEnv = { ...baseEnv, NOBLE_EGGLOG_WORKER: tamperBin };
    const res = runCmd(nobleBin, ['ngraph', 'optimize', gPath, '--out', outPath, '--cert-out', certPath], { env: tamperEnv });
    assert.notEqual(res.status, 0);
    const line = JSON.parse(res.stdout.trim());
    assert.equal(line.outcome, 'reject', `unexpected tamper line: ${res.stdout}`);
    assert.equal(line.code, 'producer-trace-invalid');
    assert.equal(fs.existsSync(outPath), false);
    assert.equal(fs.existsSync(certPath), false);
    results['EGG-CASE-03'] = { status: 'passed', rejected_code: line.code, no_artifact_emitted: true };
  }

  // ── EGG-CASE-05: Outside-profile refusal (F32 & effectful) without invoking egglog ──
  {
    const f32Path = path.join(tmp, 'f32.ngraph');
    fs.writeFileSync(f32Path, [
      'ngraph-ir/0 ngraph-f32/0',
      'subject authored-name f32-test',
      'slot input f32',
      '%0 = input 0',
      'out %0',
    ].join('\n') + '\n');
    const noWorkerEnv = { ...baseEnv, NOBLE_EGGLOG_WORKER: '/nonexistent/should-never-run' };
    const res = runCmd(nobleBin, ['ngraph', 'optimize', f32Path, '--out', path.join(tmp, 'f32.opt')], { env: noWorkerEnv });
    assert.equal(res.status, 4, `unexpected f32 line: ${res.stdout}`);
    const line = JSON.parse(res.stdout.trim());
    assert.equal(line.code, 'outside-profile');
    results['EGG-CASE-05'] = { status: 'passed', f32_refused_without_invoking_egglog: true, code: line.code };
  }

  // ── EGG-CASE-06: Pure ngraph-i64/0 algebraic + CSE optimization + cert/3 + belt::check + eval parity ──
  {
    const gPath = path.join(tmp, 'case06.ngraph');
    const optPath = path.join(tmp, 'case06.opt.ngraph');
    const certPath = path.join(tmp, 'case06.cert3');
    const vecPath = path.join(tmp, 'case06.vec');
    // ((x * 2) + (x * 2)) + 0
    fs.writeFileSync(gPath, [
      'ngraph-ir/0 ngraph-i64/0',
      'subject authored-name egg-case-06',
      'slot input i64',
      '%0 = input 0',
      '%1 = const i64 2',
      '%2 = i64.mul %0 %1',
      '%3 = i64.mul %0 %1',
      '%4 = i64.add %2 %3',
      '%5 = const i64 0',
      '%6 = i64.add %4 %5',
      'out %6',
    ].join('\n') + '\n');
    fs.writeFileSync(vecPath, [
      'noble-ngraph-vectors/0',
      'types i64',
      'v 0',
      'v 1',
      'v -1',
      'v 42',
      'v 9223372036854775807',
      'v -9223372036854775808',
    ].join('\n') + '\n');
    const optRes = runCmd(nobleBin, [
      'ngraph', 'optimize', gPath,
      '--out', optPath,
      '--cert-out', certPath,
      '--cost', 'u32-pair',
      '--belt-check',
    ]);
    assert.equal(optRes.status, 0, `case06 optimize failed:\n${optRes.stdout}\n${optRes.stderr}`);
    const optLine = JSON.parse(optRes.stdout.trim());
    assert.equal(optLine.cert_revision, 'ngraph-cert/3');
    assert.equal(optLine.belt_checked, true);
    assert.ok(optLine.optimized_nodes < optLine.original_nodes);
    assert.ok(fs.readFileSync(certPath, 'utf8').startsWith('ngraph-cert/3 ngraph-sem/0 '));

    const evalOrig = runCmd(nobleBin, ['ngraph', 'eval', gPath, vecPath, '--reference']);
    const evalOpt = runCmd(nobleBin, ['ngraph', 'eval', optPath, vecPath, '--reference']);
    const evalOptComp = runCmd(nobleBin, ['ngraph', 'eval', optPath, vecPath]);
    assert.equal(evalOrig.status, 0, `evalOrig failed:\n${evalOrig.stdout}\n${evalOrig.stderr}`);
    assert.equal(evalOpt.status, 0, `evalOpt failed:\n${evalOpt.stdout}\n${evalOpt.stderr}`);
    assert.equal(evalOptComp.status, 0, `evalOptComp failed:\n${evalOptComp.stdout}\n${evalOptComp.stderr}`);
    const outsOrig = evalOrig.stdout.trim().split('\n').map(l => JSON.parse(l).outputs);
    const outsOpt = evalOpt.stdout.trim().split('\n').map(l => JSON.parse(l).outputs);
    const outsComp = evalOptComp.stdout.trim().split('\n').map(l => JSON.parse(l).outputs);
    assert.deepEqual(outsOpt, outsOrig);
    assert.deepEqual(outsComp, outsOrig);
    results['EGG-CASE-06'] = {
      status: 'passed',
      cert_revision: optLine.cert_revision,
      original_nodes: optLine.original_nodes,
      optimized_nodes: optLine.optimized_nodes,
      belt_instructions: optLine.belt_instructions,
      differential_cases: outsOrig.length,
    };
  }

  // ── EGG-CASE-07: Trap preservation + guard-dominated Datalog ngraph-cert-scoped/0 ──
  {
    const divResp = workerCall({
      mode: 'ngraph-opt',
      profile: 'ngraph-i64/0',
      nodes: [
        { op: 'input', slot: 0 },
        { op: 'input', slot: 1 },
        { op: 'i64-div', a: 0, b: 1 },
        { op: 'const', value: 0 },
        { op: 'i64-mul', a: 2, b: 3 },
      ],
      outputs: [4],
    });
    assert.equal(divResp.status, 'unsupported');

    // Guarded graph: %2 (pre-guard) must NOT fold; %4 (post-guard) folds via ngraph-cert-scoped/0!
    const gPath = path.join(tmp, 'case07.ngraph');
    const optPath = path.join(tmp, 'case07.opt.ngraph');
    const certPath = path.join(tmp, 'case07.cert_scoped');
    const vecPath = path.join(tmp, 'case07.vec');
    fs.writeFileSync(gPath, [
      'ngraph-ir/0 ngraph-i64/0',
      'subject authored-name egg-case-07-guarded',
      'slot input i64',
      '%0 = input 0',
      '%1 = const i64 10',
      '%2 = i64.add %0 %1',
      '%3 = guard %0 range i64:5 i64:5',
      '%4 = i64.add %0 %1',
      'out %2',
      'out %4',
    ].join('\n') + '\n');
    fs.writeFileSync(vecPath, [
      'noble-ngraph-vectors/0',
      'types i64',
      'v 5',
      'v 7',
    ].join('\n') + '\n');
    const optRes = runCmd(nobleBin, ['ngraph', 'optimize', gPath, '--out', optPath, '--cert-out', certPath]);
    assert.equal(optRes.status, 0, `case07 optimize failed:\n${optRes.stdout}\n${optRes.stderr}`);
    const optLine = JSON.parse(optRes.stdout.trim());
    assert.equal(optLine.cert_revision, 'ngraph-cert-scoped/0');

    // Verify exact observation parity (both normal at x=5 AND failing guard at x=7!)
    const evalOrig = runCmd(nobleBin, ['ngraph', 'eval', gPath, vecPath, '--reference']);
    const evalOpt = runCmd(nobleBin, ['ngraph', 'eval', optPath, vecPath, '--reference']);
    assert.equal(evalOrig.status, evalOpt.status);
    const linesOrig = evalOrig.stdout.trim().split('\n').map(l => JSON.parse(l));
    const linesOpt = evalOpt.stdout.trim().split('\n').map(l => JSON.parse(l));
    assert.equal(linesOrig.length, linesOpt.length);
    for (let i = 0; i < linesOrig.length; i++) {
      assert.equal(linesOpt[i].outcome, linesOrig[i].outcome);
      assert.deepEqual(linesOpt[i].outputs, linesOrig[i].outputs);
      assert.equal(linesOpt[i].code, linesOrig[i].code);
    }
    results['EGG-CASE-07'] = {
      status: 'passed',
      div_mul_zero_refused: true,
      cert_revision: optLine.cert_revision,
      guard_failure_order_preserved: true,
    };
  }

  // ── EGG-CASE-08 & EGG-CASE-09: Quota monotonicity + WIRE-GRAPH-01 flattening & Datalog safety guards ──
  {
    let chain = { op: 'atom', name: 'inc', has_effect: false, trapping: false, is_data: true, alloc_cost: 0, step_cost: 1 };
    for (let i = 0; i < 63; i++) {
      chain = { op: 'compose', left: chain, right: { op: 'atom', name: 'inc', has_effect: false, trapping: false, is_data: true, alloc_cost: 0, step_cost: 1 } };
    }
    const wResp = workerCall({ mode: 'wire-opt', expr: chain });
    assert.equal(wResp.status, 'ok');
    assert.equal(wResp.cost_summary.orig_depth, 63);
    assert.equal(wResp.cost_summary.opt_depth, 6);
    assert.ok(wResp.cost_summary.opt_alloc_cost <= wResp.cost_summary.orig_alloc_cost);
    assert.ok(wResp.cost_summary.opt_step_cost <= wResp.cost_summary.orig_step_cost);

    // Reflect invariance
    const reflected = { op: 'reflect', body: { op: 'compose', left: { op: 'id' }, right: { op: 'swap' } } };
    const rResp = workerCall({ mode: 'wire-opt', expr: reflected });
    assert.deepEqual(rResp.optimized_wire, reflected);

    // Linear Resource (!is_data) dup;drop refused
    const linear = { op: 'compose', left: { op: 'dup', is_data: false }, right: { op: 'drop', is_data: false } };
    const lResp = workerCall({ mode: 'wire-opt', expr: linear });
    assert.deepEqual(lResp.optimized_wire, linear);

    results['EGG-CASE-08'] = {
      status: 'passed',
      alloc_monotone: `${wResp.cost_summary.opt_alloc_cost} <= ${wResp.cost_summary.orig_alloc_cost}`,
      step_monotone: `${wResp.cost_summary.opt_step_cost} <= ${wResp.cost_summary.orig_step_cost}`,
    };
    results['EGG-CASE-09'] = {
      status: 'passed',
      compose_depth_reduced: `${wResp.cost_summary.orig_depth} -> ${wResp.cost_summary.opt_depth}`,
      reflect_invariant: true,
      non_data_resource_preserved: true,
    };
  }

  // ── EGG-CASE-10: Benchmark & overhead table across representative pure ngraph-i64/0 workloads ──
  {
    const workloads = [
      {
        name: 'cse-diamond-and-neutral',
        cost: 'nodes',
        graph: [
          'ngraph-ir/0 ngraph-i64/0', 'subject authored-name bench-cse', 'slot input i64', 'slot input i64',
          '%0 = input 0', '%1 = input 1',
          '%2 = i64.add %0 %1', '%3 = i64.add %1 %0',
          '%4 = i64.mul %2 %3', '%5 = const i64 0', '%6 = i64.add %4 %5',
          '%7 = const i64 1', '%8 = i64.mul %6 %7',
          '%9 = i64.sub %2 %3', '%10 = i64.add %8 %9',
          'out %10',
        ],
      },
      {
        name: 'u32-pair-strength-reduce',
        cost: 'u32-pair',
        graph: [
          'ngraph-ir/0 ngraph-i64/0', 'subject authored-name bench-u32', 'slot input i64',
          '%0 = input 0', '%1 = const i64 2',
          '%2 = i64.mul %0 %1', '%3 = i64.mul %2 %1',
          '%4 = i64.mul %3 %1', '%5 = const i64 0',
          '%6 = i64.add %4 %5', '%7 = const i64 1', '%8 = i64.mul %6 %7',
          'out %8',
        ],
      },
      {
        name: 'belt-constant-collapse',
        cost: 'belt',
        graph: [
          'ngraph-ir/0 ngraph-i64/0', 'subject authored-name bench-belt', 'slot input i64',
          '%0 = input 0', '%1 = const i64 7', '%2 = const i64 3',
          '%3 = i64.add %1 %2', '%4 = i64.mul %3 %2', '%5 = i64.sub %4 %4',
          '%6 = i64.mul %0 %5', '%7 = i64.add %0 %6', '%8 = i64.add %7 %3',
          'out %8',
        ],
      },
    ];
    const rows = [];
    for (const w of workloads) {
      const gp = path.join(tmp, `${w.name}.ngraph`);
      const op = path.join(tmp, `${w.name}.opt.ngraph`);
      const cp = path.join(tmp, `${w.name}.cert3`);
      fs.writeFileSync(gp, w.graph.join('\n') + '\n');
      const t0 = performance.now();
      const res = runCmd(nobleBin, ['ngraph', 'optimize', gp, '--out', op, '--cert-out', cp, '--cost', w.cost, '--belt-check']);
      const elapsedMs = Math.round((performance.now() - t0) * 10) / 10;
      assert.equal(res.status, 0, `bench ${w.name} failed:\n${res.stdout}\n${res.stderr}`);
      const line = JSON.parse(res.stdout.trim());
      assert.equal(line.belt_checked, true);
      rows.push({
        workload: w.name,
        cost_model: w.cost,
        orig_nodes: line.original_nodes,
        opt_nodes: line.optimized_nodes,
        belt_instructions: line.belt_instructions,
        sandboxed_total_ms: elapsedMs,
      });
    }
    results['EGG-CASE-10'] = { status: 'passed', benchmarks: rows };
  }

  // ── EGG-CASE-11: Real `noble verify --proof-producer egglog --emit` on algebraic ring contract + egglog-free replay ──
  {
    const cPath = path.join(tmp, 'case11-ring.noble-contract');
    const emitDir = path.join(tmp, 'case11-emit');
    fs.writeFileSync(cPath, [
      '(contract 1 ring-identity',
      '  (input (a I64) (b I64) (c I64))',
      '  (output (y I64))',
      '  (program [ + * ])',
      '  (requires true)',
      '  (ensures (eq (out y) (add (mul (in c) (in a)) (mul (in b) (in a))))))',
    ].join('\n') + '\n');
    const vRes = runCmd(nobleBin, ['verify', cPath, '--proof-producer', 'egglog', '--emit', emitDir]);
    assert.equal(vRes.status, 0, `case11 verify failed:\n${vRes.stdout}\n${vRes.stderr}`);
    const vRep = JSON.parse(vRes.stdout.trim());
    assert.equal(vRep.outcome, 'proved');
    assert.equal(vRep.independent_recheck, true);
    assert.equal(vRep.proof_request.producer, 'egglog');

    const replayEnv = { ...baseEnv };
    delete replayEnv.NOBLE_EGGLOG_WORKER;
    const rRes = runCmd(nobleBin, ['verify', cPath, '--proof', path.join(emitDir, 'MC1Proof.lean')], { env: replayEnv });
    assert.equal(rRes.status, 0, `case11 replay without egglog failed:\n${rRes.stdout}\n${rRes.stderr}`);
    const rRep = JSON.parse(rRes.stdout.trim());
    assert.equal(rRep.outcome, 'proved');
    assert.equal(rRep.independent_recheck, true);
    results['EGG-CASE-11'] = {
      status: 'passed',
      outcome: vRep.outcome,
      independent_recheck: true,
      replay_without_egglog: true,
    };
  }

  // ── EGG-CASE-12: Real `noble verify --proof-producer=egglog` on contextual Datalog range/interval contract ──
  {
    const cPath = path.join(tmp, 'case12-range.noble-contract');
    const emitDir = path.join(tmp, 'case12-emit');
    fs.writeFileSync(cPath, [
      '(contract 1 range-add-five',
      '  (input (x I64) (y I64))',
      '  (output (z I64))',
      '  (program [ + 5 + ])',
      '  (requires (and (and (le 0 (in x)) (le (in x) 10)) (and (le 0 (in y)) (le (in y) 20))))',
      '  (ensures (and (le 5 (out z)) (le (out z) 35))))',
    ].join('\n') + '\n');
    const vRes = runCmd(nobleBin, ['verify', cPath, '--proof-producer=egglog', '--emit', emitDir]);
    assert.equal(vRes.status, 0, `case12 range verify failed:\n${vRes.stdout}\n${vRes.stderr}`);
    const vRep = JSON.parse(vRes.stdout.trim());
    assert.equal(vRep.outcome, 'proved');
    assert.equal(vRep.independent_recheck, true);
    results['EGG-CASE-12'] = {
      status: 'passed',
      outcome: vRep.outcome,
      independent_recheck: true,
      emitted_proof_bytes: fs.statSync(path.join(emitDir, 'MC1Proof.lean')).size,
    };
  }

  // ── EGG-CASE-13: Datalog InRange (guard elimination), IsBit, and OnGrid Lean 4.35 kernel verification ──
  {
    const rangeResp = workerCall({
      mode: 'egg-p1',
      target: 'mc1',
      vars: ['x', 'y'],
      goal: {
        kind: 'in-range',
        expr: {
          op: 'add',
          left: { op: 'mul', left: { op: 'var', name: 'x' }, right: { op: 'lit', value: 2 } },
          right: { op: 'var', name: 'y' },
        },
        lo: 0,
        hi: 50,
      },
      hypotheses: [
        { kind: 'in-range', name: 'hx', expr: { op: 'var', name: 'x' }, lo: 0, hi: 10 },
        { kind: 'in-range', name: 'hy', expr: { op: 'var', name: 'y' }, lo: 0, hi: 20 },
      ],
    });
    assert.equal(rangeResp.status, 'ok');
    const rangeAxioms = checkLeanStrict(rangeResp.lean_theorem);

    const bitResp = workerCall({
      mode: 'egg-p1',
      target: 'mc1',
      vars: ['a', 'b'],
      goal: {
        kind: 'is-bit',
        expr: { op: 'mul', left: { op: 'var', name: 'a' }, right: { op: 'var', name: 'b' } },
      },
      hypotheses: [
        { kind: 'is-bit', name: 'ha', expr: { op: 'var', name: 'a' } },
        { kind: 'in-range', name: 'hb', expr: { op: 'var', name: 'b' }, lo: 0, hi: 1 },
      ],
    });
    assert.equal(bitResp.status, 'ok');
    const bitAxioms = checkLeanStrict(bitResp.lean_theorem);

    const gridResp = workerCall({
      mode: 'egg-p1',
      target: 'mc1',
      vars: ['a', 'b'],
      goal: {
        kind: 'on-grid',
        expr: {
          op: 'add',
          left: { op: 'mul', left: { op: 'var', name: 'a' }, right: { op: 'var', name: 'b' } },
          right: { op: 'lit', value: 16 },
        },
        log2: 4,
      },
      hypotheses: [
        { kind: 'on-grid', name: 'ha', expr: { op: 'var', name: 'a' }, log2: 3 },
        { kind: 'on-grid', name: 'hb', expr: { op: 'var', name: 'b' }, log2: 2 },
      ],
    });
    assert.equal(gridResp.status, 'ok');
    const gridAxioms = checkLeanStrict(gridResp.lean_theorem);

    results['EGG-CASE-13'] = {
      status: 'passed',
      in_range_axioms: rangeAxioms,
      is_bit_axioms: bitAxioms,
      on_grid_axioms: gridAxioms,
    };
  }

  // ── EGG-CASE-14: Fail-closed negative controls for `noble verify --proof-producer egglog` ──
  {
    // 1. False contract (wrapping overflow makes x < x+1 false) MUST return unknown/producer-exhausted, NEVER proved
    const falseRes = runCmd(nobleBin, [
      'verify',
      path.join(root, 'verification/mc1/monotonic.noble-contract'),
      '--proof-producer',
      'egglog',
    ]);
    assert.notEqual(falseRes.status, 0);
    const falseRep = JSON.parse(falseRes.stdout.trim());
    assert.equal(falseRep.outcome, 'unknown');
    assert.equal(falseRep.independent_recheck, false);

    // 2. Tampered worker returning a bogus Lean proof MUST be rejected by Lean consumer
    const bogusSrc = path.join(tmp, 'bogus_contract_worker.rs');
    const bogusBin = path.join(tmp, 'bogus_contract_worker');
    fs.writeFileSync(bogusSrc, `fn main() {
      println!(r#"{{"schema":"noble-egglog-worker/v1","status":"ok","category":"checked-candidate","lean_theorem":"import MC1Obligation\\nnamespace MC1Proof\\ntheorem proof : MC1Obligation.claim := by sorry\\nend MC1Proof\\n","stats":{{"iterations":0,"enodes":0,"elapsed_ms":0}}}}"#);
    }\n`);
    const rc = runCmd(rustcBin, ['-O', bogusSrc, '-o', bogusBin]);
    assert.equal(rc.status, 0, `rustc bogus worker failed: ${rc.stderr}`);
    const bogusRes = runCmd(
      nobleBin,
      ['verify', path.join(root, 'verification/mc1/increment.noble-contract'), '--proof-producer', 'egglog'],
      { env: { ...baseEnv, NOBLE_EGGLOG_WORKER: bogusBin } },
    );
    assert.notEqual(bogusRes.status, 0);
    const bogusRep = JSON.parse(bogusRes.stdout.trim());
    assert.notEqual(bogusRep.outcome, 'proved');
    assert.equal(bogusRep.independent_recheck, false);

    results['EGG-CASE-14'] = {
      status: 'passed',
      false_contract_outcome: falseRep.outcome,
      tampered_sorry_worker_rejected: true,
      tampered_outcome: bogusRep.outcome,
    };
  }

  console.log(JSON.stringify({ schema: 'noble-egglog-e2e/v1', result: 'passed', cases: results }, null, 2));
} finally {
  fs.rmSync(tmp, { recursive: true, force: true });
}
