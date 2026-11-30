#!/usr/bin/env bun
// End-to-end verification suite for `unison-codebase-identity` (UCB-CASE-01..08)
// exercising BOTH `redb` and `sqlite` experimental Aspen-ready codebase DB backends,
// real `noble verify --proof-producer egglog` content-addressed caching, rename-invariant
// impact + `--auto-prove`, alpha-invariant lemma search, pure closure mobility,
// one-shot effect-row handlers, and runnable doc watches.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const nobleBin = process.env.NOBLE_BIN || path.join(os.homedir(), '.cargo-target/debug/noble');
const workerBin = process.env.NOBLE_EGGLOG_WORKER || path.join(os.homedir(), '.cargo-target/release/noble-egglog-worker');
const codebaseBin = process.env.NOBLE_CODEBASE_BIN || path.join(os.homedir(), '.cargo-target/release/noble-codebase');
const leanBin = process.env.NOBLE_LEAN || '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';
const bwrapBin = process.env.NOBLE_BWRAP || '/nix/store/3hqwbwxij9lxhyrf2amsm2xg24xszmmx-bubblewrap-0.12.0/bin/bwrap';
const prlimitBin = process.env.NOBLE_PRLIMIT || '/run/current-system/sw/bin/prlimit';
const systemdRunBin = process.env.NOBLE_SYSTEMD_RUN || '/run/current-system/sw/bin/systemd-run';
const contractLib = process.env.NOBLE_CONTRACT_LIBRARY || path.join(root, 'proofs/mc1');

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

function runCodebase(args, expectFail = false) {
  const res = spawnSync(codebaseBin, args, {
    encoding: 'utf8',
    env: baseEnv,
    maxBuffer: 8 * 1024 * 1024,
  });
  if (expectFail) {
    assert.notEqual(res.status, 0, `expected failure for ${args.join(' ')}, got 0: ${res.stdout}`);
  } else {
    assert.equal(res.status, 0, `noble-codebase failed (${args.join(' ')}):\n${res.stdout}\n${res.stderr}`);
  }
  return JSON.parse(res.stdout.trim());
}

const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-codebase-e2e-'));
const results = {};

try {
  // ── UCB-CASE-01: Dual identity invariants (nominal UserId != OrderId, L14 syntax, alpha rename) ──
  {
    const ws = path.join(tmp, 'ws1');
    fs.mkdirSync(ws);
    fs.writeFileSync(path.join(ws, 'domain.noble'), [
      'module domain@1 [',
      '  opaque UserId [ I64 ]',
      '  opaque OrderId [ I64 ]',
      '  def one-plus-one [ 1 1 + ]',
      '  def two [ 2 ]',
      ']',
    ].join('\n') + '\n');
    fs.writeFileSync(path.join(ws, 'c1.noble-contract'),
      '(contract 1 inc-a (input (x I64)) (output (y I64)) (program [ 1 + ]) (requires true) (ensures (eq (out y) (add (in x) 1))))\n');
    fs.writeFileSync(path.join(ws, 'c2.noble-contract'),
      '(contract 1 inc-b (input (arg I64)) (output (res I64)) (program [ 1 + ]) (requires true) (ensures (eq (out res) (add (in arg) 1))))\n');

    const redbDb = path.join(tmp, 'case01.redb');
    const idx = runCodebase(['--backend', 'redb', '--db', redbDb, 'index', ws]);
    const byName = Object.fromEntries(idx.declarations.map(d => [d.name, d]));
    assert.equal(byName.UserId.structural_hash, byName.OrderId.structural_hash);
    assert.notEqual(byName.UserId.nominal_hash, byName.OrderId.nominal_hash);
    assert.notEqual(byName['one-plus-one'].syntax_hash, byName.two.syntax_hash);
    assert.equal(byName['inc-a'].structural_hash, byName['inc-b'].structural_hash);
    assert.equal(byName['inc-a'].closure_hash, byName['inc-b'].closure_hash);
    assert.notEqual(byName['inc-a'].syntax_hash, byName['inc-b'].syntax_hash);
    results['UCB-CASE-01'] = {
      status: 'passed',
      nominal_distinct: true,
      reflect_syntax_distinct: true,
      alpha_rename_invariant: true,
    };
  }

  // ── UCB-CASE-02: Pluggable redb + sqlite parity & BLAKE3 Aspen snapshot transfer + tamper refusal ──
  {
    const redbDb = path.join(tmp, 'case01.redb');
    const snapFile = path.join(tmp, 'aspen-snap.json');
    const sqliteDb = path.join(tmp, 'case02.sqlite');

    const exp = runCodebase(['--backend', 'redb', '--db', redbDb, 'snapshot-export', '--out', snapFile]);
    assert.equal(exp.schema, 'aspen-codebase-snapshot/v1');
    const imp = runCodebase(['--backend', 'sqlite', '--db', sqliteDb, 'snapshot-import', snapFile]);
    assert.equal(imp.backend, 'sqlite');
    assert.equal(imp.root_blake3, exp.root_blake3);
    assert.equal(imp.definitions_imported, exp.definitions);

    // Tamper 1 byte in snapshot -> MUST fail closed!
    const snapObj = JSON.parse(fs.readFileSync(snapFile, 'utf8'));
    const firstChunk = Object.keys(snapObj.chunks_hex)[0];
    snapObj.chunks_hex[firstChunk] = 'deadbeef';
    const badSnap = path.join(tmp, 'aspen-snap-tampered.json');
    fs.writeFileSync(badSnap, JSON.stringify(snapObj));
    const badDb = path.join(tmp, 'case02-bad.sqlite');
    const badRes = runCodebase(['--backend', 'sqlite', '--db', badDb, 'snapshot-import', badSnap], true);
    assert.equal(badRes.status, 'error');

    results['UCB-CASE-02'] = {
      status: 'passed',
      redb_to_sqlite_root_blake3: exp.root_blake3.slice(0, 16),
      definitions_transferred: imp.definitions_imported,
      tampered_snapshot_refused: true,
    };
  }

  // ── UCB-CASE-03: Content-addressed proof cache (real noble verify --proof-producer egglog) on redb + sqlite ──
  {
    const cPath = path.join(tmp, 'ring.noble-contract');
    fs.writeFileSync(cPath, [
      '(contract 1 ring-law',
      '  (input (a I64) (b I64) (c I64))',
      '  (output (y I64))',
      '  (program [ + * ])',
      '  (requires true)',
      '  (ensures (eq (out y) (add (mul (in c) (in a)) (mul (in b) (in a))))))',
    ].join('\n') + '\n');

    const redbDb = path.join(tmp, 'cache.redb');
    const t0 = performance.now();
    const miss = runCodebase(['--backend', 'redb', '--db', redbDb, 'verify-cached', cPath, '--egglog']);
    const missMs = Math.round(performance.now() - t0);
    assert.equal(miss.cache_hit, false);
    assert.equal(miss.outcome, 'proved');
    assert.equal(miss.independent_recheck, true);

    const t1 = performance.now();
    const hit = runCodebase(['--backend', 'redb', '--db', redbDb, 'verify-cached', cPath, '--egglog']);
    const hitMs = Math.round(performance.now() - t1);
    assert.equal(hit.cache_hit, true);
    assert.equal(hit.outcome, 'proved');
    assert.equal(hit.proof_blake3, miss.proof_blake3);

    // Export redb evidence cache via Aspen snapshot into sqlite -> instant cache HIT in sqlite too!
    const snap = path.join(tmp, 'cache-snap.json');
    const sqliteDb = path.join(tmp, 'cache.sqlite');
    runCodebase(['--backend', 'redb', '--db', redbDb, 'snapshot-export', '--out', snap]);
    runCodebase(['--backend', 'sqlite', '--db', sqliteDb, 'snapshot-import', snap]);
    const sqliteHit = runCodebase(['--backend', 'sqlite', '--db', sqliteDb, 'verify-cached', cPath, '--egglog']);
    assert.equal(sqliteHit.cache_hit, true);
    assert.equal(sqliteHit.outcome, 'proved');

    // False contract MUST NOT be cached
    const falseContract = path.join(root, 'verification/mc1/monotonic.noble-contract');
    const falseRes = runCodebase(['--backend', 'sqlite', '--db', sqliteDb, 'verify-cached', falseContract, '--egglog']);
    assert.equal(falseRes.cache_hit, false);
    assert.equal(falseRes.outcome, 'unknown');
    assert.equal(falseRes.proof_blake3, null);
    const falseRes2 = runCodebase(['--backend', 'sqlite', '--db', sqliteDb, 'verify-cached', falseContract, '--egglog']);
    assert.equal(falseRes2.cache_hit, false);

    results['UCB-CASE-03'] = {
      status: 'passed',
      redb_miss_ms: missMs,
      redb_hit_ms: hitMs,
      sqlite_cross_snapshot_hit: true,
      false_contract_never_cached: true,
    };
  }

  // ── UCB-CASE-04: Rename-invariant impact (0 stale proofs) vs semantic edit (+ --auto-prove) ──
  {
    const ws = path.join(tmp, 'ws4');
    fs.mkdirSync(ws);
    const cPath = path.join(ws, 'law.noble-contract');
    fs.writeFileSync(cPath,
      '(contract 1 add-comm-law (input (a I64) (b I64)) (output (y I64)) (program [ + ]) (requires true) (ensures (eq (out y) (add (in b) (in a)))))\n');
    const db = path.join(tmp, 'impact.sqlite');
    runCodebase(['--backend', 'sqlite', '--db', db, 'index', ws]);
    runCodebase(['--backend', 'sqlite', '--db', db, 'verify-cached', cPath, '--egglog']);

    // Metadata-only rename of parameter names -> 0 stale proofs!
    fs.writeFileSync(cPath,
      '(contract 1 add-comm-law (input (lhs I64) (rhs I64)) (output (sum I64)) (program [ + ]) (requires true) (ensures (eq (out sum) (add (in rhs) (in lhs)))))\n');
    const renameImpact = runCodebase(['--backend', 'sqlite', '--db', db, 'impact', ws]);
    assert.equal(renameImpact.metadata_renames.length, 1);
    assert.equal(renameImpact.semantic_changes.length, 0);
    assert.equal(renameImpact.stale_proofs.length, 0);

    // Semantic edit -> detects stale proof & --auto-prove re-verifies it via egglog!
    fs.writeFileSync(cPath,
      '(contract 1 add-comm-law (input (lhs I64) (rhs I64)) (output (sum I64)) (program [ 0 + + ]) (requires true) (ensures (eq (out sum) (add (in rhs) (in lhs)))))\n');
    const semImpact = runCodebase(['--backend', 'sqlite', '--db', db, 'impact', ws, '--auto-prove']);
    assert.equal(semImpact.semantic_changes.length, 1);
    assert.equal(semImpact.stale_proofs.length, 1);
    assert.equal(semImpact.auto_proved.length, 1);

    results['UCB-CASE-04'] = {
      status: 'passed',
      rename_stale_proofs: renameImpact.stale_proofs.length,
      semantic_stale_proofs: semImpact.stale_proofs.length,
      auto_proved: semImpact.auto_proved,
    };
  }

  // ── UCB-CASE-05: Type/proposition-directed alpha-invariant `find` over `fixtures/bv64-algebra.noble` ──
  {
    const db = path.join(tmp, 'find.redb');
    runCodebase(['--backend', 'redb', '--db', db, 'index', path.join(root, 'fixtures/bv64-algebra.noble')]);
    // Search using completely different variable names (x, y, z instead of a, b, c)!
    const hits = runCodebase([
      '--backend', 'redb', '--db', db, 'find',
      '--query', '(Eq I64 (mul x (add y z)) (add (mul x y) (mul x z)))',
    ]);
    assert.ok(hits.hits.some(h => h.fq_name === 'bv64_algebra@1.mul_add'), `expected mul_add in ${JSON.stringify(hits)}`);
    results['UCB-CASE-05'] = {
      status: 'passed',
      matched_lemmas: hits.hits.map(h => h.fq_name),
    };
  }

  // ── UCB-CASE-06: Data-only closure mobility (redb -> AspenClosureBundle -> sqlite) + non-Data/tamper refusal ──
  {
    const ws = path.join(tmp, 'ws6');
    fs.mkdirSync(ws);
    fs.writeFileSync(path.join(ws, 'mob.noble'), [
      'module mob@1 [',
      '  def inc [ 1 + ]',
      '  def inc2 [ inc inc ]',
      '  def bad-linear [ resource.new ]',
      ']',
    ].join('\n') + '\n');
    const srcDb = path.join(tmp, 'mob-src.redb');
    const dstDb = path.join(tmp, 'mob-dst.sqlite');
    const bundlePath = path.join(tmp, 'inc2.bundle.json');

    runCodebase(['--backend', 'redb', '--db', srcDb, 'index', ws]);
    const bOut = runCodebase(['--backend', 'redb', '--db', srcDb, 'bundle', 'mob@1.inc2', '--out', bundlePath]);
    assert.equal(bOut.definitions_count, 2);

    // Non-Data closure MUST fail closed
    const badMob = runCodebase(['--backend', 'redb', '--db', srcDb, 'bundle', 'mob@1.bad-linear', '--out', path.join(tmp, 'bad.json')], true);
    assert.equal(badMob.status, 'error');

    // Receiver admit into sqlite (fresh then cached)
    const adm1 = runCodebase(['--backend', 'sqlite', '--db', dstDb, 'admit', bundlePath]);
    assert.equal(adm1.admitted, true);
    assert.equal(adm1.already_cached, false);
    const adm2 = runCodebase(['--backend', 'sqlite', '--db', dstDb, 'admit', bundlePath]);
    assert.equal(adm2.already_cached, true);

    // Tampered bundle MUST fail closed
    const badB = JSON.parse(fs.readFileSync(bundlePath, 'utf8'));
    badB.root_fq_name = 'mob@1.forged';
    const badBPath = path.join(tmp, 'tampered.bundle.json');
    fs.writeFileSync(badBPath, JSON.stringify(badB));
    const badAdm = runCodebase(['--backend', 'sqlite', '--db', dstDb, 'admit', badBPath], true);
    assert.equal(badAdm.status, 'error');

    results['UCB-CASE-06'] = {
      status: 'passed',
      bundled_definitions: bOut.definitions_count,
      non_data_refused: true,
      tampered_bundle_refused: true,
      receiver_cache_hit: adm2.already_cached,
    };
  }

  // ── UCB-CASE-07: One-shot effect-row handler substitution + multi-shot/undeclared refusal ──
  {
    const okSpec = path.join(tmp, 'eff-ok.json');
    fs.writeFileSync(okSpec, JSON.stringify({
      declared_effects: ['Clock', 'Store', 'Log'],
      handlers: [
        { effect: 'Clock', resume_multiplicity: 1, fixed_clock: 1000 },
        { effect: 'Store', resume_multiplicity: 1, initial_store: { counter: 7 } },
        { effect: 'Log', resume_multiplicity: 1 },
      ],
      operations: [
        { op: 'clock-now', bind: 't' },
        { op: 'store-get', key: 'counter', bind: 'c' },
        { op: 'add-vars', left: 't', right: 'c', bind: 'res' },
        { op: 'store-put', key: 'counter', value: 8 },
        { op: 'log-emit', message: 'tick-ok' },
      ],
    }));
    const okRes = runCodebase(['effects-test', okSpec]);
    assert.equal(okRes.status, 'ok');
    assert.equal(okRes.bindings.res, 1007);
    assert.equal(okRes.final_store.counter, 8);

    const multiShotSpec = path.join(tmp, 'eff-multishot.json');
    fs.writeFileSync(multiShotSpec, JSON.stringify({
      declared_effects: ['Clock'],
      handlers: [{ effect: 'Clock', resume_multiplicity: 2, fixed_clock: 1 }],
      operations: [{ op: 'clock-now', bind: 't' }],
    }));
    const badRes = runCodebase(['effects-test', multiShotSpec], true);
    assert.equal(badRes.status, 'error');

    results['UCB-CASE-07'] = {
      status: 'passed',
      deterministic_result: okRes.bindings.res,
      multi_shot_refused: true,
    };
  }

  // ── UCB-CASE-08: Runnable `> watch` doc checks + bidirectional `.noble` file export ──
  {
    const watchFile = path.join(tmp, 'watched.noble');
    fs.writeFileSync(watchFile, [
      'module demo@1 [',
      '  def double [ dup + ]',
      '  def inc [ 1 + ]',
      '  def step [ double inc ]',
      ']',
      '> watch 5 step == 11',
      '> watch 10 double 3 + == 23',
    ].join('\n') + '\n');
    const wRes = runCodebase(['watch', watchFile]);
    assert.equal(wRes.status, 'ok');
    assert.equal(wRes.watches.length, 2);
    assert.ok(wRes.watches.every(w => w.passed && Object.keys(w.bound_definitions).length > 0));

    // Bidirectional file export from sqlite store
    const exportDir = path.join(tmp, 'exported-noble');
    const expRes = runCodebase(['--backend', 'sqlite', '--db', path.join(tmp, 'case02.sqlite'), 'export-files', '--out', exportDir]);
    assert.ok(expRes.exported_files.length >= 2);

    results['UCB-CASE-08'] = {
      status: 'passed',
      watches_passed: wRes.watches.length,
      exported_files_count: expRes.exported_files.length,
    };
  }

  console.log(JSON.stringify({ schema: 'noble-codebase-e2e/v1', result: 'passed', cases: results }, null, 2));
} finally {
  fs.rmSync(tmp, { recursive: true, force: true });
}
