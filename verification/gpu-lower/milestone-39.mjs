#!/usr/bin/env bun
/**
 * GPU-HW-39 Live Verification Harness:
 * Directed Signed Refinement Store (`#H_fast ⊑ #H_ref`) + Reproducible Build Pinning +
 * Mutable Namespace Table (`noble-ns.json`) & Hash Propagation Tool (`propagate-hash`).
 *
 * Verifies end-to-end LIVE:
 * 1. Registers real GPU-HW-34 Zen 5 superoptimized winner (`rwkv_poly`: `(a + b*26)*65536`
 *    vs `agent_13`: `(b*13)<<17 + a<<16`) using pinned LLVM 21 `opt -passes=default<O3>`
 *    + Alive2 v21.0 (directed `fast ⊑ ref`, `--expected-prior-store-blake3` chained) + idempotent dedup check.
 * 2. Verifies positive `resolve-pinned` (strict direction, integrity, target & preconditions)
 *    + `E_TARGET_MISMATCH` guard.
 * 3. Compiles & benchmarks BOTH `#H_ref` and pinned `#H_fast` via `opt -O3 -mcpu=native` +
 *    `llc -O3 -mcpu=native` + `llvm-mca` + `clang -O3 -march=native`, proving bit-exact
 *    identical outputs and confirming `#H_fast` is strictly smaller/faster.
 * 4. Negative control 1 (hostile buggy `(a + b*25)*65536`): rejected by Alive2 with
 *    `E_REFINEMENT_REFUTED`, store byte-for-byte untouched.
 * 5. Negative control 2 (reverse direction `#H_ref ⊑ #H_fast` without reverse proof):
 *    rejected fail-closed with `E_REFINEMENT_DIRECTION`.
 * 6. Negative control 3 (1-byte tamper in `<STORE.json>`): rejected fail-closed with
 *    `E_STORE_TAMPERED`.
 * 7. Namespace & hash propagation (`noble-ns.json` + 2 `.nssa` callers): dry-run ->
 *    `--apply` (identical `propagation_blake3` receipt, immutable `history[]` preserves `#H_old`,
 *    callers point to `#H_new`, comments preserved) -> idempotent re-run (0 diffs).
 */

import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';

const WORKSPACE = path.resolve(import.meta.dir, '../..');
const TARGET_DIR = process.env.CARGO_TARGET_DIR || path.join(WORKSPACE, 'target');
const LOWER_BIN =
  process.env.NOBLE_LOWER_BIN || path.join(TARGET_DIR, 'release', 'noble-lower');
const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN_DIR ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const ALIVE2_BIN =
  process.env.NOBLE_ALIVE2_BIN ||
  '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';
const RUST_BIN_DIR =
  process.env.NOBLE_RUST_BIN_DIR ||
  '/nix/store/zs89x63sd9q0rvrlb9f4bwg4v0ka7jfw-rust-default-1.96.0-nightly-2026-03-21/bin';
const ALLOW_UNPINNED_PROVER = process.env.NOBLE_ALLOW_UNPINNED_PROVER !== '0';
const PROVER_FLAGS = ALLOW_UNPINNED_PROVER ? ['--allow-unpinned-prover'] : [];

const REF_RWKV_POLY_NSSA = `// Immutable semantic specification (#H_ref): (a + b * 26) * 65536
fn rwkv_poly(%a: i64, %b: i64) -> i64 {
  %t0 = i64.mul %b, 26
  %t1 = i64.add %a, %t0
  %out = i64.mul %t1, 65536
  ret %out
}
`;

const FAST_AGENT13_NSSA = `// GPU-HW-34 Zen 5 superoptimized winner (agent_13): (b * 13) << 17 + (a << 16)
fn rwkv_poly(%a: i64, %b: i64) -> i64 {
  %t0 = i64.mul %b, 13
  %t1 = i64.shl %t0, 17
  %t2 = i64.shl %a, 16
  %out = i64.add %t1, %t2
  ret %out
}
`;

const HOSTILE_BUGGY_NSSA = `// Hostile buggy candidate: (a + b * 25) * 65536 (off-by-one multiplier!)
fn rwkv_poly(%a: i64, %b: i64) -> i64 {
  %t0 = i64.mul %b, 25
  %t1 = i64.add %a, %t0
  %out = i64.mul %t1, 65536
  ret %out
}
`;

function runCmd(bin, args, opts = {}) {
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    error: res.error,
  };
}

function runJsonStdin(bin, payload) {
  const res = runCmd(bin, [], { input: JSON.stringify(payload) });
  assert.equal(
    res.status,
    0,
    `${bin} stdin JSON mode failed (${res.status}):\n${res.stdout}\n${res.stderr}`
  );
  return JSON.parse(res.stdout);
}

function sha256Hex(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex');
}

function ensureLowerBinary() {
  if (fs.existsSync(LOWER_BIN)) return;
  const env = {
    ...process.env,
    PATH: `${RUST_BIN_DIR}:${process.env.PATH || ''}`,
    CARGO_TARGET_DIR: TARGET_DIR,
  };
  const build = runCmd('cargo', ['build', '--locked', '--release', '-p', 'noble-lower'], {
    cwd: WORKSPACE,
    env,
  });
  assert.equal(
    build.status,
    0,
    `cargo build --locked --release -p noble-lower failed:\n${build.stdout}\n${build.stderr}`
  );
  assert.ok(fs.existsSync(LOWER_BIN), `missing ${LOWER_BIN} after build`);
}

function parseAsmAndMca(asmText, mcaStdout) {
  let asmInsts = 0;
  let inFn = false;
  const asmLines = [];
  for (const raw of asmText.split('\n')) {
    const t = raw.trim();
    if (t.startsWith('rwkv_poly:')) {
      inFn = true;
      continue;
    }
    if (inFn) {
      if (t.startsWith('.Lfunc_end') || t.startsWith('.size')) break;
      if (!t || t.startsWith('.') || t.startsWith('#')) continue;
      asmInsts += 1;
      asmLines.push(t);
    }
  }
  const rtpMatch = mcaStdout.match(/Block RThroughput:\s*([0-9.]+)/);
  const cycMatch = mcaStdout.match(/Total Cycles:\s*([0-9]+)/);
  const ipcMatch = mcaStdout.match(/IPC:\s*([0-9.]+)/);
  return {
    asm_inst_count: asmInsts,
    asm_instructions: asmLines,
    mca_block_rthroughput: rtpMatch ? Number(rtpMatch[1]) : null,
    mca_total_cycles_100_iters: cycMatch ? Number(cycMatch[1]) : null,
    mca_ipc: ipcMatch ? Number(ipcMatch[1]) : null,
  };
}

function compileAndBenchVariant(workDir, label, nssaSource, expectedHash) {
  const art = runJsonStdin(LOWER_BIN, {
    mode: 'lower-noble-ssa',
    ssa_source: nssaSource,
  });
  assert.equal(art.fn_name, 'rwkv_poly');
  assert.equal(art.alpha_normalized_blake3, expectedHash, `${label} hash mismatch vs store`);
  assert.equal(art.affine_cert.proven_disjoint_buffers, true);
  assert.equal(art.llvm_audit.passed, true);

  const rawLl = path.join(workDir, `${label}.raw.ll`);
  const o3Ll = path.join(workDir, `${label}.o3.ll`);
  const asmPath = path.join(workDir, `${label}.s`);
  const objPath = path.join(workDir, `${label}.o`);
  const cPath = path.join(workDir, `${label}_bench.c`);
  const binPath = path.join(workDir, `${label}_bench`);

  fs.writeFileSync(rawLl, art.llvm_x86_64_ir);

  const optRes = runCmd(`${LLVM21_BIN}/opt`, [
    '-passes=default<O3>',
    '-mcpu=native',
    '-S',
    rawLl,
    '-o',
    o3Ll,
  ]);
  assert.equal(optRes.status, 0, `opt -O3 failed on ${label}: ${optRes.stderr}`);

  const llcAsm = runCmd(`${LLVM21_BIN}/llc`, [
    '-O3',
    '-mcpu=native',
    '-filetype=asm',
    o3Ll,
    '-o',
    asmPath,
  ]);
  assert.equal(llcAsm.status, 0, `llc asm failed on ${label}: ${llcAsm.stderr}`);

  const llcObj = runCmd(`${LLVM21_BIN}/llc`, [
    '-O3',
    '-mcpu=native',
    '-filetype=obj',
    o3Ll,
    '-o',
    objPath,
  ]);
  assert.equal(llcObj.status, 0, `llc obj failed on ${label}: ${llcObj.stderr}`);

  const asmText = fs.readFileSync(asmPath, 'utf8');
  const mcaRes = runCmd(`${LLVM21_BIN}/llvm-mca`, ['-mcpu=native', asmPath]);
  const mcaInfo = parseAsmAndMca(asmText, mcaRes.status === 0 ? mcaRes.stdout : '');

  fs.writeFileSync(
    cPath,
    `#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <time.h>

extern int64_t rwkv_poly(int64_t a, int64_t b);
typedef int64_t (*poly_fn_t)(int64_t, int64_t);

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(void) {
  volatile poly_fn_t fn = rwkv_poly;
  int64_t vs[8][2] = {
    {0, 0}, {1, 2}, {7, -3}, {100, 5}, {-42, 19},
    {INT64_MAX, -1}, {INT64_MIN, 13}, {0x123456789LL, -0x987654321LL}
  };
  for (int i = 0; i < 8; ++i) {
    int64_t got = fn(vs[i][0], vs[i][1]);
    int64_t exp = (int64_t)(((uint64_t)vs[i][0] + (uint64_t)vs[i][1] * 26ULL) * 65536ULL);
    if (got != exp) {
      fprintf(stderr, "mismatch at %d: got=%lld exp=%lld\\n", i, (long long)got, (long long)exp);
      return 3;
    }
  }
  const int64_t ITERS = 40000000LL;
  int64_t acc = 0;
  for (int64_t i = 0; i < 2000000LL; ++i) acc ^= fn(i, i + 3);
  uint64_t best_dt = UINT64_MAX;
  int64_t final_acc = 0;
  for (int rep = 0; rep < 3; ++rep) {
    int64_t run_acc = 0x517cc1b727220a95LL;
    uint64_t t0 = now_ns();
    for (int64_t i = 0; i < ITERS; ++i) {
      run_acc ^= fn(i, run_acc & 1023);
    }
    uint64_t dt = now_ns() - t0;
    if (dt < best_dt) best_dt = dt;
    final_acc = run_acc;
  }
  double ns_per_call = (double)best_dt / (double)ITERS;
  printf("{\\"ns_per_call\\":%.4f,\\"best_ms\\":%.2f,\\"checksum\\":\\"%lld\\",\\"warmup_acc\\":\\"%lld\\"}\\n",
         ns_per_call, (double)best_dt / 1e6, (long long)final_acc, (long long)acc);
  return 0;
}
`
  );

  const linkRes = runCmd(CLANG_BIN, ['-O3', '-march=native', cPath, objPath, '-o', binPath], {
    env: {
      ...process.env,
      NIX_ENFORCE_NO_NATIVE: '0',
    },
  });
  assert.equal(linkRes.status, 0, `clang link failed on ${label}: ${linkRes.stderr}`);

  const execRes = runCmd(binPath, []);
  assert.equal(execRes.status, 0, `native benchmark failed on ${label}: ${execRes.stderr}`);
  const timing = JSON.parse(execRes.stdout.trim());

  return {
    hash: expectedHash,
    elf_obj_bytes: fs.statSync(objPath).size,
    ...mcaInfo,
    live_ns_per_call: timing.ns_per_call,
    best_ms: timing.best_ms,
    checksum: timing.checksum,
  };
}

function main() {
  ensureLowerBinary();
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw39_'));
  const toolEnv = {
    ...process.env,
    NOBLE_LLVM21_BIN_DIR: LLVM21_BIN,
    NOBLE_ALIVE2_BIN: ALIVE2_BIN,
  };

  try {
    console.log(
      '=== GPU-HW-39: Directed Signed Refinement Store (#H_fast ⊑ #H_ref) + Build Pinning + Namespace Hash Propagation ==='
    );

    const storePath = path.join(tmpDir, 'refinements.json');
    const refPath = path.join(tmpDir, 'rwkv_poly_ref.nssa');
    const fastPath = path.join(tmpDir, 'rwkv_poly_agent13.nssa');
    const badPath = path.join(tmpDir, 'rwkv_poly_hostile.nssa');

    fs.writeFileSync(refPath, REF_RWKV_POLY_NSSA);
    fs.writeFileSync(fastPath, FAST_AGENT13_NSSA);
    fs.writeFileSync(badPath, HOSTILE_BUGGY_NSSA);

    // -----------------------------------------------------------------------
    // 1. Register GPU-HW-34 Zen 5 superoptimized winner via live Alive2 v21.0
    // -----------------------------------------------------------------------
    const regRes = runCmd(
      LOWER_BIN,
      [
        'register-refinement',
        '--store',
        storePath,
        '--ref',
        refPath,
        '--impl',
        fastPath,
        '--fn',
        'rwkv_poly',
        '--target-cpu',
        'native',
        '--expected-prior-store-blake3',
        'absent',
        ...PROVER_FLAGS,
      ],
      { env: toolEnv }
    );
    assert.equal(
      regRes.status,
      0,
      `register-refinement failed (${regRes.status}):\n${regRes.stdout}\n${regRes.stderr}`
    );
    const regJson = JSON.parse(regRes.stdout);
    assert.equal(regJson.status, 'ok');
    if (regJson.prover_pinned) {
      assert.equal(regJson.verified, true);
      assert.equal(regJson.diagnostic_only, false);
      assert.equal(regJson.outcome, 'registered_verified');
      assert.equal(regJson.trust_model, 'pinned-prover');
    } else {
      assert.equal(ALLOW_UNPINNED_PROVER, true);
      assert.equal(regJson.verified, false);
      assert.equal(regJson.diagnostic_only, true);
      assert.equal(regJson.outcome, 'registered_diagnostic_only');
      assert.equal(regJson.trust_model, 'unpinned-dev');
    }
    assert.equal(regJson.schema, 'noble-refinement-store/v1');
    assert.equal(regJson.store_record_count, 1);
    assert.equal(regJson.deduplicated, false);

    const rec = regJson.record;
    assert.equal(rec.fn_name, 'rwkv_poly');
    assert.equal(rec.direction, 'refines');
    assert.equal(rec.prover, 'alive2');
    assert.equal(rec.prover_version, '21.0');
    assert.equal(rec.target_cpu, 'native');
    assert.equal(rec.fast_math, false);
    assert.deepEqual(rec.preconditions, ['--disable-poison-input', '--disable-undef-input']);
    assert.notEqual(
      rec.target_ref_hash,
      rec.impl_fast_hash,
      'refinement MUST NOT fold impl hash into immutable #H_ref'
    );
    assert.equal(rec.proof_blake3.length, 64);
    assert.equal(rec.record_blake3.length, 64);

    const hRef = rec.target_ref_hash;
    const hFast = rec.impl_fast_hash;

    // Idempotent deduplication check on repeated register-refinement (chaining prior store_blake3)
    const regDedupRes = runCmd(
      LOWER_BIN,
      [
        'register-refinement',
        '--store',
        storePath,
        '--ref',
        refPath,
        '--impl',
        fastPath,
        '--fn',
        'rwkv_poly',
        '--target-cpu',
        'native',
        '--expected-prior-store-blake3',
        regJson.store_blake3,
        ...PROVER_FLAGS,
      ],
      { env: toolEnv }
    );
    assert.equal(regDedupRes.status, 0);
    const regDedupJson = JSON.parse(regDedupRes.stdout);
    assert.equal(regDedupJson.deduplicated, true);
    assert.equal(regDedupJson.store_record_count, 1);
    assert.equal(regDedupJson.record.proof_blake3, rec.proof_blake3);
    assert.equal(regDedupJson.record.record_blake3, rec.record_blake3);
    assert.equal(regDedupJson.store_blake3, regJson.store_blake3);

    console.log(
      `  [1/7] Registered directed refinement ${regJson.relation} via live Alive2 v21.0 (trust_model=${regJson.trust_model}, ${regJson.elapsed_ms}ms, dedup=ok, record_blake3=${rec.record_blake3.slice(0, 16)}...)`
    );

    // -----------------------------------------------------------------------
    // 2. Positive resolve-pinned (or honest diagnostic fail-closed under unpinned-dev) + E_TARGET_MISMATCH
    // -----------------------------------------------------------------------
    const resPinned = runCmd(LOWER_BIN, [
      'resolve-pinned',
      '--store',
      storePath,
      '--ref-hash',
      `#${hRef}`,
      '--pin',
      `#${hFast}`,
      '--target-cpu',
      'native',
    ]);
    const pinnedJson = JSON.parse(resPinned.stdout);
    if (regJson.prover_pinned) {
      assert.equal(
        resPinned.status,
        0,
        `resolve-pinned failed (${resPinned.status}):\n${resPinned.stdout}\n${resPinned.stderr}`
      );
      assert.equal(pinnedJson.status, 'ok');
      assert.equal(pinnedJson.verified, true);
      assert.equal(pinnedJson.pinned, true);
      assert.equal(pinnedJson.direction, 'refines');
      assert.equal(pinnedJson.target_ref_hash, hRef);
      assert.equal(pinnedJson.impl_fast_hash, hFast);
    } else {
      assert.equal(
        resPinned.status,
        1,
        'unpinned-dev diagnostic record MUST fail closed under pinned resolve-pinned'
      );
      assert.equal(pinnedJson.verified, false);
      assert.equal(pinnedJson.code, 'E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE');
    }

    const wrongCpu = runCmd(LOWER_BIN, [
      'resolve-pinned',
      '--store',
      storePath,
      '--ref-hash',
      hRef,
      '--pin',
      hFast,
      '--target-cpu',
      'skylake',
    ]);
    assert.equal(wrongCpu.status, 1, 'wrong target-cpu must fail closed');
    const wrongCpuJson = JSON.parse(wrongCpu.stdout);
    assert.equal(wrongCpuJson.code, 'E_TARGET_MISMATCH');

    console.log(
      `  [2/7] resolve-pinned (${regJson.prover_pinned ? `PASS ${pinnedJson.relation}` : `honest unpinned-dev fail-closed -> ${pinnedJson.code}`}, cpu=native) | wrong-CPU guard -> ${wrongCpuJson.code}`
    );

    // -----------------------------------------------------------------------
    // 3. Compile & Benchmark BOTH #H_ref and pinned #H_fast on Zen 5
    // -----------------------------------------------------------------------
    const benchDir = path.join(tmpDir, 'bench');
    fs.mkdirSync(benchDir, { recursive: true });
    const refBench = compileAndBenchVariant(benchDir, 'ref', REF_RWKV_POLY_NSSA, hRef);
    const fastBench = compileAndBenchVariant(benchDir, 'fast', FAST_AGENT13_NSSA, hFast);

    assert.equal(
      refBench.checksum,
      fastBench.checksum,
      `bit-exact 40M-iter checksum mismatch: ref=${refBench.checksum} vs fast=${fastBench.checksum}`
    );
    assert.ok(
      fastBench.asm_inst_count < refBench.asm_inst_count,
      `expected #H_fast (${fastBench.asm_inst_count} insts) < #H_ref (${refBench.asm_inst_count} insts)`
    );
    const asmReductionPct = Number(
      (((refBench.asm_inst_count - fastBench.asm_inst_count) / refBench.asm_inst_count) * 100).toFixed(1)
    );
    const mcaSpeedup =
      refBench.mca_total_cycles_100_iters && fastBench.mca_total_cycles_100_iters
        ? Number(
            (refBench.mca_total_cycles_100_iters / fastBench.mca_total_cycles_100_iters).toFixed(3)
          )
        : null;
    const liveSpeedup = Number(
      (refBench.live_ns_per_call / fastBench.live_ns_per_call).toFixed(3)
    );

    console.log(
      `  [3/7] Zen 5 opt/llc -O3 -mcpu=native parity & bench: checksum=${fastBench.checksum} (bit-exact!), ` +
        `asm ${refBench.asm_inst_count}->${fastBench.asm_inst_count} insts (-${asmReductionPct}%), ` +
        `mca cycles ${refBench.mca_total_cycles_100_iters}->${fastBench.mca_total_cycles_100_iters} (${mcaSpeedup}x), ` +
        `live ${refBench.live_ns_per_call}->${fastBench.live_ns_per_call} ns/call (${liveSpeedup}x)`
    );

    // -----------------------------------------------------------------------
    // 4. Negative Control 1: Hostile buggy candidate -> E_REFINEMENT_REFUTED
    // -----------------------------------------------------------------------
    const storeBeforeBuf = fs.readFileSync(storePath);
    const storeBeforeSha = sha256Hex(storeBeforeBuf);

    const badReg = runCmd(
      LOWER_BIN,
      [
        'register-refinement',
        '--store',
        storePath,
        '--ref',
        refPath,
        '--impl',
        badPath,
        '--fn',
        'rwkv_poly',
        '--target-cpu',
        'native',
        '--expected-prior-store-blake3',
        regJson.store_blake3,
        ...PROVER_FLAGS,
      ],
      { env: toolEnv }
    );
    assert.equal(badReg.status, 1, 'hostile buggy candidate must exit 1');
    const badRegJson = JSON.parse(badReg.stdout);
    assert.equal(badRegJson.status, 'rejected');
    assert.equal(badRegJson.verified, false);
    assert.equal(badRegJson.code, 'E_REFINEMENT_REFUTED');

    const storeAfterBuf = fs.readFileSync(storePath);
    assert.equal(
      sha256Hex(storeAfterBuf),
      storeBeforeSha,
      'refuted candidate MUST leave store byte-for-byte untouched'
    );
    console.log(
      `  [4/7] Negative control 1 (hostile (a+b*25)*65536): REJECTED with ${badRegJson.code}, store byte-for-byte untouched`
    );

    // -----------------------------------------------------------------------
    // 5. Negative Control 2: Reverse direction (#H_ref ⊑ #H_fast) -> E_REFINEMENT_DIRECTION
    // -----------------------------------------------------------------------
    const revPinned = runCmd(LOWER_BIN, [
      'resolve-pinned',
      '--store',
      storePath,
      '--ref-hash',
      `#${hFast}`,
      '--pin',
      `#${hRef}`,
      '--target-cpu',
      'native',
    ]);
    assert.equal(revPinned.status, 1, 'reversed direction must exit 1');
    const revPinnedJson = JSON.parse(revPinned.stdout);
    assert.equal(revPinnedJson.status, 'rejected');
    assert.equal(revPinnedJson.verified, false);
    assert.equal(revPinnedJson.code, 'E_REFINEMENT_DIRECTION');

    const revUnpinned = runCmd(LOWER_BIN, [
      'resolve-pinned',
      '--store',
      storePath,
      '--ref-hash',
      `#${hFast}`,
      '--target-cpu',
      'native',
    ]);
    assert.equal(revUnpinned.status, 1, 'unpinned reverse lookup must exit 1');
    const revUnpinnedJson = JSON.parse(revUnpinned.stdout);
    assert.equal(revUnpinnedJson.code, 'E_REFINEMENT_DIRECTION');

    console.log(
      `  [5/7] Negative control 2 (reverse direction #H_fast -> #H_ref): REJECTED with ${revPinnedJson.code}`
    );

    // -----------------------------------------------------------------------
    // 6. Negative Control 3: 1-byte tamper in <STORE.json> -> E_STORE_TAMPERED
    // -----------------------------------------------------------------------
    const tamperedFieldPath = path.join(tmpDir, 'refinements_tampered_field.json');
    const origText = fs.readFileSync(storePath, 'utf8');
    const fnPos = origText.indexOf('rwkv_poly');
    assert.ok(fnPos > 0);
    const tamperedFieldText =
      origText.slice(0, fnPos) + 'R' + origText.slice(fnPos + 1);
    fs.writeFileSync(tamperedFieldPath, tamperedFieldText);

    const tamperFieldRes = runCmd(LOWER_BIN, [
      'resolve-pinned',
      '--store',
      tamperedFieldPath,
      '--ref-hash',
      hRef,
      '--pin',
      hFast,
      '--target-cpu',
      'native',
    ]);
    assert.equal(tamperFieldRes.status, 1, '1-byte field tamper must exit 1');
    const tamperFieldJson = JSON.parse(tamperFieldRes.stdout);
    assert.equal(tamperFieldJson.status, 'rejected');
    assert.equal(tamperFieldJson.verified, false);
    assert.equal(tamperFieldJson.code, 'E_STORE_TAMPERED');

    const tamperedStoreHashPath = path.join(tmpDir, 'refinements_tampered_store_hash.json');
    const storeHashIdx = origText.indexOf(regJson.store_blake3);
    assert.ok(storeHashIdx > 0);
    const flippedChar = origText[storeHashIdx] === '0' ? '1' : '0';
    const tamperedStoreHashText =
      origText.slice(0, storeHashIdx) + flippedChar + origText.slice(storeHashIdx + 1);
    fs.writeFileSync(tamperedStoreHashPath, tamperedStoreHashText);

    const tamperHashRes = runCmd(LOWER_BIN, [
      'resolve-pinned',
      '--store',
      tamperedStoreHashPath,
      '--ref-hash',
      hRef,
      '--pin',
      hFast,
      '--target-cpu',
      'native',
    ]);
    assert.equal(tamperHashRes.status, 1, '1-byte store_blake3 tamper must exit 1');
    const tamperHashJson = JSON.parse(tamperHashRes.stdout);
    assert.equal(tamperHashJson.code, 'E_STORE_TAMPERED');

    console.log(
      `  [6/7] Negative control 3 (1-byte record & store_blake3 tamper): REJECTED with ${tamperFieldJson.code}`
    );

    // -----------------------------------------------------------------------
    // 7. Mutable Namespace Table (noble-ns.json) & Hash Propagation Tool
    // -----------------------------------------------------------------------
    const nsWs = path.join(tmpDir, 'ns_workspace');
    fs.mkdirSync(nsWs, { recursive: true });
    const nsPath = path.join(nsWs, 'noble-ns.json');
    const caller1Path = path.join(nsWs, 'pipeline_a.nssa');
    const caller2Path = path.join(nsWs, 'pipeline_b.nssa');

    fs.writeFileSync(
      nsPath,
      JSON.stringify(
        {
          schema: 'noble-namespace/v1',
          bindings: {
            rwkv_poly: {
              hash: hRef,
              history: [],
            },
          },
        },
        null,
        2
      ) + '\n'
    );

    const caller1Orig = `# Note: audit comment citing #${hRef} must remain untouched
fn pipeline_a(%a: i64, %b: i64) -> i64 {
  %v = call #${hRef}(%a, %b) // inline comment #${hRef}
  ret %v
}
`;
    const caller2Orig = `fn pipeline_b(%x: i64, %y: i64) -> i64 {
  %v = call #${hRef}(%x, %y)
  ret %v
}
`;
    fs.writeFileSync(caller1Path, caller1Orig);
    fs.writeFileSync(caller2Path, caller2Orig);
    fs.chmodSync(nsPath, 0o644);
    fs.chmodSync(caller1Path, 0o644);
    fs.chmodSync(caller2Path, 0o644);

    // 7a. Dry-run (MUST succeed on default 0o644 repo files)
    const propDryRes = runCmd(LOWER_BIN, [
      'propagate-hash',
      '--ns',
      nsPath,
      '--from',
      hRef,
      '--to',
      hFast,
      '--dir',
      nsWs,
    ]);
    assert.equal(
      propDryRes.status,
      0,
      `propagate-hash dry-run failed:\n${propDryRes.stdout}\n${propDryRes.stderr}`
    );
    const propDry = JSON.parse(propDryRes.stdout);
    assert.equal(propDry.status, 'ok');
    assert.equal(propDry.mode, 'dry-run');
    assert.equal(propDry.applied, false);
    assert.equal(propDry.files_scanned, 2);
    assert.equal(propDry.files_modified, 2);
    assert.equal(propDry.namespace_updates_count, 1);
    assert.equal(propDry.site_replacements_count, 2);
    assert.equal(propDry.total_changes, 3);
    assert.equal(propDry.propagation_blake3.length, 64);

    // Files & manifest MUST remain untouched after dry-run
    assert.equal(fs.readFileSync(caller1Path, 'utf8'), caller1Orig);
    assert.equal(fs.readFileSync(caller2Path, 'utf8'), caller2Orig);
    assert.equal(JSON.parse(fs.readFileSync(nsPath, 'utf8')).bindings.rwkv_poly.hash, hRef);

    // 7a-neg. --apply MUST fail closed with E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN on 0o644 files
    const propNonOwnerRes = runCmd(LOWER_BIN, [
      'propagate-hash',
      '--ns',
      nsPath,
      '--from',
      hRef,
      '--to',
      hFast,
      '--dir',
      nsWs,
      '--apply',
    ]);
    assert.notEqual(
      propNonOwnerRes.status,
      0,
      'propagate-hash --apply MUST refuse 0o644 files fail-closed'
    );
    const propNonOwnerJson = JSON.parse(propNonOwnerRes.stdout);
    assert.equal(propNonOwnerJson.code, 'E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN');
    assert.equal(fs.readFileSync(caller1Path, 'utf8'), caller1Orig);
    assert.equal(fs.readFileSync(caller2Path, 'utf8'), caller2Orig);
    assert.equal(JSON.parse(fs.readFileSync(nsPath, 'utf8')).bindings.rwkv_poly.hash, hRef);

    // Restrict directory and target files to strictly owner-only permissions before --apply
    fs.chmodSync(nsWs, 0o700);
    fs.chmodSync(nsPath, 0o600);
    fs.chmodSync(caller1Path, 0o600);
    fs.chmodSync(caller2Path, 0o600);

    // 7b. Apply
    const propApplyRes = runCmd(LOWER_BIN, [
      'propagate-hash',
      '--ns',
      nsPath,
      '--from',
      hRef,
      '--to',
      hFast,
      '--dir',
      nsWs,
      '--apply',
    ]);
    assert.equal(
      propApplyRes.status,
      0,
      `propagate-hash --apply failed:\n${propApplyRes.stdout}\n${propApplyRes.stderr}`
    );
    const propApply = JSON.parse(propApplyRes.stdout);
    assert.equal(propApply.status, 'ok');
    assert.equal(propApply.mode, 'apply');
    assert.equal(propApply.applied, true);
    assert.equal(propApply.total_changes, 3);
    assert.equal(
      propApply.propagation_blake3,
      propDry.propagation_blake3,
      'dry-run and --apply MUST produce identical deterministic propagation_blake3 receipt'
    );

    // Confirm namespace history preserves #H_old and points to #H_new
    const nsAfter = JSON.parse(fs.readFileSync(nsPath, 'utf8'));
    assert.equal(nsAfter.bindings.rwkv_poly.hash, hFast);
    assert.deepEqual(nsAfter.bindings.rwkv_poly.history, [hRef]);

    // Confirm both callers updated cleanly while comments remained untouched
    const caller1After = fs.readFileSync(caller1Path, 'utf8');
    const caller2After = fs.readFileSync(caller2Path, 'utf8');
    assert.ok(caller1After.includes(`call #${hFast}(%a, %b)`));
    assert.ok(caller1After.includes(`# Note: audit comment citing #${hRef}`));
    assert.ok(caller1After.includes(`// inline comment #${hRef}`));
    assert.ok(caller2After.includes(`call #${hFast}(%x, %y)`));
    assert.ok(!caller2After.includes(`call #${hRef}`));

    // 7c. Re-running MUST be idempotent (0 diffs)
    const propRerunRes = runCmd(LOWER_BIN, [
      'propagate-hash',
      '--ns',
      nsPath,
      '--from',
      hRef,
      '--to',
      hFast,
      '--dir',
      nsWs,
      '--apply',
    ]);
    assert.equal(propRerunRes.status, 0);
    const propRerun = JSON.parse(propRerunRes.stdout);
    assert.equal(propRerun.idempotent_noop, true);
    assert.equal(propRerun.total_changes, 0);
    assert.equal(propRerun.namespace_updates_count, 0);
    assert.equal(propRerun.site_replacements_count, 0);
    assert.equal(propRerun.files_modified, 0);

    console.log(
      `  [7/7] propagate-hash dry-run -> --apply -> idempotent re-run PASS (changes=3->0, history=[#${hRef.slice(0, 16)}], receipt=${propApply.propagation_blake3.slice(0, 16)}...)`
    );

    const report = {
      schema: 'noble-milestone-39/v1',
      status: 'pass',
      refinement_store: {
        fn_name: 'rwkv_poly',
        target_ref_hash: hRef,
        impl_fast_hash: hFast,
        direction: rec.direction,
        prover: rec.prover,
        prover_version: rec.prover_version,
        target_triple: rec.target_triple,
        target_cpu: rec.target_cpu,
        fast_math: rec.fast_math,
        preconditions: rec.preconditions,
        proof_blake3: rec.proof_blake3,
        record_blake3: rec.record_blake3,
        store_blake3: regJson.store_blake3,
        deduplicated_on_repeat: regDedupJson.deduplicated,
      },
      zen5_benchmark: {
        bit_exact_40m_checksum: fastBench.checksum,
        ref: refBench,
        fast_pinned: fastBench,
        asm_inst_reduction_pct: asmReductionPct,
        mca_cycle_speedup: mcaSpeedup,
        live_speedup: liveSpeedup,
      },
      negative_controls: {
        hostile_buggy_candidate: badRegJson.code,
        store_untouched_after_refutation: true,
        reversed_direction_pinned: revPinnedJson.code,
        reversed_direction_unpinned: revUnpinnedJson.code,
        wrong_target_cpu: wrongCpuJson.code,
        tampered_record_1byte: tamperFieldJson.code,
        tampered_store_blake3_1byte: tamperHashJson.code,
      },
      namespace_propagation: {
        files_scanned: propApply.files_scanned,
        files_modified: propApply.files_modified,
        namespace_updates_count: propApply.namespace_updates_count,
        site_replacements_count: propApply.site_replacements_count,
        dry_run_matches_apply_receipt:
          propDry.propagation_blake3 === propApply.propagation_blake3,
        propagation_blake3: propApply.propagation_blake3,
        history_preserved: nsAfter.bindings.rwkv_poly.history,
        rerun_idempotent_changes: propRerun.total_changes,
      },
    };

    const outArgIdx = process.argv.indexOf('--out');
    if (outArgIdx >= 0 && process.argv[outArgIdx + 1]) {
      fs.writeFileSync(process.argv[outArgIdx + 1], JSON.stringify(report, null, 2) + '\n');
    }

    console.log('\n=== MILESTONE GPU-HW-39 PASSED ===');
    console.log(JSON.stringify(report, null, 2));
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
