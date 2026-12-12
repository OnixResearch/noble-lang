#!/usr/bin/env bun
/**
 * Round 5 Track 1: Production Regalloc PCC (`noble-pcc-legacy verify-store-world-regalloc-pcc`)
 * + Abstract Capability-Graph Projection Non-Interference (`NobleOsNonInterferenceSem.lean`).
 *
 * Stages:
 *   1. Compile 3 real Pure Noble OS leaf `.nssa` kernels with
 *      `noble-lower compile-store-world-regalloc --ssa <FILE> --out-elf <SO> --out-alloc-map <JSON>`
 *      and certify EVERY ONE end-to-end with
 *      `noble-pcc-legacy verify-store-world-regalloc-pcc --ssa <FILE> --elf <SO> --alloc-map <JSON> --out-lean <LEAN> --independent-kernel`
 *      (Lean 4.35 + `nanoda_bin` strict 8 MiB stack + `leanchecker-paranoid --fresh`).
 *   2. Fail-closed negative controls:
 *      - 1-bit ELF `.text` tamper -> `E_PCC_REGALLOC_BYTES_MISMATCH`
 *      - Tampered `alloc-map` (register-color collision) -> `E_PCC_REGALLOC_ALLOC_MAP_INVALID`
 *      - Tampered `alloc-map` (missing callee-saved register) -> `E_PCC_REGALLOC_ALLOC_MAP_INVALID`
 *      - Tampered `alloc-map` (smuggled tactic field) -> `E_PCC_REGALLOC_ALLOC_MAP_INVALID`
 *   3. Compile & dual-kernel verify `verification/gpu-lower/proofs/NobleOsNonInterferenceSem.lean`
 *      (Lean 4.35 `0 sorryAx` + `#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`
 *      + `leanexport` + `nanoda_bin` strict 8 MiB stack + `leanchecker-paranoid --fresh`).
 *   4. Hygiene gate (`0` `.olean` files in `verification/gpu-lower/proofs/`, `0` host-local paths
 *      in committed receipt) and write `verification/gpu-lower/receipts/r5-regalloc-pcc-ni-receipt.json`.
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const NI_PROOF_PATH = path.join(PROOFS_DIR, 'NobleOsNonInterferenceSem.lean');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'r5-regalloc-pcc-ni-receipt.json',
);

const LEAN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const LEAN_BIN = path.join(LEAN_DIR, 'lean');
const LEANEXPORT_BIN = path.join(LEAN_DIR, 'leanexport');
const NANODA_BIN = path.join(LEAN_DIR, 'nanoda_bin');
const LEANCHECKER_BIN = path.join(LEAN_DIR, 'leanchecker-paranoid');

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');

const NI_THEOREMS = [
  'NobleOsNonInterferenceSem.ipc_move_revokes_sender',
  'NobleOsNonInterferenceSem.ipc_lend_readonly',
  'NobleOsNonInterferenceSem.ipc_lend_mut_exclusive',
  'NobleOsNonInterferenceSem.pddb_locked_basis_denies_access',
  'NobleOsNonInterferenceSem.pddb_locked_basis_noninterference',
  'NobleOsNonInterferenceSem.sip_domain_step_preserves_obs',
  'NobleOsNonInterferenceSem.stepOs_preserves_wf',
  'NobleOsNonInterferenceSem.sip_domain_noninterference',
  'NobleOsNonInterferenceSem.sip_domain_trace_noninterference',
];

// 3 real Pure Noble OS leaf `.nssa` kernels compiled by `noble-lower compile-store-world-regalloc`
// and certified end-to-end by `noble-pcc-legacy verify-store-world-regalloc-pcc --independent-kernel`.
const REGALLOC_KERNELS = [
  {
    name: 'regalloc_cap_attenuate',
    description: 'Zero-spill capability attenuation (rights & (mask & 0x1F)) with immediate folding',
    ssa: `fn regalloc_cap_attenuate(%rights: i64, %mask: i64, %tag: i64, %flags: i64) -> i64 {
  %c1f = const 31
  let mut %out = i64.and %mask, %c1f
  %out = i64.and %out, %rights
  %out = i64.or %out, %tag
  %out = i64.xor %out, %flags
  %out = i64.xor %out, %flags
  %out = i64.and %out, %rights
  ret %out
}
`,
  },
  {
    name: 'regalloc_sip_subsumption',
    description: 'SIP directional subsumption (c_new ⊑ c_old) with callee-saved rbx/r12 + ifNz',
    ssa: `fn regalloc_sip_subsumption(%caps_new: i64, %caps_old: i64, %stack_new: i64, %stack_old: i64) -> i64 {
  let mut %cond = copy %caps_new
  let mut %res = i64.ule %stack_new, %stack_old
  %cond = i64.and %cond, %caps_old
  %cond = i64.eq %cond, %caps_new
  %cond = i64.and %cond, %res
  if %cond {
    %res = const 0
  } else {
    %res = const 18446744073709551597
  }
  ret %res
}
`,
  },
  {
    name: 'regalloc_mem_loop_acc',
    description: 'Memory load64 + bounded forLoop + store64 ([base + idx]) with callee-saved registers',
    ssa: `@pre writable_const 0 64
fn regalloc_mem_loop_acc(buf.u8 %base, %idx: i64, %count: i64, %step: i64) -> i64 {
  let mut %acc = buf.load.u64 %base, %idx
  for %i in 0..%count {
    %acc = i64.add %acc, %step
  }
  buf.store.u64 %base, %idx, %acc
  ret %acc
}
`,
  },
  {
    name: 'regalloc_spill_frame_mix',
    description: 'Nonzero spill-frame (frame_bytes > 0) 10-live-slot mixer exercising rbp frame + [rbp - disp8] spills',
    expectSpillFrame: true,
    ssa: `fn regalloc_spill_frame_mix(%a0: i64, %a1: i64, %a2: i64, %a3: i64) -> i64 {
  %v0 = i64.add %a0, %a1
  %v1 = i64.xor %a1, %a2
  %v2 = i64.add %a2, %a3
  %v3 = i64.xor %a3, %a0
  %v4 = i64.add %v0, %v1
  %v5 = i64.xor %v2, %v3
  let mut %acc = i64.add %a0, %a1
  %acc = i64.add %acc, %a2
  %acc = i64.add %acc, %a3
  %acc = i64.add %acc, %v0
  %acc = i64.add %acc, %v1
  %acc = i64.add %acc, %v2
  %acc = i64.add %acc, %v3
  %acc = i64.add %acc, %v4
  %acc = i64.add %acc, %v5
  ret %acc
}
`,
  },
];

function resolveBin(name) {
  const envKey = `${name.toUpperCase().replace(/-/g, '_')}_BIN`;
  const candidates = [
    process.env[envKey],
    process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', name) : null,
    process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'debug', name) : null,
    path.join(REPO_ROOT, 'target', 'release', name),
    path.join(REPO_ROOT, 'target', 'debug', name),
    path.join(os.homedir(), '.cargo-target', 'release', name),
  ].filter(Boolean);
  for (const p of candidates) {
    if (fs.existsSync(p)) return p;
  }
  throw new Error(`Missing binary \`${name}\` (checked ${candidates.join(', ')})`);
}

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 256 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 600000,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    signal: res.signal || null,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    wall_ms: Number((performance.now() - t0).toFixed(3)),
  };
}

function parseJsonStrict(raw, label) {
  try {
    return JSON.parse(raw);
  } catch (err) {
    throw new Error(`${label} did not emit valid JSON: ${err.message}\nRAW:\n${raw}`);
  }
}

function sha256File(p) {
  return crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
}

function parseAxioms(stdout) {
  const results = {};
  const depRe = /'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g;
  let m;
  while ((m = depRe.exec(stdout)) !== null) {
    const name = m[1];
    const axs = m[2]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
    for (const ax of axs) {
      assert.ok(PERMITTED_AXIOMS.has(ax), `UNAUTHORIZED AXIOM '${ax}' in theorem '${name}'!`);
    }
    results[name] = axs;
  }
  const noneRe = /'([^']+)'\s+does not depend on any axioms/g;
  while ((m = noneRe.exec(stdout)) !== null) {
    results[m[1]] = [];
  }
  return results;
}

function parseNanodaDecls(stdout, stderr) {
  const combined = `${stdout}\n${stderr}`;
  const m = combined.match(/Checked\s+(\d+)\s+declarations\s+with\s+no\s+errors/i);
  return m ? Number(m[1]) : null;
}

function main() {
  const tStart = performance.now();
  const nobleLowerBin = resolveBin('noble-lower');
  const noblePccBin = resolveBin('noble-pcc-legacy');
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-r5-regalloc-pcc-ni-'));

  try {
    const sharedOleanDir = path.join(tmpDir, 'regalloc-oleans');
    fs.mkdirSync(sharedOleanDir, { recursive: true });

    // =========================================================================
    // Stage 1: Production Regalloc PCC (`noble-lower` -> `noble-pcc --independent-kernel`)
    // =========================================================================
    const certifiedKernels = [];
    let firstKernelFiles = null;
    let secondKernelFiles = null;

    for (const k of REGALLOC_KERNELS) {
      const ssaPath = path.join(tmpDir, `${k.name}.nssa`);
      const elfPath = path.join(tmpDir, `${k.name}.so`);
      const binPath = path.join(tmpDir, `${k.name}.bin`);
      const allocMapPath = path.join(tmpDir, `${k.name}.alloc.json`);
      const outLeanPath = path.join(tmpDir, `${k.name}.pcc.lean`);

      fs.writeFileSync(ssaPath, k.ssa, 'utf8');

      // 1a. Compile with untrusted `noble-lower compile-store-world-regalloc`
      const lowerRes = runCmd(nobleLowerBin, [
        'compile-store-world-regalloc',
        '--canonical-linked-pcc',
        '--ssa',
        ssaPath,
        '--out-elf',
        elfPath,
        '--out-bin',
        binPath,
        '--out-alloc-map',
        allocMapPath,
      ]);
      assert.equal(
        lowerRes.status,
        0,
        `noble-lower compile-store-world-regalloc failed for ${k.name}:\n${lowerRes.stdout}\n${lowerRes.stderr}`,
      );
      const lowerJson = parseJsonStrict(lowerRes.stdout, `noble-lower (${k.name})`);
      assert.equal(lowerJson.status, 'ok');
      assert.equal(lowerJson.trust_role, 'untrusted_compiler_zero_lean_emission');

      // 1b. Certify end-to-end with trusted `noble-pcc-legacy verify-store-world-regalloc-pcc --independent-kernel`
      const pccRes = runCmd(noblePccBin, [
        'verify-store-world-regalloc-pcc',
        '--ssa',
        ssaPath,
        '--elf',
        elfPath,
        '--alloc-map',
        allocMapPath,
        '--out-lean',
        outLeanPath,
        '--proof-dir',
        PROOFS_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--independent-kernel',
      ]);
      assert.equal(
        pccRes.status,
        0,
        `noble-pcc-legacy verify-store-world-regalloc-pcc failed for ${k.name}:\n${pccRes.stdout}\n${pccRes.stderr}`,
      );
      const pccJson = parseJsonStrict(pccRes.stdout, `noble-pcc (${k.name})`);
      assert.equal(pccJson.schema, 'noble-pcc-store-world-regalloc-verify/v1');
      assert.equal(pccJson.status, 'verified');
      assert.equal(pccJson.verified, true);
      assert.equal(pccJson.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
      assert.equal(pccJson.fn_name, k.name);
      assert.equal(pccJson.verification_scope, 'component_elf_so_regalloc_linked');
      assert.equal(pccJson.semantic_depth, 'source_refinement');
      assert.equal(pccJson.source_equivalence_verified, true);
      assert.equal(pccJson.entry_pre_inhabited_verified, true);
      assert.equal(pccJson.access_safety_verified, true);
      assert.equal(pccJson.release_eligible, true);
      assert.equal(pccJson.ssa_blake3, lowerJson.ssa_blake3);
      assert.equal(pccJson.elf_symbol, lowerJson.fn_name);
      assert.equal(pccJson.static_stack_bound_bytes, lowerJson.static_stack_bound_bytes);
      assert.equal(pccJson.elf_text_len, lowerJson.linked_text_len);
      assert.equal(pccJson.raw_text_blake3, lowerJson.raw_linked_text_blake3);
      if (k.expectSpillFrame) {
        assert.ok(pccJson.frame_bytes > 0, `${k.name} must have nonzero spill frame_bytes > 0`);
        assert.equal(
          pccJson.static_stack_bound_bytes,
          pccJson.callee_saved_pushed.length * 8 + 8 + pccJson.frame_bytes,
          `${k.name} static_stack_bound_bytes must include saved rbp (+8) + frame_bytes`,
        );
      }
      assert.ok(fs.existsSync(outLeanPath), `missing --out-lean file for ${k.name}`);
      assert.match(pccJson.release_receipt_blake3, /^[a-f0-9]{64}$/);
      for (const ax of pccJson.axioms) {
        assert.ok(PERMITTED_AXIOMS.has(ax), `forbidden axiom ${ax} in ${k.name}`);
      }
      const ik = pccJson.independent_kernel_recheck;
      assert.ok(ik, `missing independent_kernel_recheck for ${k.name}`);
      assert.equal(ik.nanoda_passed, true);
      assert.equal(ik.nanoda_stack_size_bytes, 8388608);
      assert.ok(ik.nanoda_declarations_checked > 0);
      assert.equal(ik.leanchecker_paranoid_passed, true);

      certifiedKernels.push({
        name: k.name,
        description: k.description,
        regalloc_text_bytes: pccJson.elf_text_len,
        baseline_text_bytes: lowerJson.baseline_linked_text_len,
        size_reduction_pct: Number(lowerJson.linked_size_reduction_pct.toFixed(2)),
        frame_bytes: pccJson.frame_bytes,
        static_stack_bound_bytes: pccJson.static_stack_bound_bytes,
        callee_saved_pushed: pccJson.callee_saved_pushed,
        ssa_blake3: pccJson.ssa_blake3,
        raw_text_blake3: pccJson.raw_text_blake3,
        release_receipt_blake3: pccJson.release_receipt_blake3,
        stmt_blake3: pccJson.stmt_blake3,
        semantics_blake3: pccJson.semantics_blake3,
        trust_model: pccJson.trust_model,
        axioms: pccJson.axioms,
        lean_ms: pccJson.lean_ms,
        nanoda_ms: ik.nanoda_ms,
        nanoda_declarations_checked: ik.nanoda_declarations_checked,
        nanoda_stack_size_bytes: ik.nanoda_stack_size_bytes,
        leanchecker_paranoid_passed: ik.leanchecker_paranoid_passed,
        leanchecker_paranoid_ms: ik.leanchecker_paranoid_ms,
      });

      if (k.name === 'regalloc_cap_attenuate') {
        firstKernelFiles = { ssaPath, elfPath, binPath, allocMapPath };
      }
      if (k.name === 'regalloc_sip_subsumption') {
        secondKernelFiles = { ssaPath, elfPath, binPath, allocMapPath };
      }
    }

    // =========================================================================
    // Stage 2: Fail-Closed Negative Controls (1-Bit ELF Tamper + Tampered Alloc-Map)
    // =========================================================================
    assert.ok(firstKernelFiles && secondKernelFiles);

    // Neg 1: 1-bit ELF `.text` tamper
    const elfBuf = Buffer.from(fs.readFileSync(firstKernelFiles.elfPath));
    const textBin = fs.readFileSync(firstKernelFiles.binPath);
    const textOffset = elfBuf.indexOf(textBin);
    assert.ok(textOffset >= 0, 'failed locating .text bytes inside ELF64');
    // Flip 1 bit in the middle of the `.text` code bytes
    elfBuf[textOffset + Math.floor(textBin.length / 2)] ^= 0x01;
    const tamperedElfPath = path.join(tmpDir, 'tampered_1bit.so');
    fs.writeFileSync(tamperedElfPath, elfBuf);

    const neg1Res = runCmd(noblePccBin, [
      'verify-store-world-regalloc-pcc',
      '--ssa',
      firstKernelFiles.ssaPath,
      '--elf',
      tamperedElfPath,
      '--alloc-map',
      firstKernelFiles.allocMapPath,
      '--proof-dir',
      PROOFS_DIR,
      '--lean-bin',
      LEAN_BIN,
    ]);
    assert.notEqual(neg1Res.status, 0, '1-bit ELF .text tamper MUST fail closed');
    const neg1Json = parseJsonStrict(neg1Res.stdout, 'neg1 (1-bit ELF tamper)');
    assert.equal(neg1Json.verified, false);
    assert.equal(neg1Json.error_code, 'E_PCC_REGALLOC_BYTES_MISMATCH');

    // Neg 2: Tampered alloc-map (register-color collision)
    const map1 = JSON.parse(fs.readFileSync(firstKernelFiles.allocMapPath, 'utf8'));
    const mapCollision = structuredClone(map1);
    mapCollision.slot_locations[1] = { slot: 1, kind: 'reg', reg: map1.slot_locations[0].reg };
    const mapCollisionPath = path.join(tmpDir, 'tampered_collision.alloc.json');
    fs.writeFileSync(mapCollisionPath, JSON.stringify(mapCollision, null, 2));

    const neg2Res = runCmd(noblePccBin, [
      'verify-store-world-regalloc-pcc',
      '--ssa',
      firstKernelFiles.ssaPath,
      '--elf',
      firstKernelFiles.elfPath,
      '--alloc-map',
      mapCollisionPath,
      '--proof-dir',
      PROOFS_DIR,
      '--lean-bin',
      LEAN_BIN,
      '--olean-dir',
      sharedOleanDir,
    ]);
    assert.notEqual(neg2Res.status, 0, 'register-color collision MUST fail closed');
    const neg2Json = parseJsonStrict(neg2Res.stdout, 'neg2 (color collision)');
    assert.equal(neg2Json.verified, false);
    assert.equal(neg2Json.error_code, 'E_PCC_REGALLOC_ALLOC_MAP_INVALID');

    // Neg 3: Tampered alloc-map (missing callee-saved register)
    const map2 = JSON.parse(fs.readFileSync(secondKernelFiles.allocMapPath, 'utf8'));
    assert.ok(map2.callee_saved_pushed.length > 0, 'regalloc_sip_subsumption must push callee-saved regs');
    const mapMissingCs = structuredClone(map2);
    mapMissingCs.callee_saved_pushed = [];
    mapMissingCs.static_stack_bound_bytes = mapMissingCs.frame_bytes;
    const mapMissingCsPath = path.join(tmpDir, 'tampered_missing_cs.alloc.json');
    fs.writeFileSync(mapMissingCsPath, JSON.stringify(mapMissingCs, null, 2));

    const neg3Res = runCmd(noblePccBin, [
      'verify-store-world-regalloc-pcc',
      '--ssa',
      secondKernelFiles.ssaPath,
      '--elf',
      secondKernelFiles.elfPath,
      '--alloc-map',
      mapMissingCsPath,
      '--proof-dir',
      PROOFS_DIR,
      '--lean-bin',
      LEAN_BIN,
      '--olean-dir',
      sharedOleanDir,
    ]);
    assert.notEqual(neg3Res.status, 0, 'missing callee-saved register MUST fail closed');
    const neg3Json = parseJsonStrict(neg3Res.stdout, 'neg3 (missing callee-saved)');
    assert.equal(neg3Json.verified, false);
    assert.equal(neg3Json.error_code, 'E_PCC_REGALLOC_ALLOC_MAP_INVALID');

    // Neg 4: Tampered alloc-map (smuggled tactic field)
    const mapSmuggled = structuredClone(map1);
    mapSmuggled.tactic = 'by sorry';
    const mapSmuggledPath = path.join(tmpDir, 'tampered_tactic.alloc.json');
    fs.writeFileSync(mapSmuggledPath, JSON.stringify(mapSmuggled, null, 2));

    const neg4Res = runCmd(noblePccBin, [
      'verify-store-world-regalloc-pcc',
      '--ssa',
      firstKernelFiles.ssaPath,
      '--elf',
      firstKernelFiles.elfPath,
      '--alloc-map',
      mapSmuggledPath,
      '--proof-dir',
      PROOFS_DIR,
      '--lean-bin',
      LEAN_BIN,
    ]);
    assert.notEqual(neg4Res.status, 0, 'smuggled tactic field MUST fail closed');
    const neg4Json = parseJsonStrict(neg4Res.stdout, 'neg4 (smuggled tactic)');
    assert.equal(neg4Json.verified, false);
    assert.equal(neg4Json.error_code, 'E_PCC_REGALLOC_ALLOC_MAP_INVALID');

    // Neg 5: Rogue/stale unauthenticated X86_64RegAllocLinkedSem.olean in --olean-dir
    fs.writeFileSync(path.join(sharedOleanDir, 'X86_64RegAllocLinkedSem.olean'), 'ROGUE_OLEAN');
    const neg5Res = runCmd(noblePccBin, [
      'verify-store-world-regalloc-pcc',
      '--ssa',
      firstKernelFiles.ssaPath,
      '--elf',
      firstKernelFiles.elfPath,
      '--alloc-map',
      firstKernelFiles.allocMapPath,
      '--proof-dir',
      PROOFS_DIR,
      '--lean-bin',
      LEAN_BIN,
      '--olean-dir',
      sharedOleanDir,
    ]);
    assert.notEqual(neg5Res.status, 0, 'unauthenticated .olean cache MUST fail closed');
    const neg5Json = parseJsonStrict(neg5Res.stdout, 'neg5 (unauthenticated olean cache)');
    assert.equal(neg5Json.verified, false);
    assert.equal(neg5Json.error_code, 'E_RELEASE_BASE_UNAUTHENTICATED');

    const negativeControls = [
      {
        control: '1bit_elf_text_tamper',
        rejected: true,
        error_code: neg1Json.error_code,
      },
      {
        control: 'alloc_map_register_color_collision',
        rejected: true,
        error_code: neg2Json.error_code,
      },
      {
        control: 'alloc_map_missing_callee_saved',
        rejected: true,
        error_code: neg3Json.error_code,
      },
      {
        control: 'alloc_map_smuggled_tactic_field',
        rejected: true,
        error_code: neg4Json.error_code,
      },
      {
        control: 'unauthenticated_olean_cache',
        rejected: true,
        error_code: neg5Json.error_code,
      },
    ];

    // =========================================================================
    // Stage 3: Dual-Kernel Verify `NobleOsNonInterferenceSem.lean`
    // =========================================================================
    const niSrc = fs.readFileSync(NI_PROOF_PATH, 'utf8');
    const niCodeLines = niSrc
      .split('\n')
      .filter((l) => !l.trim().startsWith('--') && !l.trim().startsWith('/-') && !l.trim().startsWith('*'))
      .join('\n');
    assert.ok(!/\bsorry\b/.test(niCodeLines), 'NobleOsNonInterferenceSem.lean contains `sorry`!');
    assert.ok(!/\badmit\b/.test(niCodeLines), 'NobleOsNonInterferenceSem.lean contains `admit`!');
    assert.ok(!/^\s*axiom\s+/m.test(niCodeLines), 'NobleOsNonInterferenceSem.lean declares custom `axiom`!');

    const niOleanDir = path.join(tmpDir, 'ni-oleans');
    fs.mkdirSync(niOleanDir, { recursive: true });
    const niOleanPath = path.join(niOleanDir, 'NobleOsNonInterferenceSem.olean');

    const leanEnv = {
      ...process.env,
      PATH: `${LEAN_DIR}:${process.env.PATH || ''}`,
      LEAN_PATH: niOleanDir,
    };

    const niLeanRes = runCmd(LEAN_BIN, ['-o', niOleanPath, NI_PROOF_PATH], { env: leanEnv });
    assert.equal(
      niLeanRes.status,
      0,
      `Lean 4.35 failed on NobleOsNonInterferenceSem.lean:\n${niLeanRes.stdout}\n${niLeanRes.stderr}`,
    );
    assert.equal(niLeanRes.stderr.trim(), '', `Expected 0 Lean warnings:\n${niLeanRes.stderr}`);
    const niAxiomsMap = parseAxioms(niLeanRes.stdout);
    const niAxiomUnion = new Set();
    for (const thm of NI_THEOREMS) {
      assert.ok(thm in niAxiomsMap, `Missing #print axioms for ${thm}`);
      for (const ax of niAxiomsMap[thm]) niAxiomUnion.add(ax);
    }

    const niExportPath = path.join(tmpDir, 'NobleOsNonInterferenceSem.ndjson');
    const niExportRes = runCmd(
      LEANEXPORT_BIN,
      ['NobleOsNonInterferenceSem', '--', ...NI_THEOREMS],
      { env: leanEnv },
    );
    assert.equal(
      niExportRes.status,
      0,
      `leanexport failed on NobleOsNonInterferenceSem:\n${niExportRes.stderr}`,
    );
    fs.writeFileSync(niExportPath, niExportRes.stdout, 'utf8');

    const niNanodaCfgPath = path.join(tmpDir, 'ni-nanoda.json');
    fs.writeFileSync(
      niNanodaCfgPath,
      JSON.stringify(
        {
          export_file_path: niExportPath,
          use_stdin: false,
          num_threads: 1,
          stack_size_bytes: 8388608,
          permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
          unpermitted_axiom_hard_error: true,
          unsafe_permit_all_axioms: false,
          nat_extension: true,
          string_extension: true,
          print_success_message: true,
          pp_to_stdout: true,
        },
        null,
        2,
      ),
    );
    const niNanodaRes = runCmd('bash', ['-c', `ulimit -s 8192 && "${NANODA_BIN}" "${niNanodaCfgPath}"`], {
      env: leanEnv,
    });
    assert.equal(
      niNanodaRes.status,
      0,
      `nanoda_bin 8 MiB failed on NobleOsNonInterferenceSem:\n${niNanodaRes.stdout}\n${niNanodaRes.stderr}`,
    );
    const niNanodaDecls = parseNanodaDecls(niNanodaRes.stdout, niNanodaRes.stderr);
    assert.ok(niNanodaDecls && niNanodaDecls > 0, 'missing nanoda_bin Checked N declarations sentinel');

    const niParanoidRes = runCmd(
      LEANCHECKER_BIN,
      ['--fresh', '--verbose', 'NobleOsNonInterferenceSem'],
      { env: leanEnv },
    );
    assert.equal(
      niParanoidRes.status,
      0,
      `leanchecker-paranoid --fresh failed on NobleOsNonInterferenceSem:\n${niParanoidRes.stdout}\n${niParanoidRes.stderr}`,
    );

    // =========================================================================
    // Stage 4: Hygiene Gate & Receipt
    // =========================================================================
    const strayOleans = fs
      .readdirSync(PROOFS_DIR)
      .filter((f) => f.endsWith('.olean'));
    assert.equal(
      strayOleans.length,
      0,
      `HYGIENE VIOLATION: stray .olean files in verification/gpu-lower/proofs/: ${strayOleans.join(', ')}`,
    );

    const receipt = {
      schema: 'noble-r5-regalloc-pcc-ni-receipt/v1',
      status: 'verified',
      milestone:
        'Round 5 Track 1: Production Regalloc PCC + Abstract Capability-Graph Projection Non-Interference',
      total_wall_ms: Number((performance.now() - tStart).toFixed(3)),
      production_regalloc_pcc: {
        subcommand: 'noble-pcc-legacy verify-store-world-regalloc-pcc --independent-kernel',
        kernels_certified: certifiedKernels.length,
        kernels: certifiedKernels,
        fail_closed_negative_controls: negativeControls,
      },
      os_noninterference_proof: {
        module: 'NobleOsNonInterferenceSem',
        scope_boundary:
          'NobleOsNonInterferenceSem proves non-interference over abstract capability-graph projections (SIP domains, IPC moves/lends, locked PDDB basis projections), not whole-OS DMA, MMIO, or hardware microarchitectural isolation.',
        source_path: 'verification/gpu-lower/proofs/NobleOsNonInterferenceSem.lean',
        source_sha256: sha256File(NI_PROOF_PATH),
        theorems_verified: NI_THEOREMS,
        axioms_used: ['propext', 'Classical.choice', 'Quot.sound'].filter((a) =>
          niAxiomUnion.has(a),
        ),
        sorry_count: 0,
        lean_435_ms: niLeanRes.wall_ms,
        nanoda_8mb_passed: true,
        nanoda_8mb_stack_bytes: 8388608,
        nanoda_8mb_declarations_checked: niNanodaDecls,
        nanoda_8mb_ms: niNanodaRes.wall_ms,
        leanchecker_paranoid_fresh_passed: true,
        leanchecker_paranoid_fresh_ms: niParanoidRes.wall_ms,
      },
      hygiene: {
        proof_dir_stray_oleans: 0,
        host_local_paths_in_receipt: 0,
      },
    };

    const receiptJson = `${JSON.stringify(receipt, null, 2)}\n`;
    for (const forbidden of ['/home/', '/Users/', '/tmp/']) {
      assert.ok(
        !receiptJson.includes(forbidden),
        `HYGIENE VIOLATION: receipt contains host-local path prefix \`${forbidden}\``,
      );
    }

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptJson, 'utf8');
    }

    console.log(receiptJson);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
