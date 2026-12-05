#!/usr/bin/env bun
/**
 * Round 6 Track 1 Verification Harness:
 *   Lean 4.35 Machine-Code Hardening Suite —
 *   PKU (`WRPKRU`) Domain Isolation + Constant-Time `secret` Taint +
 *   Zero-Gadget ROP/JOP + Spectre-v1 `SLH` Masking
 *   (`verification/gpu-lower/proofs/X86_64HardeningSem.lean`)
 *
 * Stages:
 *   - Stage 1: Compile `X86_64HardeningSem.lean` in Pure Lean 4.35 into
 *              `/tmp/noble-r6-hardening-olean` (0 warnings, 0 sorry/admit/axiom).
 *   - Stage 2: Audit `#print axioms` on EVERY exported theorem (25/25),
 *              run `leanexport` -> `nanoda_bin` under strict `ulimit -s 8192`
 *              (8 MiB stack, `unpermitted_axiom_hard_error: true`) AND
 *              `leanchecker-paranoid --fresh`.
 *   - Stage 3: Compile 5 real Pure Noble OS kernels (`os_curve25519_id.nssa`,
 *              `os_aead_chacha.nssa`, `os_blake3_auth.nssa`,
 *              `os_cap_arena.nssa`, `os_kv_engine.nssa`) via
 *              `noble-lower compile-store-world` and scan both raw `.text`
 *              bytes (every offset, including unaligned) and `llvm-objdump`
 *              decoded x86-64 instructions to verify:
 *                - 0 `WRPKRU` (`0F 01 EF`) opcodes
 *                - 0 `syscall` (`0F 05`) / `int` (`CD`) opcodes
 *                - 0 unguarded indirect `jmp/call reg` (`FF /2`, `FF /4`) gadgets
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/r6-hardening-pku-ct-slh-receipt.json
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

function resolveBin(envVar, candidates) {
  for (const cand of [process.env[envVar], ...candidates].filter(Boolean)) {
    if (fs.existsSync(cand)) return cand;
  }
  return candidates.filter(Boolean)[0];
}

const NOBLE_LOWER_BIN = resolveBin('NOBLE_LOWER_BIN', [
  process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-lower') : null,
  path.join(REPO_ROOT, 'target', 'release', 'noble-lower'),
  path.join(os.homedir(), '.cargo-target', 'release', 'noble-lower'),
]);

const LEAN_BIN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const LEAN_BIN = path.join(LEAN_BIN_DIR, 'lean');
const LEANEXPORT_BIN = path.join(LEAN_BIN_DIR, 'leanexport');
const NANODA_BIN = path.join(LEAN_BIN_DIR, 'nanoda_bin');
const LEANCHECKER_BIN = path.join(LEAN_BIN_DIR, 'leanchecker-paranoid');

const LLVM_BIN_DIR =
  process.env.NOBLE_LLVM_BIN_DIR ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const LLVM_OBJDUMP_BIN = path.join(LLVM_BIN_DIR, 'llvm-objdump');

const PROOF_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const PROOF_PATH = path.join(PROOF_DIR, 'X86_64HardeningSem.lean');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'r6-hardening-pku-ct-slh-receipt.json',
);

const ALLOWED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

const EXPORTED_THEOREMS = [
  // Part 1: PKU / WRPKRU Domain Isolation
  'X86_64HardeningSem.pku_no_wrpkru_preserves_domain',
  'X86_64HardeningSem.pku_rdpkru_preserves_domain',
  'X86_64HardeningSem.pku_domain_isolation_no_cross_write',
  'X86_64HardeningSem.neg_wrpkru_gadget_rejected',
  'X86_64HardeningSem.pos_rdpkru_accepted',
  // Part 2: Constant-Time secret Taint
  'X86_64HardeningSem.ct_checker_zero_secret_leakage',
  'X86_64HardeningSem.pos_ct_cswap_accepted',
  'X86_64HardeningSem.neg_secret_branch_rejected',
  'X86_64HardeningSem.neg_secret_memaddr_rejected',
  'X86_64HardeningSem.neg_secret_div_rejected',
  // Part 3: Zero-Gadget ROP/JOP
  'X86_64HardeningSem.zero_indirect_gadgets_sound',
  'X86_64HardeningSem.zero_indirect_gadgets_bytes_sound',
  'X86_64HardeningSem.neg_jmp_reg_gadget_rejected',
  'X86_64HardeningSem.neg_call_reg_gadget_rejected',
  'X86_64HardeningSem.neg_syscall_gadget_rejected',
  'X86_64HardeningSem.neg_int80_gadget_rejected',
  'X86_64HardeningSem.pos_direct_only_accepted',
  // Part 4: Spectre-v1 SLH Masking
  'X86_64HardeningSem.slh_pow2_mask_lt',
  'X86_64HardeningSem.slh_cmov_clamp_lt',
  'X86_64HardeningSem.applySlhMask_lt',
  'X86_64HardeningSem.slh_masked_load_in_bounds',
  'X86_64HardeningSem.pos_slh_pow2_accepted',
  'X86_64HardeningSem.pos_slh_cmov_accepted',
  'X86_64HardeningSem.neg_unmasked_spec_load_rejected',
  'X86_64HardeningSem.neg_unmasked_spec_load_can_oob',
];

const OS_KERNELS = [
  'kernels/os/os_curve25519_id.nssa',
  'kernels/os/os_aead_chacha.nssa',
  'kernels/os/os_blake3_auth.nssa',
  'kernels/os/os_cap_arena.nssa',
  'kernels/os/os_kv_engine.nssa',
];

function runCmd(cmd, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(cmd, args, {
    encoding: 'utf8',
    maxBuffer: 128 * 1024 * 1024,
    ...opts,
  });
  const wall_ms = Number((performance.now() - t0).toFixed(3));
  return { ...res, wall_ms };
}

function sha256File(p) {
  return crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
}

function assertNoOleansInProofDir() {
  const oleans = fs.readdirSync(PROOF_DIR).filter((f) => f.endsWith('.olean'));
  assert.equal(oleans.length, 0, `Forbidden .olean files in proof dir: ${oleans.join(', ')}`);
}

function parseAxioms(stdout) {
  const result = {};
  const depRe = /'([^']+)' depends on axioms: \[([\s\S]*?)\]/g;
  for (const m of stdout.matchAll(depRe)) {
    const thm = m[1];
    const axs = m[2]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
    for (const ax of axs) {
      assert.ok(ALLOWED_AXIOMS.has(ax), `Forbidden axiom '${ax}' in theorem ${thm}`);
    }
    result[thm] = axs;
  }
  const noneRe = /'([^']+)' does not depend on any axioms/g;
  for (const m of stdout.matchAll(noneRe)) {
    result[m[1]] = [];
  }
  return result;
}

function parseNanodaDecls(stdout, stderr) {
  const combined = `${stdout}\n${stderr}`;
  const m =
    combined.match(/checked\s+(\d+)\s+declarations/i) ||
    combined.match(/verified\s+(\d+)\s+declarations/i) ||
    combined.match(/(\d+)\s+declarations/i);
  return m ? Number(m[1]) : null;
}

// ---------------------------------------------------------------------------
// Stage 1 & 2: Pure Lean 4.35 + nanoda_bin (8 MiB) + leanchecker-paranoid
// ---------------------------------------------------------------------------
function verifyLeanModule(oleanDir) {
  assert.ok(fs.existsSync(PROOF_PATH), `Missing ${PROOF_PATH}`);
  const leanSrc = fs.readFileSync(PROOF_PATH, 'utf8');
  const leanLines = leanSrc.split('\n').length;
  const proofSha256 = sha256File(PROOF_PATH);

  const stripped = leanSrc.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
  const forbidden = stripped.match(/\b(sorry|admit|axiom)\b/g) || [];
  assert.equal(forbidden.length, 0, `Forbidden tokens in ${PROOF_PATH}: ${forbidden.join(', ')}`);

  const oleanPath = path.join(oleanDir, 'X86_64HardeningSem.olean');
  const leanEnv = {
    ...process.env,
    PATH: `${LEAN_BIN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: oleanDir,
  };

  const t0 = performance.now();
  const compileRes = runCmd(LEAN_BIN, ['-o', oleanPath, PROOF_PATH], { env: leanEnv });
  assert.equal(
    compileRes.status,
    0,
    `X86_64HardeningSem.lean compile failed:\n${compileRes.stderr}\n${compileRes.stdout}`,
  );
  const compileOut = `${compileRes.stdout}\n${compileRes.stderr}`;
  const warningCount = (compileOut.match(/\bwarning:/g) || []).length;
  assert.equal(warningCount, 0, `Expected 0 Lean warnings, found ${warningCount}:\n${compileOut}`);

  // Axiom audit on EVERY exported theorem
  const auditLeanPath = path.join(oleanDir, 'AuditHardeningAxioms.lean');
  fs.writeFileSync(
    auditLeanPath,
    ['import X86_64HardeningSem', ...EXPORTED_THEOREMS.map((t) => `#print axioms ${t}`), ''].join('\n'),
  );
  const auditRes = runCmd(LEAN_BIN, [auditLeanPath], { env: leanEnv });
  assert.equal(auditRes.status, 0, `Axiom audit failed:\n${auditRes.stderr}\n${auditRes.stdout}`);
  const theoremAxioms = parseAxioms(auditRes.stdout);
  const observedSet = new Set();
  for (const thm of EXPORTED_THEOREMS) {
    assert.ok(Object.prototype.hasOwnProperty.call(theoremAxioms, thm), `Missing axiom report for ${thm}`);
    for (const ax of theoremAxioms[thm]) observedSet.add(ax);
  }
  const observedAxioms = [...observedSet].sort();

  // Export to nanoda_bin
  const exportPath = path.join(oleanDir, 'X86_64HardeningSem.export');
  const expRes = runCmd(LEANEXPORT_BIN, ['X86_64HardeningSem', '--', ...EXPORTED_THEOREMS], {
    env: leanEnv,
  });
  assert.equal(expRes.status, 0, `leanexport failed:\n${expRes.stderr}\n${expRes.stdout}`);
  fs.writeFileSync(exportPath, expRes.stdout);
  const exportBytes = Buffer.byteLength(expRes.stdout, 'utf8');
  const exportLines = expRes.stdout.split('\n').filter(Boolean).length;

  const nanodaCfgPath = path.join(oleanDir, 'hardening-nanoda.json');
  fs.writeFileSync(
    nanodaCfgPath,
    JSON.stringify(
      {
        export_file_path: exportPath,
        use_stdin: false,
        num_threads: 1,
        permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
        unpermitted_axiom_hard_error: true,
        unsafe_permit_all_axioms: false,
        nat_extension: true,
        string_extension: true,
        print_success_message: true,
        stack_size_bytes: 8388608,
      },
      null,
      2,
    ),
  );
  const nanodaRes = runCmd('bash', ['-c', `ulimit -s 8192 && "${NANODA_BIN}" "${nanodaCfgPath}"`], {
    env: leanEnv,
  });
  assert.equal(
    nanodaRes.status,
    0,
    `nanoda_bin (8 MiB) FAILED:\n${nanodaRes.stderr}\n${nanodaRes.stdout}`,
  );
  const nanodaDecls = parseNanodaDecls(nanodaRes.stdout, nanodaRes.stderr);
  assert.ok(nanodaDecls !== null && nanodaDecls > 0, `Expected positive nanoda decl count: ${nanodaRes.stdout}`);

  const paranoidRes = runCmd(LEANCHECKER_BIN, ['--fresh', 'X86_64HardeningSem'], { env: leanEnv });
  assert.equal(
    paranoidRes.status,
    0,
    `leanchecker-paranoid --fresh FAILED:\n${paranoidRes.stderr}\n${paranoidRes.stdout}`,
  );

  assertNoOleansInProofDir();

  return {
    verified: true,
    proof_relpath: 'verification/gpu-lower/proofs/X86_64HardeningSem.lean',
    proof_sha256: proofSha256,
    line_count: leanLines,
    exported_theorem_count: EXPORTED_THEOREMS.length,
    exported_theorems: EXPORTED_THEOREMS,
    sorry_count: 0,
    lean_warnings: warningCount,
    axioms: observedAxioms,
    lean_compile_ms: compileRes.wall_ms,
    leanexport_ms: expRes.wall_ms,
    export_bytes: exportBytes,
    export_lines: exportLines,
    nanoda_8mb_passed: true,
    nanoda_8mb_ms: nanodaRes.wall_ms,
    nanoda_declarations_checked: nanodaDecls,
    leanchecker_paranoid_fresh_passed: true,
    leanchecker_paranoid_fresh_ms: paranoidRes.wall_ms,
    total_lean_stage_ms: Number((performance.now() - t0).toFixed(3)),
  };
}

// ---------------------------------------------------------------------------
// Stage 3: Compile & Scan Real Pure Noble OS Kernels (.text bytes + objdump)
// ---------------------------------------------------------------------------
function countRawPattern(buf, pat) {
  let count = 0;
  for (let i = 0; i + pat.length <= buf.length; i++) {
    let match = true;
    for (let j = 0; j < pat.length; j++) {
      if (buf[i + j] !== pat[j]) {
        match = false;
        break;
      }
    }
    if (match) count++;
  }
  return count;
}

function auditProductionOsKernels(workDir) {
  assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `Missing noble-lower binary at ${NOBLE_LOWER_BIN}`);
  assert.ok(fs.existsSync(LLVM_OBJDUMP_BIN), `Missing llvm-objdump binary at ${LLVM_OBJDUMP_BIN}`);

  const results = [];
  let totalTextBytes = 0;
  let totalInstructions = 0;

  for (const relSsa of OS_KERNELS) {
    const absSsa = path.join(REPO_ROOT, relSsa);
    assert.ok(fs.existsSync(absSsa), `Missing OS kernel ${relSsa}`);
    const stem = path.basename(relSsa, '.nssa');
    const outBin = path.join(workDir, `${stem}.bin`);
    const outElf = path.join(workDir, `${stem}.so`);

    const compRes = runCmd(NOBLE_LOWER_BIN, [
      'compile-store-world',
      '--ssa',
      absSsa,
      '--out-bin',
      outBin,
      '--out-elf',
      outElf,
    ]);
    assert.equal(
      compRes.status,
      0,
      `noble-lower compile-store-world failed for ${relSsa}:\n${compRes.stderr}\n${compRes.stdout}`,
    );
    const meta = JSON.parse(compRes.stdout);
    assert.equal(meta.status, 'ok', `Non-ok status for ${relSsa}`);

    const rawBytes = fs.readFileSync(outBin);
    const rawWrpkru = countRawPattern(rawBytes, [0x0f, 0x01, 0xef]);
    const rawRdpkru = countRawPattern(rawBytes, [0x0f, 0x01, 0xee]);
    const rawSyscall = countRawPattern(rawBytes, [0x0f, 0x05]);

    assert.equal(rawWrpkru, 0, `${relSsa}: found ${rawWrpkru} raw WRPKRU (0F 01 EF) byte sequences!`);
    assert.equal(rawSyscall, 0, `${relSsa}: found ${rawSyscall} raw SYSCALL (0F 05) byte sequences!`);

    // Disassemble ELF .text at true instruction boundaries via llvm-objdump
    const dumpRes = runCmd(LLVM_OBJDUMP_BIN, ['-d', '--no-show-raw-insn', outElf]);
    assert.equal(
      dumpRes.status,
      0,
      `llvm-objdump failed for ${relSsa}:\n${dumpRes.stderr}\n${dumpRes.stdout}`,
    );

    const insnLines = dumpRes.stdout
      .split('\n')
      .map((l) => l.trim())
      .filter((l) => /^[0-9a-f]+:\s+/.test(l));

    assert.ok(insnLines.length > 0, `Expected decoded instructions for ${relSsa}`);

    let decodedWrpkru = 0;
    let decodedSyscall = 0;
    let decodedInt = 0;
    let decodedIndirectCtrl = 0;

    for (const line of insnLines) {
      const m = line.match(/^[0-9a-f]+:\s+(\S+)(?:\s+(.*))?$/);
      if (!m) continue;
      const mnem = m[1].toLowerCase();
      const ops = (m[2] || '').trim().toLowerCase();

      if (mnem === 'wrpkru') decodedWrpkru++;
      if (mnem === 'syscall' || mnem === 'sysenter') decodedSyscall++;
      if (mnem === 'int' || mnem === 'int3' || mnem === 'into' || mnem === 'int1') decodedInt++;
      if ((mnem.startsWith('jmp') || mnem.startsWith('call')) && ops.startsWith('*')) {
        decodedIndirectCtrl++;
      }
    }

    assert.equal(decodedWrpkru, 0, `${relSsa}: decoded ${decodedWrpkru} wrpkru instructions!`);
    assert.equal(decodedSyscall, 0, `${relSsa}: decoded ${decodedSyscall} syscall instructions!`);
    assert.equal(decodedInt, 0, `${relSsa}: decoded ${decodedInt} int trap instructions!`);
    assert.equal(
      decodedIndirectCtrl,
      0,
      `${relSsa}: decoded ${decodedIndirectCtrl} indirect jmp/call gadgets!`,
    );

    totalTextBytes += rawBytes.length;
    totalInstructions += insnLines.length;

    results.push({
      kernel_relpath: relSsa,
      fn_name: meta.artifact.fn_name,
      ssa_blake3: meta.artifact.ssa_blake3,
      linked_text_blake3: meta.artifact.linked_text_blake3,
      text_bytes: rawBytes.length,
      decoded_instructions: insnLines.length,
      raw_wrpkru_0f01ef_count: rawWrpkru,
      raw_rdpkru_0f01ee_count: rawRdpkru,
      raw_syscall_0f05_count: rawSyscall,
      decoded_wrpkru_count: decodedWrpkru,
      decoded_syscall_count: decodedSyscall,
      decoded_int_count: decodedInt,
      decoded_indirect_jmp_call_count: decodedIndirectCtrl,
      compile_ms: compRes.wall_ms,
      all_hardening_checks_passed: true,
    });
  }

  return {
    verified: true,
    kernels_audited: results.length,
    total_text_bytes: totalTextBytes,
    total_decoded_instructions: totalInstructions,
    total_wrpkru_opcodes: 0,
    total_syscall_opcodes: 0,
    total_int_opcodes: 0,
    total_indirect_jmp_call_gadgets: 0,
    kernels: results,
  };
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------
function main() {
  const oleanDir = '/tmp/noble-r6-hardening-olean';
  const kernelDir = '/tmp/noble-r6-hardening-kernels';
  fs.rmSync(oleanDir, { recursive: true, force: true });
  fs.rmSync(kernelDir, { recursive: true, force: true });
  fs.mkdirSync(oleanDir, { recursive: true });
  fs.mkdirSync(kernelDir, { recursive: true });

  try {
    const leanResult = verifyLeanModule(oleanDir);
    const osKernelAudit = auditProductionOsKernels(kernelDir);

    const receipt = {
      schema: 'noble-r6-hardening-pku-ct-slh-receipt/v1',
      milestone: 'R6-Track1-Hardening-PKU-CT-ROP-SLH',
      verified: true,
      properties_proved: {
        pku_wrpkru_domain_isolation: {
          theorems: [
            'X86_64HardeningSem.pku_no_wrpkru_preserves_domain',
            'X86_64HardeningSem.pku_rdpkru_preserves_domain',
            'X86_64HardeningSem.pku_domain_isolation_no_cross_write',
          ],
          negative_controls: ['X86_64HardeningSem.neg_wrpkru_gadget_rejected'],
          positive_controls: ['X86_64HardeningSem.pos_rdpkru_accepted'],
        },
        constant_time_secret_taint: {
          theorems: ['X86_64HardeningSem.ct_checker_zero_secret_leakage'],
          negative_controls: [
            'X86_64HardeningSem.neg_secret_branch_rejected',
            'X86_64HardeningSem.neg_secret_memaddr_rejected',
            'X86_64HardeningSem.neg_secret_div_rejected',
          ],
          positive_controls: ['X86_64HardeningSem.pos_ct_cswap_accepted'],
        },
        zero_gadget_rop_jop: {
          theorems: [
            'X86_64HardeningSem.zero_indirect_gadgets_sound',
            'X86_64HardeningSem.zero_indirect_gadgets_bytes_sound',
          ],
          negative_controls: [
            'X86_64HardeningSem.neg_jmp_reg_gadget_rejected',
            'X86_64HardeningSem.neg_call_reg_gadget_rejected',
            'X86_64HardeningSem.neg_syscall_gadget_rejected',
            'X86_64HardeningSem.neg_int80_gadget_rejected',
          ],
          positive_controls: ['X86_64HardeningSem.pos_direct_only_accepted'],
        },
        spectre_v1_slh_masking: {
          theorems: [
            'X86_64HardeningSem.slh_pow2_mask_lt',
            'X86_64HardeningSem.slh_cmov_clamp_lt',
            'X86_64HardeningSem.applySlhMask_lt',
            'X86_64HardeningSem.slh_masked_load_in_bounds',
          ],
          negative_controls: [
            'X86_64HardeningSem.neg_unmasked_spec_load_rejected',
            'X86_64HardeningSem.neg_unmasked_spec_load_can_oob',
          ],
          positive_controls: [
            'X86_64HardeningSem.pos_slh_pow2_accepted',
            'X86_64HardeningSem.pos_slh_cmov_accepted',
          ],
        },
      },
      lean_verification: leanResult,
      production_os_kernel_scan: osKernelAudit,
    };

    const receiptJson = JSON.stringify(receipt, null, 2) + '\n';
    assert.ok(
      !receiptJson.includes('/home/') &&
        !receiptJson.includes('/Users/') &&
        !receiptJson.includes('/tmp/') &&
        !receiptJson.includes('/var/tmp/'),
      'Receipt contains forbidden host-local absolute path!',
    );

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, receiptJson);

    console.log(
      JSON.stringify(
        {
          status: 'ok',
          exported_theorems: leanResult.exported_theorem_count,
          axioms: leanResult.axioms,
          nanoda_8mb_decls: leanResult.nanoda_declarations_checked,
          leanchecker_paranoid_fresh: leanResult.leanchecker_paranoid_fresh_passed,
          os_kernels_audited: osKernelAudit.kernels_audited,
          total_text_bytes: osKernelAudit.total_text_bytes,
          total_decoded_instructions: osKernelAudit.total_decoded_instructions,
          wrpkru_opcodes: osKernelAudit.total_wrpkru_opcodes,
          syscall_opcodes: osKernelAudit.total_syscall_opcodes,
          int_opcodes: osKernelAudit.total_int_opcodes,
          indirect_jmp_call_gadgets: osKernelAudit.total_indirect_jmp_call_gadgets,
        },
        null,
        2,
      ),
    );
  } finally {
    fs.rmSync(oleanDir, { recursive: true, force: true });
    fs.rmSync(kernelDir, { recursive: true, force: true });
    assertNoOleansInProofDir();
  }
}

main();
