#!/usr/bin/env bun
/**
 * Astra 6.2 Phase 2 First End-to-End Milestone:
 *   Frozen Independent NVMe 1.4 Transition Specification in Pure Lean 4.35
 *   Joined With Final PVH-ELF Loaded `os_nvme_queue_exec` Byte Refinement
 *   (`R5_NVME_QUEUE_VADDR = 0x0020_D000`, `3,433 B`)
 *
 * 5-Stage End-to-End Verification Harness:
 *   - Stage 1 (Independent Source-Spec Proof):
 *       Compile `verification/gpu-lower/proofs/NobleNvmeTransitionSpec.lean` in Pure Lean 4.35
 *       into a private `/tmp` directory (0 warnings, 0 sorry/admit/axiom), audit `#print axioms`
 *       on ALL 12 exported theorems (`["propext", "Classical.choice", "Quot.sound"]` only),
 *       run `leanexport` -> `nanoda_bin` under strict `ulimit -s 8192` (8 MiB stack), and
 *       run `leanchecker-paranoid --fresh`.
 *   - Stage 2 (Independent Byte Refinement Proof):
 *       Compile `kernels/os/os_nvme_queue.nssa` via `noble-lower compile-store-world` and
 *       verify via `noble-pcc verify-store-world-pcc --independent-kernel`
 *       (`lean4.35+nanoda-8MB+leanchecker-paranoid`), capturing exact `canonical_ssa_blake3`
 *       and certified `raw_linked_text_blake3` (`3,433 B`).
 *   - Stage 3 (Final PVH-ELF Loader-View Join):
 *       Emit the actual final R5-HW PVH ELF64 via `noble-lower build-pure-noble-os --r5-hw`,
 *       parse its `PT_LOAD` program headers directly in JS (verifying `PF_R | PF_X`, `!PF_W`,
 *       file-backed range), extract the exact `3,433` bytes mapped at `R5_NVME_QUEUE_VADDR`
 *       (`0x0020_D000`), and assert byte-for-byte equality with the Lean-certified
 *       `os_nvme_queue_exec` bytes from Stage 2.
 *   - Stage 4 (Fail-Closed Negative Control + Live AMD Zen 5 `PROT_NONE` Execution):
 *       (a) Flip 1 bit at `R5_NVME_QUEUE_VADDR` in a copy of the final PVH ELF and verify
 *           the loader-view join fails closed (`E_NVME_E2E_ELF_BYTE_MISMATCH`).
 *       (b) Execute the exact extracted final-ELF bytes on live AMD Zen 5 with `PROT_NONE`
 *           guard pages verifying:
 *             - 16 submissions fill SQ; 17th returns `-97` (`ERR_NVME_SQ_FULL`) with 0 byte
 *               mutation across all 16 SQE descriptors and header;
 *             - phase-valid error CQE (`SF != 0`) returns `-96` (`ERR_NVME_IO_STATUS`) and
 *               advances `cq_head` (including wraparound `15 -> 0` flipping `cq_phase`);
 *             - stale-phase CQE returns `1` (`RC_NO_CQE`) with 0 byte mutation.
 *   - Stage 5 (Clean Receipt):
 *       Write `verification/gpu-lower/receipts/p2-nvme-e2e-spec-receipt.json`
 *       (supports `--no-write-receipt`, zero host-local paths, zero `.olean`s in `proofs/`).
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { CFunction, dlopen, FFIType, toArrayBuffer } from 'bun:ffi';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const LEAN_BIN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const LEAN_BIN = path.join(LEAN_BIN_DIR, 'lean');
const LEANEXPORT_BIN = path.join(LEAN_BIN_DIR, 'leanexport');
const NANODA_BIN = path.join(LEAN_BIN_DIR, 'nanoda_bin');
const LEANCHECKER_BIN = path.join(LEAN_BIN_DIR, 'leanchecker-paranoid');

const PROOF_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const SPEC_PROOF_PATH = path.join(PROOF_DIR, 'NobleNvmeTransitionSpec.lean');
const NVME_SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_nvme_queue.nssa');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'p2-nvme-e2e-spec-receipt.json',
);

const R5_NVME_QUEUE_VADDR = 0x0020d000n;
const ALLOWED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const U64_MASK = (1n << 64n) - 1n;

const EXPORTED_THEOREMS = [
  'NobleNvmeTransitionSpec.nvme_init_satisfies_inv',
  'NobleNvmeTransitionSpec.nvme_step_preserves_inv',
  'NobleNvmeTransitionSpec.nvme_trace_preserves_inv',
  'NobleNvmeTransitionSpec.nvme_submit_full_rejects_no_overwrite',
  'NobleNvmeTransitionSpec.nvme_submit_invalid_rejects_no_overwrite',
  'NobleNvmeTransitionSpec.nvme_poll_error_cqe_advances_and_never_strands',
  'NobleNvmeTransitionSpec.nvme_poll_stale_phase_noop',
  'NobleNvmeTransitionSpec.nvme_wraparound_flips_phase_exact',
  'NobleNvmeTransitionSpec.nvme_word_codec_roundtrip',
  'NobleNvmeTransitionSpec.nvme_storeworld_bridge_full_reject',
  'NobleNvmeTransitionSpec.nvme_storeworld_bridge_error_poll',
  'NobleNvmeTransitionSpec.nvme_storeworld_bridge_stale_poll',
];

function resolveBin(name) {
  const envKey = `${name.toUpperCase().replace(/-/g, '_')}_BIN`;
  const candidates = [
    process.env[envKey],
    process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', name) : null,
    path.join(REPO_ROOT, 'target', 'release', name),
    path.join(os.homedir(), '.cargo-target', 'release', name),
  ].filter(Boolean);
  for (const p of candidates) {
    if (fs.existsSync(p)) return p;
  }
  throw new Error(`Missing release binary \`${name}\` (checked ${candidates.join(', ')})`);
}

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 128 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 900000,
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

function sha256Buf(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex');
}

function assertNoOleansInProofDir() {
  const oleans = fs.readdirSync(PROOF_DIR).filter((f) => f.endsWith('.olean'));
  assert.equal(oleans.length, 0, `Forbidden .olean files in proof dir: ${oleans.join(', ')}`);
}

function assertPureAxioms(axioms, label) {
  assert.ok(Array.isArray(axioms), `${label}: axioms must be an array`);
  for (const ax of axioms) {
    assert.ok(ALLOWED_AXIOMS.has(ax), `${label}: forbidden axiom '${ax}'`);
  }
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
    assertPureAxioms(axs, thm);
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

function getCpuModel() {
  try {
    const info = fs.readFileSync('/proc/cpuinfo', 'utf8');
    const m = info.match(/model name\s*:\s*(.+)/);
    return m ? m[1].trim() : os.cpus()?.[0]?.model || 'x86_64';
  } catch {
    return os.cpus()?.[0]?.model || 'x86_64';
  }
}

function readU64LE(u8, off) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  return dv.getBigUint64(off, true);
}

function writeU64LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setBigUint64(off, val & U64_MASK, true);
}

function writeU16LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setUint16(off, val & 0xffff, true);
}

// ============================================================================
// Stage 1: Independent Source-Spec Proof (Pure Lean 4.35 + nanoda 8 MiB + paranoid)
// ============================================================================
function runStage1IndependentSpec(oleanDir) {
  console.log('\n=== [Stage 1] Independent Source-Spec Proof (`NobleNvmeTransitionSpec.lean`) ===');
  assert.ok(fs.existsSync(SPEC_PROOF_PATH), `Missing ${SPEC_PROOF_PATH}`);
  const leanSrc = fs.readFileSync(SPEC_PROOF_PATH, 'utf8');
  const leanLines = leanSrc.split('\n').length;
  const specSha256 = sha256Buf(Buffer.from(leanSrc, 'utf8'));

  // Guard against sorry/admit/axiom outside comments
  const stripped = leanSrc.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
  const forbidden = stripped.match(/\b(sorry|admit|axiom)\b/g) || [];
  assert.equal(forbidden.length, 0, `Forbidden tokens in spec: ${forbidden.join(', ')}`);

  const oleanPath = path.join(oleanDir, 'NobleNvmeTransitionSpec.olean');
  const leanEnv = {
    ...process.env,
    PATH: `${LEAN_BIN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: oleanDir,
  };

  const t0 = performance.now();
  const compileRes = runCmd(LEAN_BIN, ['-o', oleanPath, SPEC_PROOF_PATH], { env: leanEnv });
  assert.equal(
    compileRes.status,
    0,
    `NobleNvmeTransitionSpec.lean compile failed:\n${compileRes.stderr}\n${compileRes.stdout}`,
  );
  const compileOut = `${compileRes.stdout}\n${compileRes.stderr}`;
  const warningCount = (compileOut.match(/\bwarning:/g) || []).length;
  assert.equal(warningCount, 0, `Expected 0 Lean warnings, found ${warningCount}:\n${compileOut}`);

  // Axiom audit on EVERY exported theorem
  const auditPath = path.join(oleanDir, 'AuditNvmeSpecAxioms.lean');
  fs.writeFileSync(
    auditPath,
    ['import NobleNvmeTransitionSpec', ...EXPORTED_THEOREMS.map((t) => `#print axioms ${t}`), ''].join('\n'),
  );
  const auditRes = runCmd(LEAN_BIN, [auditPath], { env: leanEnv });
  assert.equal(auditRes.status, 0, `Axiom audit failed:\n${auditRes.stderr}\n${auditRes.stdout}`);
  const theoremAxioms = parseAxioms(auditRes.stdout);
  const observedSet = new Set();
  for (const thm of EXPORTED_THEOREMS) {
    assert.ok(Object.prototype.hasOwnProperty.call(theoremAxioms, thm), `Missing axiom report for ${thm}`);
    for (const ax of theoremAxioms[thm]) observedSet.add(ax);
  }
  const observedAxioms = [...observedSet].sort();

  // Export & check with nanoda_bin (8 MiB stack)
  const exportPath = path.join(oleanDir, 'NobleNvmeTransitionSpec.export');
  const expRes = runCmd(LEANEXPORT_BIN, ['NobleNvmeTransitionSpec', '--', ...EXPORTED_THEOREMS], {
    env: leanEnv,
  });
  assert.equal(expRes.status, 0, `leanexport failed:\n${expRes.stderr}\n${expRes.stdout}`);
  fs.writeFileSync(exportPath, expRes.stdout);

  const nanodaCfgPath = path.join(oleanDir, 'nvme-spec-nanoda.json');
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

  // Check with leanchecker-paranoid --fresh
  const paranoidRes = runCmd(LEANCHECKER_BIN, ['--fresh', 'NobleNvmeTransitionSpec'], { env: leanEnv });
  assert.equal(
    paranoidRes.status,
    0,
    `leanchecker-paranoid --fresh FAILED:\n${paranoidRes.stderr}\n${paranoidRes.stdout}`,
  );

  assertNoOleansInProofDir();
  console.log(
    `[Stage 1 PASS] NobleNvmeTransitionSpec.lean (${leanLines} lines, ${EXPORTED_THEOREMS.length} theorems) VERIFIED | axioms=${JSON.stringify(observedAxioms)} | nanoda_8MiB=${nanodaDecls} decls (${nanodaRes.wall_ms} ms) | paranoid=${paranoidRes.wall_ms} ms`,
  );

  return {
    verified: true,
    spec_relpath: 'verification/gpu-lower/proofs/NobleNvmeTransitionSpec.lean',
    spec_sha256: specSha256,
    line_count: leanLines,
    exported_theorem_count: EXPORTED_THEOREMS.length,
    exported_theorems: EXPORTED_THEOREMS,
    sorry_count: 0,
    lean_warnings: warningCount,
    axioms: observedAxioms,
    lean_compile_ms: compileRes.wall_ms,
    nanoda_passed: true,
    nanoda_ms: nanodaRes.wall_ms,
    nanoda_declarations_checked: nanodaDecls,
    nanoda_stack_size_bytes: 8388608,
    leanchecker_paranoid_passed: true,
    leanchecker_paranoid_ms: paranoidRes.wall_ms,
    wall_ms: Number((performance.now() - t0).toFixed(3)),
  };
}

// ============================================================================
// Stage 2: Independent Byte Refinement Proof (`os_nvme_queue.nssa`)
// ============================================================================
function runStage2ByteRefinement(nobleLowerBin, noblePccBin, tmpDir, swOleanDir) {
  console.log('\n=== [Stage 2] Independent Byte Refinement (`kernels/os/os_nvme_queue.nssa`) ===');
  const elfPath = path.join(tmpDir, 'os_nvme_queue_exec.so');
  const witnessPath = path.join(tmpDir, 'os_nvme_queue_exec.witness.json');
  const binPath = path.join(tmpDir, 'os_nvme_queue_exec.bin');

  const compRes = runCmd(nobleLowerBin, [
    'compile-store-world',
    '--ssa',
    NVME_SSA_PATH,
    '--out-elf',
    elfPath,
    '--out-witness',
    witnessPath,
    '--out-bin',
    binPath,
  ]);
  assert.equal(compRes.status, 0, `compile-store-world failed:\n${compRes.stderr}\n${compRes.stdout}`);
  const compJson = parseJsonStrict(compRes.stdout, 'compile-store-world');
  assert.equal(compJson.status, 'ok');
  const art = compJson.artifact;
  assert.equal(art.fn_name, 'os_nvme_queue_exec');
  assert.equal(art.call_site_count, 0);

  const rawBin = fs.readFileSync(binPath);
  assert.equal(rawBin.length, art.linked_text_len);

  const pccRes = runCmd(noblePccBin, [
    'verify-store-world-pcc',
    '--ssa',
    NVME_SSA_PATH,
    '--elf',
    elfPath,
    '--witness',
    witnessPath,
    '--olean-dir',
    swOleanDir,
    '--independent-kernel',
  ]);
  assert.equal(pccRes.status, 0, `verify-store-world-pcc failed:\n${pccRes.stderr}\n${pccRes.stdout}`);
  const pccJson = parseJsonStrict(pccRes.stdout, 'verify-store-world-pcc');
  assert.equal(pccJson.status, 'verified');
  assert.equal(pccJson.verified, true);
  assert.equal(pccJson.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
  assert.equal(pccJson.fn_name, 'os_nvme_queue_exec');
  assert.equal(pccJson.ssa_blake3, art.ssa_blake3);
  assert.equal(pccJson.raw_linked_text_blake3, art.raw_linked_text_blake3);
  assert.equal(pccJson.linked_text_len, art.linked_text_len);
  assertPureAxioms(pccJson.axioms, 'os_nvme_queue_exec');
  assert.equal(pccJson.entry_pre_nonvacuous_verified, true);
  assert.equal(pccJson.inclusive_resource_verified, true);
  assert.equal(pccJson.independent_kernel_recheck.nanoda_passed, true);
  assert.equal(pccJson.independent_kernel_recheck.nanoda_stack_size_bytes, 8388608);
  assert.equal(pccJson.independent_kernel_recheck.leanchecker_paranoid_passed, true);
  assertPureAxioms(pccJson.independent_kernel_recheck.axioms, 'os_nvme_queue_exec recheck');

  const verifiedCodeBuf = Buffer.from(pccJson.verified_linked_text_hex, 'hex');
  assert.equal(Buffer.compare(verifiedCodeBuf, rawBin), 0);

  console.log(
    `[Stage 2 PASS] os_nvme_queue_exec (${pccJson.linked_text_len} B) VERIFIED | ssa_b3=${pccJson.ssa_blake3.slice(0, 16)}... | code_b3=${pccJson.raw_linked_text_blake3.slice(0, 16)}... | lean=${pccJson.lean_ms} ms | nanoda=${pccJson.independent_kernel_recheck.nanoda_ms} ms | paranoid=${pccJson.independent_kernel_recheck.leanchecker_paranoid_ms} ms`,
  );

  return {
    verifiedCodeBuf,
    canonical_ssa_blake3: pccJson.ssa_blake3,
    certified_code_blake3: pccJson.raw_linked_text_blake3,
    certified_code_sha256: sha256Buf(verifiedCodeBuf),
    linked_text_len: pccJson.linked_text_len,
    static_stack_bound_bytes: art.static_stack_bound_bytes,
    axioms: pccJson.axioms,
    lean_ms: pccJson.lean_ms,
    nanoda_ms: pccJson.independent_kernel_recheck.nanoda_ms,
    leanchecker_paranoid_ms: pccJson.independent_kernel_recheck.leanchecker_paranoid_ms,
  };
}

// ============================================================================
// Stage 3: Final PVH-ELF Loader-View Join (`R5_NVME_QUEUE_VADDR = 0x0020_D000`)
// ============================================================================
function extractLoadedRxBytesFromElf(elfBuf, targetVaddr, targetLen) {
  const view = new DataView(elfBuf.buffer, elfBuf.byteOffset, elfBuf.byteLength);
  assert.equal(elfBuf[0], 0x7f, 'ELF magic 0');
  assert.equal(elfBuf[1], 0x45, 'ELF magic E');
  assert.equal(elfBuf[2], 0x4c, 'ELF magic L');
  assert.equal(elfBuf[3], 0x46, 'ELF magic F');
  assert.equal(elfBuf[4], 2, 'ELFCLASS64');

  const e_phoff = Number(view.getBigUint64(32, true));
  const e_phentsize = view.getUint16(54, true);
  const e_phnum = view.getUint16(56, true);
  assert.equal(e_phentsize, 56, 'ELF64 program header entry size == 56');

  const PT_LOAD = 1;
  const PF_X = 1;
  const PF_W = 2;
  const PF_R = 4;

  let wxLoadSegments = 0;
  let matched = null;

  for (let i = 0; i < e_phnum; i++) {
    const off = e_phoff + i * e_phentsize;
    const p_type = view.getUint32(off, true);
    if (p_type !== PT_LOAD) continue;
    const p_flags = view.getUint32(off + 4, true);
    const p_offset = view.getBigUint64(off + 8, true);
    const p_vaddr = view.getBigUint64(off + 16, true);
    const p_filesz = view.getBigUint64(off + 32, true);
    const p_memsz = view.getBigUint64(off + 40, true);

    if ((p_flags & PF_W) !== 0 && (p_flags & PF_X) !== 0) {
      wxLoadSegments++;
    }

    const endVaddr = targetVaddr + BigInt(targetLen);
    if (targetVaddr >= p_vaddr && endVaddr <= p_vaddr + p_filesz) {
      assert.equal(p_flags & (PF_R | PF_X), PF_R | PF_X, 'NVMe PT_LOAD must be PF_R | PF_X');
      assert.equal(p_flags & PF_W, 0, 'NVMe PT_LOAD must NOT be writable (!PF_W)');
      const fileStart = Number(p_offset + (targetVaddr - p_vaddr));
      const fileEnd = fileStart + targetLen;
      assert.ok(fileEnd <= elfBuf.length, 'Extracted slice must be within file bounds');
      matched = {
        phdr_index: i,
        p_flags,
        p_vaddr: `0x${p_vaddr.toString(16).padStart(8, '0')}`,
        p_filesz: Number(p_filesz),
        p_memsz: Number(p_memsz),
        file_offset: fileStart,
        bytes: Buffer.from(elfBuf.subarray(fileStart, fileEnd)),
      };
    }
  }

  assert.equal(wxLoadSegments, 0, 'Final PVH ELF must have 0 W+X PT_LOAD segments');
  assert.ok(matched !== null, `No RX PT_LOAD segment covers vaddr 0x${targetVaddr.toString(16)}`);
  return matched;
}

function joinElfWithCertifiedBytes(elfBuf, targetVaddr, certifiedBuf) {
  const extracted = extractLoadedRxBytesFromElf(elfBuf, targetVaddr, certifiedBuf.length);
  if (Buffer.compare(extracted.bytes, certifiedBuf) !== 0) {
    const err = new Error('E_NVME_E2E_ELF_BYTE_MISMATCH');
    err.code = 'E_NVME_E2E_ELF_BYTE_MISMATCH';
    throw err;
  }
  return extracted;
}

function runStage3FinalPvhElfJoin(nobleLowerBin, tmpDir, stage2) {
  console.log('\n=== [Stage 3] Final PVH-ELF Loader-View Join (`R5_NVME_QUEUE_VADDR = 0x0020d000`) ===');
  const pvhElfPath = path.join(tmpDir, 'noble-os-r5-hw.elf');
  const buildRes = runCmd(nobleLowerBin, [
    'build-pure-noble-os',
    '--r5-hw',
    '--out',
    pvhElfPath,
  ]);
  assert.equal(
    buildRes.status,
    0,
    `build-pure-noble-os --r5-hw failed:\n${buildRes.stderr}\n${buildRes.stdout}`,
  );
  const buildJson = parseJsonStrict(buildRes.stdout, 'build-pure-noble-os --r5-hw');
  assert.equal(buildJson.built, true);
  assert.equal(buildJson.zero_wx_segments, true);

  const elfBuf = fs.readFileSync(pvhElfPath);
  const extracted = joinElfWithCertifiedBytes(elfBuf, R5_NVME_QUEUE_VADDR, stage2.verifiedCodeBuf);

  console.log(
    `[Stage 3 PASS] Final R5-HW PVH ELF (${elfBuf.length} B) PT_LOAD[${extracted.phdr_index}] RX !W at 0x0020d000 (${extracted.bytes.length} B) == Lean-certified os_nvme_queue_exec (100% byte-for-byte match!)`,
  );

  return {
    elfBuf,
    extracted,
    final_pvh_elf_size_bytes: elfBuf.length,
    final_pvh_elf_sha256: sha256Buf(elfBuf),
    final_pvh_elf_blake3: buildJson.elf_blake3 || null,
    build_ms: buildRes.wall_ms,
  };
}

// ============================================================================
// Stage 4: Fail-Closed Negative Control + Live AMD Zen 5 `PROT_NONE` Execution
// ============================================================================
function runStage4NegControlAndLiveZen5(elfBuf, extracted, verifiedCodeBuf) {
  console.log('\n=== [Stage 4] Fail-Closed 1-Bit Tamper Control + Live AMD Zen 5 `PROT_NONE` Execution ===');

  // 4a: 1-bit tamper at R5_NVME_QUEUE_VADDR in copy of final PVH ELF MUST fail closed
  const tamperedElf = Buffer.from(elfBuf);
  tamperedElf[extracted.file_offset + Math.floor(verifiedCodeBuf.length / 2)] ^= 0x01;
  let tamperErrorCode = null;
  try {
    joinElfWithCertifiedBytes(tamperedElf, R5_NVME_QUEUE_VADDR, verifiedCodeBuf);
  } catch (err) {
    tamperErrorCode = err.code || err.message;
  }
  assert.equal(
    tamperErrorCode,
    'E_NVME_E2E_ELF_BYTE_MISMATCH',
    `Expected E_NVME_E2E_ELF_BYTE_MISMATCH on 1-bit ELF tamper, got ${tamperErrorCode}`,
  );

  // 4b: Execute the exact extracted final-ELF bytes on live AMD Zen 5 with PROT_NONE guard pages
  const libc = dlopen('libc.so.6', {
    mmap: {
      args: [FFIType.u64, FFIType.u64, FFIType.i32, FFIType.i32, FFIType.i32, FFIType.i64],
      returns: FFIType.u64,
    },
    mprotect: {
      args: [FFIType.u64, FFIType.u64, FFIType.i32],
      returns: FFIType.i32,
    },
    munmap: {
      args: [FFIType.u64, FFIType.u64],
      returns: FFIType.i32,
    },
  });

  function mmapOrThrow(len, prot) {
    const p = BigInt(libc.symbols.mmap(0n, BigInt(len), prot, 0x22 /* MAP_PRIVATE|MAP_ANONYMOUS */, -1, 0n));
    assert.notEqual(p, U64_MASK, 'mmap failed');
    return p;
  }

  function allocGuarded(byteLen) {
    const base = mmapOrThrow(3 * 4096, 3 /* PROT_READ|PROT_WRITE */);
    assert.equal(libc.symbols.mprotect(base, 4096n, 0 /* PROT_NONE */), 0);
    assert.equal(libc.symbols.mprotect(base + 8192n, 4096n, 0 /* PROT_NONE */), 0);
    const dataPtr = base + 4096n;
    const u8 = new Uint8Array(toArrayBuffer(Number(dataPtr), 0, byteLen));
    return { base, ptr: dataPtr, u8 };
  }

  const codePage = mmapOrThrow(4096, 3);
  const codeU8 = new Uint8Array(toArrayBuffer(Number(codePage), 0, 4096));
  codeU8.fill(0xcc);
  codeU8.set(extracted.bytes, 0);
  assert.equal(libc.symbols.mprotect(codePage, 4096n, 5 /* PROT_READ|PROT_EXEC */), 0);

  const nvmeFn = new CFunction({
    ptr: Number(codePage),
    args: [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
    returns: FFIType.i64,
  });

  const gNvme = allocGuarded(4096);
  const gIo = allocGuarded(64);
  gNvme.u8.fill(0);
  gIo.u8.fill(0);

  // Initialize queue state matching nvmeInitState: qsize=16, cq_phase=1, max_lba=2048
  writeU64LE(gNvme.u8, 0, 16n);
  writeU64LE(gNvme.u8, 8, 0n);
  writeU64LE(gNvme.u8, 16, 0n);
  writeU64LE(gNvme.u8, 24, 1n);
  writeU64LE(gNvme.u8, 32, 2048n);
  writeU64LE(gNvme.u8, 40, 0n);
  writeU64LE(gNvme.u8, 48, 0n);

  // (1) Fill all 16 SQ slots -> all 16 succeed (rc == 0)
  for (let i = 0; i < 16; i++) {
    gIo.u8.fill(0);
    writeU64LE(gIo.u8, 0, 2n); // READ
    writeU64LE(gIo.u8, 8, 1n); // NSID = 1
    writeU64LE(gIo.u8, 16, BigInt(i * 4)); // slba
    writeU64LE(gIo.u8, 24, 1n); // nlb = 1
    writeU64LE(gIo.u8, 32, BigInt((0x100 + i) * 4096)); // 4 KiB aligned PRP1
    const rc = BigInt(nvmeFn(gNvme.ptr, gIo.ptr, 1n, 0n));
    assert.equal(rc, 0n, `Submit #${i} must succeed`);
  }

  // (2) 17th submit MUST return -97 (ERR_NVME_SQ_FULL) with ZERO byte mutation!
  gIo.u8.fill(0);
  writeU64LE(gIo.u8, 0, 2n);
  writeU64LE(gIo.u8, 8, 1n);
  writeU64LE(gIo.u8, 16, 64n);
  writeU64LE(gIo.u8, 24, 1n);
  writeU64LE(gIo.u8, 32, 0x200000n);
  const snapNvmeFull = new Uint8Array(gNvme.u8);
  const snapIoFull = new Uint8Array(gIo.u8);
  const rc17 = BigInt(nvmeFn(gNvme.ptr, gIo.ptr, 1n, 0n));
  assert.equal(rc17, -97n, '17th submit on full SQ must return -97 (ERR_NVME_SQ_FULL)');
  assert.equal(Buffer.compare(gNvme.u8, snapNvmeFull), 0, 'Full SQ rejection must NOT mutate %nvme');
  assert.equal(Buffer.compare(gIo.u8, snapIoFull), 0, 'Full SQ rejection must NOT mutate %io');

  // (3) Stale-phase CQE MUST return 1 (RC_NO_CQE) with ZERO byte mutation!
  const cqe0Off = 1088;
  writeU16LE(gNvme.u8, cqe0Off + 12, 0); // cid = 0
  writeU16LE(gNvme.u8, cqe0Off + 14, 0); // phase=0 != cq_phase(1)
  const snapNvmeStale = new Uint8Array(gNvme.u8);
  const snapIoStale = new Uint8Array(gIo.u8);
  const rcStale = BigInt(nvmeFn(gNvme.ptr, gIo.ptr, 2n, 0n));
  assert.equal(rcStale, 1n, 'Stale-phase CQE must return 1 (RC_NO_CQE)');
  assert.equal(Buffer.compare(gNvme.u8, snapNvmeStale), 0, 'Stale-phase poll must NOT mutate %nvme');
  assert.equal(Buffer.compare(gIo.u8, snapIoStale), 0, 'Stale-phase poll must NOT mutate %io');

  // (4) Drain all 16 completions as phase-valid ERROR CQEs (SF = 0x0281 << 1, P = cq_phase):
  //     Every poll MUST return -96 (ERR_NVME_IO_STATUS), advance cq_head, increment completed,
  //     and flip cq_phase from 1 -> 0 on wraparound (15 -> 0)!
  let phaseWraps = 0;
  for (let i = 0; i < 16; i++) {
    const headBefore = Number(readU64LE(gNvme.u8, 16));
    const phaseBefore = Number(readU64LE(gNvme.u8, 24));
    const cmpBefore = readU64LE(gNvme.u8, 48);
    const cqeOff = 1088 + headBefore * 16;
    writeU16LE(gNvme.u8, cqeOff + 12, i);
    writeU16LE(gNvme.u8, cqeOff + 14, ((0x0281 << 1) | phaseBefore) & 0xffff);
    const rcErr = BigInt(nvmeFn(gNvme.ptr, gIo.ptr, 2n, 0n));
    assert.equal(rcErr, -96n, `Error CQE #${i} must return -96 (ERR_NVME_IO_STATUS)`);
    assert.equal(Number(readU64LE(gNvme.u8, 16)), (headBefore + 1) & 15, 'cq_head must advance');
    assert.equal(readU64LE(gNvme.u8, 48), cmpBefore + 1n, 'completed must increment');
    if (readU64LE(gNvme.u8, 16) === 0n) {
      assert.equal(Number(readU64LE(gNvme.u8, 24)), phaseBefore ^ 1, 'cq_phase must flip on wraparound');
      phaseWraps++;
    }
  }
  assert.equal(phaseWraps, 1, 'Expected exactly 1 phase wraparound (15 -> 0, phase 1 -> 0)');
  assert.equal(readU64LE(gNvme.u8, 40), 16n, 'submitted == 16');
  assert.equal(readU64LE(gNvme.u8, 48), 16n, 'completed == 16 (inflight == 0)');

  libc.symbols.munmap(codePage, 4096n);
  libc.symbols.munmap(gNvme.base, 3n * 4096n);
  libc.symbols.munmap(gIo.base, 3n * 4096n);

  console.log(
    `[Stage 4 PASS] 1-bit ELF tamper=${tamperErrorCode} | Live Zen 5 PROT_NONE: 16 fills + 17th=-97 (0 mutation) + stale=1 (0 mutation) + 16 error CQEs=-96 (wrap 15->0 flipped phase 1->0)`,
  );

  return {
    tamper_negative_control_error_code: tamperErrorCode,
    live_zen5_cpu_model: getCpuModel(),
    full_sq_reject_rc: -97,
    full_sq_zero_mutation: true,
    stale_phase_rc: 1,
    stale_phase_zero_mutation: true,
    error_cqe_rc: -96,
    error_cqe_drained_count: 16,
    error_cqe_phase_wraparounds: phaseWraps,
  };
}

// ============================================================================
// Main
// ============================================================================
async function main() {
  const tStart = performance.now();
  const nobleLowerBin = resolveBin('noble-lower');
  const noblePccBin = resolveBin('noble-pcc');
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-p2-nvme-e2e-'));
  const specOleanDir = path.join(tmpDir, 'spec-oleans');
  const swOleanDir = path.join(tmpDir, 'sw-oleans');
  fs.mkdirSync(specOleanDir, { recursive: true });
  fs.mkdirSync(swOleanDir, { recursive: true });

  try {
    const stage1 = runStage1IndependentSpec(specOleanDir);
    const stage2 = runStage2ByteRefinement(nobleLowerBin, noblePccBin, tmpDir, swOleanDir);
    const stage3 = runStage3FinalPvhElfJoin(nobleLowerBin, tmpDir, stage2);
    const stage4 = runStage4NegControlAndLiveZen5(stage3.elfBuf, stage3.extracted, stage2.verifiedCodeBuf);

    assertNoOleansInProofDir();

    const receipt = {
      milestone: 'P2-NVME-E2E-SPEC',
      title: 'Frozen Independent NVMe 1.4 Transition Spec Joined With Final PVH-ELF Loaded os_nvme_queue_exec Byte Refinement',
      status: 'verified',
      dual_kernel_spec_verified: true,
      dual_kernel_byte_refinement_verified: true,
      final_elf_loader_view_joined: true,
      spec_relpath: stage1.spec_relpath,
      spec_sha256: stage1.spec_sha256,
      ssa_relpath: 'kernels/os/os_nvme_queue.nssa',
      canonical_ssa_blake3: stage2.canonical_ssa_blake3,
      certified_code_blake3: stage2.certified_code_blake3,
      certified_code_sha256: stage2.certified_code_sha256,
      final_pvh_elf_size_bytes: stage3.final_pvh_elf_size_bytes,
      final_pvh_elf_sha256: stage3.final_pvh_elf_sha256,
      final_pvh_elf_blake3: stage3.final_pvh_elf_blake3,
      loaded_rx_vaddr: '0x0020d000',
      loaded_rx_len: stage2.linked_text_len,
      loaded_rx_pt_load_index: stage3.extracted.phdr_index,
      loaded_rx_zero_wx_segments: true,
      stage1_independent_spec: stage1,
      stage2_byte_refinement: {
        linked_text_len: stage2.linked_text_len,
        static_stack_bound_bytes: stage2.static_stack_bound_bytes,
        axioms: stage2.axioms,
        lean_ms: stage2.lean_ms,
        nanoda_ms: stage2.nanoda_ms,
        leanchecker_paranoid_ms: stage2.leanchecker_paranoid_ms,
      },
      stage4_neg_control_and_live_zen5: stage4,
      residual_assumptions: [
        'NVMe controller compliance: device only posts phase-matching CQEs for previously submitted commands and does not corrupt host-owned header or SQE memory.',
        'No liveness claim: specification proves safety (no full-queue overwrite, no stranded error CQE, exact phase wraparound, invariant preservation) rather than eventual device completion.',
        'Single-core poll-mode execution (IF=0): os_nvme_queue_exec runs atomically with respect to host callers on %nvme and %io.',
        'Hardware/VMM trust: x86-64 CPU execution semantics, PVH ELF64 loader, and W^X page-table enforcement.',
      ],
      total_wall_ms: Number((performance.now() - tStart).toFixed(3)),
    };

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, `${JSON.stringify(receipt, null, 2)}\n`);
      console.log(`\n[Stage 5 PASS] Receipt written -> verification/gpu-lower/receipts/p2-nvme-e2e-spec-receipt.json`);
    } else {
      console.log('\n[Stage 5 PASS] --no-write-receipt set; skipped writing receipt');
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

await main();
