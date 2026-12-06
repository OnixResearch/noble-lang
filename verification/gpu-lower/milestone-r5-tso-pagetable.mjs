#!/usr/bin/env bun
/**
 * Round 5 Track 6 Verification Harness:
 *   seL4-Grade 4-Level Hardware Page-Table W^X & CR3 Domain Isolation +
 *   Multi-Core x86-TSO / ARMv8 Release-Acquire SPSC Ring-Buffer Soundness
 *   (`verification/gpu-lower/proofs/X86_64PageTableTsoSem.lean`)
 *
 * Stages:
 *   - Stage 1: Compile `X86_64PageTableTsoSem.lean` in Pure Lean 4.35 into
 *              `/tmp/noble-r5-tso-olean` (0 warnings, 0 sorry/admit/axiom).
 *   - Stage 2: Audit `#print axioms` on EVERY exported theorem (18/18),
 *              run `leanexport` -> `nanoda_bin` under strict `ulimit -s 8192`
 *              (8 MiB stack, `unpermitted_axiom_hard_error: true`) AND
 *              `leanchecker-paranoid --fresh`.
 *   - Stage 3: Build a real 0-C11 Pure Noble PVH ELF64 via
 *              `noble-lower build-pure-noble-os` and independently inspect
 *              its ELF64 `PT_LOAD` segment permissions (`0` W+X segments) and
 *              embedded 4-level hardware page tables (`PML4 -> PDPT -> PD -> PT`)
 *              for 100% live binary alignment with `pt_strict_wx` &
 *              `pt_guard_pages_unmapped`.
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/r5-tso-pagetable-receipt.json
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

const PROOF_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const PROOF_PATH = path.join(PROOF_DIR, 'X86_64PageTableTsoSem.lean');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'r5-tso-pagetable-receipt.json',
);

const ALLOWED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

// All 19 exported theorems of X86_64PageTableTsoSem.lean
const EXPORTED_THEOREMS = [
  'X86_64PageTableTsoSem.pt_strict_wx',
  'X86_64PageTableTsoSem.pt_guard_pages_unmapped',
  'X86_64PageTableTsoSem.validWxLeafPte_mkRxPte',
  'X86_64PageTableTsoSem.validWxLeafPte_mkRwNxPte',
  'X86_64PageTableTsoSem.validWxLeafPte_mkHuge2mRwNxPte',
  'X86_64PageTableTsoSem.validWxLeafPte_mkGuardPte',
  'X86_64PageTableTsoSem.nobleOs_stack_guard_faults',
  'X86_64PageTableTsoSem.nobleOsPageTable_valid',
  'X86_64PageTableTsoSem.pt_cr3_domain_isolation',
  'X86_64PageTableTsoSem.pt_lendMut_preserves_isolation',
  'X86_64PageTableTsoSem.neg_mixed_4k_inside_2m_alias_detected',
  'X86_64PageTableTsoSem.neg_wx_pte_rejected',
  'X86_64PageTableTsoSem.neg_mapped_guard_page_rejected',
  'X86_64PageTableTsoSem.spscTsoInv_init',
  'X86_64PageTableTsoSem.spscTsoInv_step',
  'X86_64PageTableTsoSem.spscTsoInv_steps',
  'X86_64PageTableTsoSem.tso_fifo_preserves_payload_before_tail',
  'X86_64PageTableTsoSem.tso_ring_fifo_exact_delivery',
  'X86_64PageTableTsoSem.tso_ring_bounded_no_overflow',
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

  // Guard against sorry/admit/axiom outside comments
  const stripped = leanSrc.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
  const forbidden = stripped.match(/\b(sorry|admit|axiom)\b/g) || [];
  assert.equal(forbidden.length, 0, `Forbidden tokens in ${PROOF_PATH}: ${forbidden.join(', ')}`);

  const oleanPath = path.join(oleanDir, 'X86_64PageTableTsoSem.olean');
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
    `X86_64PageTableTsoSem.lean compile failed:\n${compileRes.stderr}\n${compileRes.stdout}`,
  );
  const compileOut = `${compileRes.stdout}\n${compileRes.stderr}`;
  const warningCount = (compileOut.match(/\bwarning:/g) || []).length;
  assert.equal(warningCount, 0, `Expected 0 Lean warnings, found ${warningCount}:\n${compileOut}`);

  // Axiom audit on EVERY exported theorem
  const auditLeanPath = path.join(oleanDir, 'AuditPageTableTsoAxioms.lean');
  fs.writeFileSync(
    auditLeanPath,
    ['import X86_64PageTableTsoSem', ...EXPORTED_THEOREMS.map((t) => `#print axioms ${t}`), ''].join('\n'),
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
  const exportPath = path.join(oleanDir, 'X86_64PageTableTsoSem.export');
  const expRes = runCmd(LEANEXPORT_BIN, ['X86_64PageTableTsoSem', '--', ...EXPORTED_THEOREMS], {
    env: leanEnv,
  });
  assert.equal(expRes.status, 0, `leanexport failed:\n${expRes.stderr}\n${expRes.stdout}`);
  fs.writeFileSync(exportPath, expRes.stdout);
  const exportBytes = Buffer.byteLength(expRes.stdout, 'utf8');
  const exportLines = expRes.stdout.split('\n').filter(Boolean).length;

  const nanodaCfgPath = path.join(oleanDir, 'pagetable-tso-nanoda.json');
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

  const paranoidRes = runCmd(LEANCHECKER_BIN, ['--fresh', 'X86_64PageTableTsoSem'], { env: leanEnv });
  assert.equal(
    paranoidRes.status,
    0,
    `leanchecker-paranoid --fresh FAILED:\n${paranoidRes.stderr}\n${paranoidRes.stdout}`,
  );

  assertNoOleansInProofDir();

  return {
    verified: true,
    proof_relpath: 'verification/gpu-lower/proofs/X86_64PageTableTsoSem.lean',
    proof_sha256: proofSha256,
    line_count: leanLines,
    exported_theorem_count: EXPORTED_THEOREMS.length,
    exported_theorems: EXPORTED_THEOREMS,
    sorry_count: 0,
    lean_warnings: warningCount,
    axioms: observedAxioms,
    lean_compile_ms: compileRes.wall_ms,
    axiom_audit_ms: auditRes.wall_ms,
    leanexport_ms: expRes.wall_ms,
    export_lines: exportLines,
    export_bytes: exportBytes,
    nanoda_passed: true,
    nanoda_ms: nanodaRes.wall_ms,
    nanoda_declarations_checked: nanodaDecls,
    nanoda_stack_size_bytes: 8388608,
    leanchecker_paranoid_passed: true,
    leanchecker_paranoid_ms: paranoidRes.wall_ms,
    wall_ms: Number((performance.now() - t0).toFixed(3)),
  };
}

// ---------------------------------------------------------------------------
// Stage 3: Live 0-C11 Pure Noble PVH ELF64 Segment & 4-Level Page-Table Audit
// ---------------------------------------------------------------------------
function auditPureNobleOsElf(elfPath) {
  const buf = fs.readFileSync(elfPath);
  const view = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);

  // ELF64 header checks
  assert.equal(buf[0], 0x7f);
  assert.equal(buf[1], 0x45); // 'E'
  assert.equal(buf[2], 0x4c); // 'L'
  assert.equal(buf[3], 0x46); // 'F'
  assert.equal(buf[4], 2, 'Must be ELFCLASS64');

  const e_phoff = Number(view.getBigUint64(32, true));
  const e_phentsize = view.getUint16(54, true);
  const e_phnum = view.getUint16(56, true);
  assert.equal(e_phentsize, 56, 'ELF64 program header size must be 56');

  const PT_LOAD = 1;
  const PF_X = 1;
  const PF_W = 2;
  const PF_R = 4;

  const PTE_PRESENT = 0x1n;
  const PTE_WRITABLE = 0x2n;
  const PTE_PS_2M = 0x80n;
  const PTE_NX = 0x8000000000000000n;
  const PTE_ADDR_MASK = 0x000ffffffffff000n;

  const ptLoads = [];
  let wxLoadSegments = 0;
  let rwPtSegment = null;

  for (let i = 0; i < e_phnum; i++) {
    const off = e_phoff + i * e_phentsize;
    const p_type = view.getUint32(off, true);
    const p_flags = view.getUint32(off + 4, true);
    const p_offset = Number(view.getBigUint64(off + 8, true));
    const p_vaddr = view.getBigUint64(off + 16, true);
    const p_filesz = Number(view.getBigUint64(off + 32, true));
    const p_memsz = Number(view.getBigUint64(off + 40, true));

    if (p_type === PT_LOAD) {
      const isW = (p_flags & PF_W) !== 0;
      const isX = (p_flags & PF_X) !== 0;
      const isR = (p_flags & PF_R) !== 0;
      if (isW && isX) wxLoadSegments++;
      const seg = {
        index: ptLoads.length,
        vaddr_hex: `0x${p_vaddr.toString(16)}`,
        filesz: p_filesz,
        memsz: p_memsz,
        perms: `${isR ? 'R' : '-'}${isW ? 'W' : '-'}${isX ? 'X' : '-'}`,
      };
      ptLoads.push(seg);
      if (isW && !isX && p_vaddr === 0x0020c000n) {
        rwPtSegment = { p_offset, p_vaddr, p_filesz };
      }
    }
  }

  assert.equal(wxLoadSegments, 0, `ELF has ${wxLoadSegments} W+X PT_LOAD segments`);
  assert.ok(ptLoads.length >= 2, `Expected >= 2 PT_LOAD segments, got ${ptLoads.length}`);
  assert.ok(rwPtSegment !== null, 'Could not locate RW page-table PT_LOAD segment at 0x0020c000');

  // Walk embedded 4-level page tables at 0x0020_C000 (PML4, PDPT, PD, PT)
  const PAGE_SIZE = 4096;
  const pml4Off = rwPtSegment.p_offset;
  const pdptOff = pml4Off + PAGE_SIZE;
  const pdOff = pml4Off + 2 * PAGE_SIZE;
  const ptOff = pml4Off + 3 * PAGE_SIZE;

  const pml4_0 = view.getBigUint64(pml4Off, true);
  assert.equal(pml4_0 & PTE_ADDR_MASK, 0x0020d000n, 'PML4[0] must point to PDPT 0x0020d000');
  assert.notEqual(pml4_0 & PTE_PRESENT, 0n, 'PML4[0] must be present');

  const pdpt_0 = view.getBigUint64(pdptOff, true);
  assert.equal(pdpt_0 & PTE_ADDR_MASK, 0x0020e000n, 'PDPT[0] must point to PD 0x0020e000');
  assert.notEqual(pdpt_0 & PTE_PRESENT, 0n, 'PDPT[0] must be present');

  const pd_0 = view.getBigUint64(pdOff, true);
  assert.notEqual(pd_0 & PTE_PRESENT, 0n, 'PD[0] must be present');
  assert.notEqual(pd_0 & PTE_PS_2M, 0n, 'PD[0] must be 2 MiB huge page');
  assert.notEqual(pd_0 & PTE_NX, 0n, 'PD[0] 2 MiB RW page must have NX=1');

  const pd_1 = view.getBigUint64(pdOff + 8, true);
  assert.equal(pd_1 & PTE_ADDR_MASK, 0x0020f000n, 'PD[1] must point to PT 0x0020f000');
  assert.notEqual(pd_1 & PTE_PRESENT, 0n, 'PD[1] must be present');
  assert.equal(pd_1 & PTE_PS_2M, 0n, 'PD[1] must point to 4 KiB PT (PS=0)');

  let rxLeafPages = 0;
  let rwNxLeafPages = 0;
  let unmappedLeafPages = 0;
  let wxViolations = 0;

  for (let i = 0; i < 512; i++) {
    const pte = view.getBigUint64(ptOff + i * 8, true);
    const present = (pte & PTE_PRESENT) !== 0n;
    const writable = (pte & PTE_WRITABLE) !== 0n;
    const nx = (pte & PTE_NX) !== 0n;

    if (!present) {
      unmappedLeafPages++;
    } else if (writable && !nx) {
      wxViolations++;
    } else if (!writable && !nx) {
      rxLeafPages++;
    } else if (writable && nx) {
      rwNxLeafPages++;
    }
  }

  const stackGuardPte = view.getBigUint64(ptOff + 27 * 8, true);
  assert.equal(wxViolations, 0, `Found ${wxViolations} W+X leaf PTEs in embedded PT`);
  assert.equal(stackGuardPte, 0n, `Stack guard PT[27] (0x0021b000) must be 0 (P=0), got 0x${stackGuardPte.toString(16)}`);
  assert.equal(rxLeafPages, 12, `Expected 12 RX kernel pages (PT[0..11]), got ${rxLeafPages}`);
  assert.equal(rwNxLeafPages, 19, `Expected 19 RW+NX data/stack pages (PT[12..26, 28..31]), got ${rwNxLeafPages}`);

  return {
    elf_size_bytes: buf.length,
    pt_load_segments: ptLoads,
    wx_pt_load_segments: wxLoadSegments,
    pml4_vaddr_hex: '0x20c000',
    pdpt_vaddr_hex: '0x20d000',
    pd_vaddr_hex: '0x20e000',
    pt_vaddr_hex: '0x20f000',
    pd0_2m_huge_rw_nx: true,
    pt_rx_leaf_pages: rxLeafPages,
    pt_rw_nx_leaf_pages: rwNxLeafPages,
    pt_unmapped_leaf_pages: unmappedLeafPages,
    pt_wx_leaf_violations: wxViolations,
    stack_guard_vaddr_hex: '0x21b000',
    stack_guard_pt_index: 27,
    stack_guard_unmapped: stackGuardPte === 0n,
  };
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------
function main() {
  const tStart = performance.now();
  const oleanDir = '/tmp/noble-r5-tso-olean';
  const elfPath = '/tmp/noble-r5-pure-os.elf';

  fs.rmSync(oleanDir, { recursive: true, force: true });
  fs.mkdirSync(oleanDir, { recursive: true });

  try {
    console.log('=== [Stage 1 & 2] Pure Lean 4.35 + nanoda_bin (8 MiB) + leanchecker-paranoid ===');
    const leanReport = verifyLeanModule(oleanDir);
    console.log(
      `[PASS] X86_64PageTableTsoSem.lean (${leanReport.line_count} lines, ${leanReport.exported_theorem_count} theorems) | axioms=[${leanReport.axioms.join(', ')}] | nanoda=${leanReport.nanoda_declarations_checked} decls (${leanReport.nanoda_ms} ms) | paranoid=${leanReport.leanchecker_paranoid_ms} ms`,
    );

    console.log('\n=== [Stage 3] Live 0-C11 Pure Noble PVH ELF64 & Embedded Page-Table Alignment ===');
    assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `noble-lower binary not found at ${NOBLE_LOWER_BIN}`);
    const buildRes = runCmd(NOBLE_LOWER_BIN, ['build-pure-noble-os', '--out', elfPath]);
    assert.equal(
      buildRes.status,
      0,
      `noble-lower build-pure-noble-os failed (rc=${buildRes.status}):\n${buildRes.stdout}\n${buildRes.stderr}`,
    );
    const buildJson = JSON.parse(buildRes.stdout);
    assert.equal(buildJson.status, 'ok');
    assert.equal(buildJson.built, true);
    assert.equal(buildJson.c_lines, 0);
    assert.equal(buildJson.wx_enforced, true);
    assert.equal(buildJson.zero_wx_segments, true);
    assert.equal(buildJson.stack_guard_unmapped, true);

    const elfAudit = auditPureNobleOsElf(elfPath);
    console.log(
      `[PASS] Pure Noble PVH ELF64 (${elfAudit.elf_size_bytes} B, c_lines=0) | W+X segments=${elfAudit.wx_pt_load_segments} | PT RX=${elfAudit.pt_rx_leaf_pages} RW+NX=${elfAudit.pt_rw_nx_leaf_pages} W+X_leaf=${elfAudit.pt_wx_leaf_violations} | guard PT[27]=0 (P=0)`,
    );

    const receipt = {
      schema: 'noble-r5-tso-pagetable-receipt/v1',
      milestone: 'R5-Track-6',
      status: 'passed',
      wall_ms: Number((performance.now() - tStart).toFixed(3)),
      lean_verification: leanReport,
      live_pvh_elf_alignment: {
        c_lines: buildJson.c_lines,
        clang_invocations: buildJson.clang_invocations,
        lld_invocations: buildJson.lld_invocations,
        verified_noble_os_bytes: buildJson.verified_noble_os_bytes,
        elf_blake3: buildJson.elf_blake3,
        wx_enforced: buildJson.wx_enforced,
        zero_wx_segments: buildJson.zero_wx_segments,
        stack_guard_unmapped: buildJson.stack_guard_unmapped,
        independent_binary_audit: elfAudit,
      },
    };

    const receiptJson = `${JSON.stringify(receipt, null, 2)}\n`;
    assert.ok(
      !receiptJson.includes('/home/') &&
        !receiptJson.includes('/Users/') &&
        !receiptJson.includes('/tmp/'),
      'Receipt MUST NOT contain any host-local paths (/home/, /Users/, /tmp/)!',
    );

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, receiptJson);
    console.log(`\n[ALL PASS] Receipt written to ${path.relative(REPO_ROOT, RECEIPT_PATH)}`);
  } finally {
    fs.rmSync(oleanDir, { recursive: true, force: true });
    fs.rmSync(elfPath, { force: true });
    assertNoOleansInProofDir();
  }
}

main();
