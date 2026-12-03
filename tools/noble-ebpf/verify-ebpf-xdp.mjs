#!/usr/bin/env bun
/**
 * tools/noble-ebpf/verify-ebpf-xdp.mjs — End-to-End Verification Harness for
 * `NSSA-EBPF-1`: Verified `T2_PORTABLE_BYTECODE` Linux XDP eBPF Target
 *
 * Pipeline:
 *   1. Compiles both canonical `.nssa` XDP kernels to real `EM_BPF` ELF64 `.o` objects.
 *   2. Independently validates both `.o` files with LLVM 21.1.8 `llvm-readelf -h -S`
 *      and `llvm-objdump --triple=bpfel -d` (0 `<unknown>`, exact instruction count).
 *   3. Compiles `verification/gpu-lower/proofs/EbpfXdpSem.lean` into a private `/tmp/` dir
 *      (0 `.olean`s in `proofs/`), audits `#print axioms`, exports via `leanexport`, and
 *      checks under `nanoda_bin` (strict `ulimit -s 8192`, 8 MiB stack) +
 *      `leanchecker-paranoid --fresh`.
 *   4. Extracts exact Lean-proved bytecode from the compiled `EbpfXdpSem` module and asserts
 *      byte-for-byte equality against the bytes extracted from each `.o` ELF64 `xdp` section.
 *   5. Runs 12,000 live differential packet fuzz cases (6,000 per kernel) executing the exact
 *      extracted ELF64 `xdp` bytecode against the reference Noble spec (0 mismatches, 0 OOB).
 *   6. Runs 4 fail-closed negative controls (tampered ELF opcode, missing bounds guard,
 *      oversized >512 B stack access, and missing T2 residual assumptions).
 *   7. Writes `verification/gpu-lower/receipts/ebpf-xdp-t2-receipt.json`.
 */

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { blake3Hex, buildImplCert } from '../noble-spec-dossier/dossier.mjs';
import {
  XDP_VERDICTS,
  VERDICT_NAMES,
  compileNssaXdpSource,
  extractElf64Section,
  evalXdpProg,
  execEbpfBytes,
  validateEbpfXdp,
  wfXdpProg,
  checkStackBound512,
  compileXdpProgToEbpf,
  encodeEbpfProgram,
  buildEbpfElf64,
} from './ebpf-lower.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '../..');

const PINNED_LEAN_BIN = '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const PINNED_LLVM_BIN = '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const PROOFS_DIR = path.join(REPO_ROOT, 'verification/gpu-lower/proofs');
const LEAN_PROOF_PATH = path.join(PROOFS_DIR, 'EbpfXdpSem.lean');
const RECEIPT_PATH = path.join(REPO_ROOT, 'verification/gpu-lower/receipts/ebpf-xdp-t2-receipt.json');

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

function runCmd(cmd, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(cmd, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  const elapsed_ms = Math.round((performance.now() - t0) * 100) / 100;
  return {
    status: res.status,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    error: res.error || null,
    elapsed_ms,
  };
}

function bytesToHex(bytes) {
  return Array.from(bytes, (b) => b.toString(16).padStart(2, '0')).join('');
}

function makeRng(seedBigInt) {
  let state = seedBigInt & ((1n << 64n) - 1n);
  if (state === 0n) state = 0x9e3779b97f4a7c15n;
  return {
    nextU64() {
      state ^= (state << 13n) & ((1n << 64n) - 1n);
      state ^= state >> 7n;
      state ^= (state << 17n) & ((1n << 64n) - 1n);
      return state;
    },
    nextInt(maxExclusive) {
      return Number(this.nextU64() % BigInt(maxExclusive));
    },
  };
}

/* =========================================================================
 * Packet Generators for Rich Differential Fuzzing
 * ========================================================================= */

function buildEthernetIpv4UdpPacket({
  len = 64,
  etherType = 0x0800,
  version = 4,
  ihl = 5,
  proto = 17,
  dstPort = 6379,
  rng = null,
} = {}) {
  const pkt = new Uint8Array(len);
  if (rng) {
    for (let i = 0; i < len; i++) pkt[i] = rng.nextInt(256);
  }
  if (len >= 14) {
    pkt[12] = (etherType >> 8) & 0xff;
    pkt[13] = etherType & 0xff;
  }
  if (len >= 15) {
    pkt[14] = ((version & 0x0f) << 4) | (ihl & 0x0f);
  }
  if (len >= 24) {
    pkt[23] = proto & 0xff;
  }
  if (len >= 38) {
    pkt[36] = (dstPort >> 8) & 0xff;
    pkt[37] = dstPort & 0xff;
  }
  return pkt;
}

function buildEthernetIpv4TcpPacket({
  len = 64,
  etherType = 0x0800,
  version = 4,
  ihl = 5,
  proto = 6,
  dstPort = 6379,
  tcpFlags = 0x02,
  rng = null,
} = {}) {
  const pkt = buildEthernetIpv4UdpPacket({ len, etherType, version, ihl, proto, dstPort, rng });
  if (len >= 48) {
    pkt[47] = tcpFlags & 0xff;
  }
  return pkt;
}

function generateFuzzSuite(kind, totalCases, seed) {
  const rng = makeRng(seed);
  const packets = [];

  // 1. Exhaustive truncated lengths 0..64 B with valid matching headers up to truncation point
  for (let len = 0; len <= 64; len++) {
    if (kind === 'udp') {
      packets.push(buildEthernetIpv4UdpPacket({ len, dstPort: 6379, rng }));
      packets.push(buildEthernetIpv4UdpPacket({ len, dstPort: 53, rng }));
    } else {
      packets.push(buildEthernetIpv4TcpPacket({ len, dstPort: 6379, tcpFlags: 0x02, rng }));
      packets.push(buildEthernetIpv4TcpPacket({ len, dstPort: 6379, tcpFlags: 0x10, rng }));
    }
  }

  // 2. Exhaustive TCP flags 0..255 on RESP port 6379 (for syn guard) or port sweep (for udp)
  if (kind === 'syn') {
    for (let flags = 0; flags < 256; flags++) {
      packets.push(buildEthernetIpv4TcpPacket({ len: 54 + (flags % 32), dstPort: 6379, tcpFlags: flags, rng }));
      packets.push(buildEthernetIpv4TcpPacket({ len: 60, dstPort: 443, tcpFlags: flags, rng }));
    }
  } else {
    const ports = [0, 1, 53, 80, 443, 6378, 6379, 6380, 8080, 65535];
    for (const p of ports) {
      for (const proto of [1, 6, 17, 47, 255]) {
        packets.push(buildEthernetIpv4UdpPacket({ len: 42 + (p % 32), proto, dstPort: p, rng }));
      }
    }
  }

  // 3. Stratified structured + adversarial bit-flip + pure random frames up to totalCases
  const etherTypes = [0x0800, 0x0800, 0x0800, 0x0806, 0x86dd, 0x8100, 0x0000, 0xffff];
  const protos = kind === 'udp' ? [17, 17, 17, 6, 1, 0, 255] : [6, 6, 6, 17, 1, 0, 255];
  const ports = [6379, 6379, 6378, 6380, 80, 443, 53, 0, 65535];
  const tcpFlagsPool = [0x00, 0x02, 0x03, 0x06, 0x07, 0x10, 0x12, 0x18, 0x11, 0x04, 0x2b, 0xff];

  while (packets.length < totalCases) {
    const mode = rng.nextInt(10);
    if (mode < 5) {
      // Structured packet with varied headers and lengths 0..128
      const len = rng.nextInt(129);
      const etherType = etherTypes[rng.nextInt(etherTypes.length)];
      const version = rng.nextInt(4) < 3 ? 4 : rng.nextInt(16);
      const ihl = rng.nextInt(4) < 3 ? 5 : rng.nextInt(16);
      const proto = protos[rng.nextInt(protos.length)];
      const dstPort = rng.nextInt(3) < 2 ? ports[rng.nextInt(ports.length)] : rng.nextInt(65536);
      if (kind === 'udp') {
        packets.push(buildEthernetIpv4UdpPacket({ len, etherType, version, ihl, proto, dstPort, rng }));
      } else {
        const tcpFlags = rng.nextInt(3) < 2 ? tcpFlagsPool[rng.nextInt(tcpFlagsPool.length)] : rng.nextInt(256);
        packets.push(buildEthernetIpv4TcpPacket({ len, etherType, version, ihl, proto, dstPort, tcpFlags, rng }));
      }
    } else if (mode < 8) {
      // Adversarial single/double bit-flip on a valid matching frame
      const len = 54 + rng.nextInt(96);
      const base =
        kind === 'udp'
          ? buildEthernetIpv4UdpPacket({ len, dstPort: 6379, rng })
          : buildEthernetIpv4TcpPacket({ len, dstPort: 6379, tcpFlags: 0x02, rng });
      const flips = 1 + rng.nextInt(3);
      for (let f = 0; f < flips; f++) {
        const idx = rng.nextInt(base.length);
        base[idx] ^= 1 << rng.nextInt(8);
      }
      packets.push(base);
    } else {
      // Pure uniform random bytes (length 0..1500)
      const len = rng.nextInt(1501);
      const pkt = new Uint8Array(len);
      for (let i = 0; i < len; i++) pkt[i] = rng.nextInt(256);
      packets.push(pkt);
    }
  }
  return packets;
}

/* =========================================================================
 * Main Verification Pipeline
 * ========================================================================= */

function main() {
  const gitCommitRes = runCmd('git', ['rev-parse', 'HEAD'], { cwd: REPO_ROOT });
  const gitStatusRes = runCmd('git', ['status', '--porcelain'], { cwd: REPO_ROOT });
  const gitCommit = gitCommitRes.stdout.trim();
  const gitDirty = gitStatusRes.stdout.trim().length > 0;

  const tmpDir = `/tmp/noble-ebpf-verify-${process.pid}`;
  fs.rmSync(tmpDir, { recursive: true, force: true });
  fs.mkdirSync(tmpDir, { recursive: true });

  try {
    /* ---------------------------------------------------------------------
     * 1. Compile both `.nssa` XDP kernels to real `EM_BPF` ELF64 `.o` files
     * --------------------------------------------------------------------- */
    const kernelSpecs = [
      {
        key: 'xdp_ipv4_udp_port_filter',
        kind: 'udp',
        nssaRelPath: 'tools/noble-ebpf/kernels/xdp_ipv4_udp_filter.nssa',
        leanConstName: 'EbpfXdpSem.xdpIpv4UdpFilterBytes',
        leanTheoremName: 'EbpfXdpSem.xdp_ipv4_udp_port_filter_verified',
        fuzzCases: 6000,
        fuzzSeed: 0x2026120300000001n,
      },
      {
        key: 'xdp_resp_syn_guard',
        kind: 'syn',
        nssaRelPath: 'tools/noble-ebpf/kernels/xdp_resp_syn_guard.nssa',
        leanConstName: 'EbpfXdpSem.xdpRespSynGuardBytes',
        leanTheoremName: 'EbpfXdpSem.xdp_resp_syn_guard_verified',
        fuzzCases: 6000,
        fuzzSeed: 0x2026120300000002n,
      },
    ];

    const compiledKernels = {};

    for (const ks of kernelSpecs) {
      const nssaAbs = path.join(REPO_ROOT, ks.nssaRelPath);
      const nssaSource = fs.readFileSync(nssaAbs, 'utf8');
      const elfOutPath = path.join(tmpDir, `${ks.key}.o`);
      const compiled = compileNssaXdpSource(nssaSource, { outElfPath: elfOutPath });
      assert(compiled.funcName === ks.key, `Expected funcName ${ks.key}, got ${compiled.funcName}`);

      // Independent ELF64 section extraction
      const elfOnDisk = fs.readFileSync(elfOutPath);
      const xdpSection = extractElf64Section(elfOnDisk, 'xdp');
      const licenseSection = extractElf64Section(elfOnDisk, 'license');
      const licenseStr = new TextDecoder().decode(licenseSection.bytes);
      assert(licenseStr === 'GPL\0', `Expected license "GPL\\0", got ${JSON.stringify(licenseStr)}`);
      assert(
        bytesToHex(xdpSection.bytes) === bytesToHex(compiled.bytecode),
        `Extracted ELF xdp section mismatch for ${ks.key}`
      );

      /* -------------------------------------------------------------------
       * 2. Independent LLVM 21.1.8 `llvm-readelf -h -S` & `llvm-objdump`
       * ------------------------------------------------------------------- */
      const readelfRes = runCmd(path.join(PINNED_LLVM_BIN, 'llvm-readelf'), ['-h', '-S', elfOutPath]);
      assert(readelfRes.status === 0, `llvm-readelf failed for ${ks.key}:\n${readelfRes.stderr}`);
      assert(/Machine:\s+EM_BPF/.test(readelfRes.stdout), `llvm-readelf missing EM_BPF for ${ks.key}`);
      assert(/Type:\s+REL/.test(readelfRes.stdout), `llvm-readelf missing ET_REL for ${ks.key}`);
      assert(/\bxdp\s+PROGBITS\b.*\bAX\b/.test(readelfRes.stdout), `llvm-readelf missing AX xdp section for ${ks.key}`);
      assert(/\blicense\s+PROGBITS\b.*\bA\b/.test(readelfRes.stdout), `llvm-readelf missing A license section for ${ks.key}`);

      const objdumpRes = runCmd(path.join(PINNED_LLVM_BIN, 'llvm-objdump'), ['--triple=bpfel', '-d', elfOutPath]);
      assert(objdumpRes.status === 0, `llvm-objdump failed for ${ks.key}:\n${objdumpRes.stderr}`);
      assert(!objdumpRes.stdout.includes('<unknown>'), `llvm-objdump emitted <unknown> for ${ks.key}:\n${objdumpRes.stdout}`);
      assert(
        objdumpRes.stdout.includes(`<${ks.key}>:`),
        `llvm-objdump missing symbol <${ks.key}>`
      );

      // Count disassembled instructions (lines starting with whitespace + index + colon + 8 hex bytes)
      const disasmLines = objdumpRes.stdout
        .split(/\r?\n/)
        .filter((l) => /^\s+\d+:\s+(?:[0-9a-f]{2}\s+){8}/.test(l));
      assert(
        disasmLines.length === compiled.instrCount,
        `llvm-objdump instruction count mismatch for ${ks.key}: got ${disasmLines.length}, expected ${compiled.instrCount}`
      );

      compiledKernels[ks.key] = {
        ...ks,
        nssaSource,
        nssaBlake3: blake3Hex(nssaSource),
        elfOutPath,
        compiled,
        extractedXdpBytes: xdpSection.bytes,
        readelf_ms: readelfRes.elapsed_ms,
        objdump_ms: objdumpRes.elapsed_ms,
        objdump_instr_count: disasmLines.length,
        objdump_unknown_count: 0,
      };
      console.log(
        `[PASS] LLVM 21.1.8 EM_BPF ELF64 + bpfel disassembly (${ks.key}): ` +
          `${disasmLines.length} insns (${xdpSection.bytes.length} B), 0 <unknown>, license="GPL"`
      );
    }

    /* ---------------------------------------------------------------------
     * 3. Pure Lean 4.35 + `#print axioms` + `leanexport` + `nanoda_bin` 8 MiB
     *    + `leanchecker-paranoid --fresh` + Exact Lean↔ELF Byte Equality
     * --------------------------------------------------------------------- */
    const leanSource = fs.readFileSync(LEAN_PROOF_PATH, 'utf8');
    const oleanDir = path.join(tmpDir, 'oleans');
    fs.mkdirSync(oleanDir, { recursive: true });
    const leanEnv = {
      ...process.env,
      PATH: `${PINNED_LEAN_BIN}:${process.env.PATH || ''}`,
      LEAN_PATH: oleanDir,
    };

    const oleanPath = path.join(oleanDir, 'EbpfXdpSem.olean');
    const compileRes = runCmd(path.join(PINNED_LEAN_BIN, 'lean'), ['-o', oleanPath, LEAN_PROOF_PATH], {
      env: leanEnv,
    });
    assert(compileRes.status === 0, `Lean compile failed:\n${compileRes.stdout}\n${compileRes.stderr}`);

    // Extract exact proved bytecode directly from Lean 4.35 and audit `#print axioms`
    const auditedTheorems = [
      'EbpfXdpSem.decodeEbpfProgram_encodeEbpfProgram',
      'EbpfXdpSem.loadBePkt_eq_swap_loadLePkt_u16',
      'EbpfXdpSem.loadBePkt_eq_swap_loadLePkt_u32',
      'EbpfXdpSem.loadBePkt_eq_swap_loadLePkt_u64',
      'EbpfXdpSem.validateEbpfXdp_sound',
      'EbpfXdpSem.validateEbpfXdp_no_faults',
      'EbpfXdpSem.validateEbpfXdp_stack_bound_512',
      'EbpfXdpSem.xdp_ipv4_udp_port_filter_verified',
      'EbpfXdpSem.xdp_resp_syn_guard_verified',
      'EbpfXdpSem.neg_tampered_opcode_rejected',
      'EbpfXdpSem.neg_missing_pkt_bounds_guard_rejected',
      'EbpfXdpSem.neg_stack_exceeds_512_rejected',
      'EbpfXdpSem.ebpf_xdp_t2_master_certificate',
    ];

    const inspectLeanFile = path.join(tmpDir, 'inspect_ebpf.lean');
    fs.writeFileSync(
      inspectLeanFile,
      [
        'import EbpfXdpSem',
        ...auditedTheorems.map((t) => `#print axioms ${t}`),
        'private def hexDigit (n : Nat) : Char :=',
        '  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)',
        'private def bytesToHexStr (bs : List UInt8) : String :=',
        '  String.ofList (bs.foldr (fun b acc => hexDigit (b.toNat / 16) :: hexDigit (b.toNat % 16) :: acc) [])',
        '#eval IO.println s!"LEAN_BYTES xdp_ipv4_udp_port_filter {bytesToHexStr EbpfXdpSem.xdpIpv4UdpFilterBytes}"',
        '#eval IO.println s!"LEAN_BYTES xdp_resp_syn_guard {bytesToHexStr EbpfXdpSem.xdpRespSynGuardBytes}"',
      ].join('\n') + '\n'
    );
    const inspectRes = runCmd(path.join(PINNED_LEAN_BIN, 'lean'), [inspectLeanFile], { env: leanEnv });
    assert(inspectRes.status === 0, `Lean axiom/byte inspection failed:\n${inspectRes.stdout}\n${inspectRes.stderr}`);

    // Parse axioms
    const normalizedOut = inspectRes.stdout.replace(/\r?\n\s+/g, ' ');
    const axiomsByTheorem = {};
    for (const line of normalizedOut.split(/\r?\n/)) {
      const m = line.match(/^'([^']+)' depends on axioms: \[([^\]]*)\]/);
      if (m) {
        const axList = m[2].trim() ? m[2].split(',').map((s) => s.trim()) : [];
        for (const ax of axList) {
          assert(PERMITTED_AXIOMS.has(ax), `Forbidden axiom '${ax}' in ${m[1]}!`);
        }
        axiomsByTheorem[m[1]] = axList;
      }
    }
    assert(
      Object.keys(axiomsByTheorem).length === auditedTheorems.length,
      `Expected ${auditedTheorems.length} audited theorems, parsed ${Object.keys(axiomsByTheorem).length}`
    );

    // Assert exact byte-for-byte equality between Lean-proved bytecode and extracted ELF `xdp` section
    const leanHexByKernel = {};
    for (const line of inspectRes.stdout.split(/\r?\n/)) {
      const m = line.match(/^LEAN_BYTES\s+(\S+)\s+([0-9a-f]+)$/);
      if (m) leanHexByKernel[m[1]] = m[2];
    }
    for (const ks of kernelSpecs) {
      const leanHex = leanHexByKernel[ks.key];
      assert(leanHex && leanHex.length > 0, `Missing Lean-evaluated bytecode for ${ks.key}`);
      const elfHex = bytesToHex(compiledKernels[ks.key].extractedXdpBytes);
      assert(
        leanHex === elfHex,
        `Byte-for-byte ELF<->Lean mismatch for ${ks.key}!\n  Lean: ${leanHex}\n  ELF:  ${elfHex}`
      );
      compiledKernels[ks.key].lean_elf_byte_for_byte_equal = true;
      compiledKernels[ks.key].bytecode_hex = elfHex;
      console.log(
        `[PASS] Exact byte-for-byte ELF xdp section == Lean-proved bytecode (${ks.key}): ${elfHex.length / 2} B`
      );
    }

    // leanexport
    const exportPath = path.join(tmpDir, 'EbpfXdpSem.export.ndjson');
    const exportRes = runCmd(
      path.join(PINNED_LEAN_BIN, 'leanexport'),
      ['EbpfXdpSem', '--', 'EbpfXdpSem.ebpf_xdp_t2_master_certificate'],
      { env: leanEnv }
    );
    assert(exportRes.status === 0, `leanexport failed:\n${exportRes.stderr}`);
    fs.writeFileSync(exportPath, exportRes.stdout);
    const exportBytes = Buffer.byteLength(exportRes.stdout, 'utf8');
    const exportBlake3 = blake3Hex(exportRes.stdout);

    // nanoda_bin under strict 8 MiB stack (`ulimit -s 8192`)
    const nanodaCfgPath = path.join(tmpDir, 'nanoda_8mb.json');
    fs.writeFileSync(
      nanodaCfgPath,
      JSON.stringify(
        {
          export_file_path: exportPath,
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
        2
      )
    );
    const nanodaRes = runCmd(
      'bash',
      ['-c', `ulimit -s 8192 && "${path.join(PINNED_LEAN_BIN, 'nanoda_bin')}" "${nanodaCfgPath}"`],
      { env: leanEnv }
    );
    assert(nanodaRes.status === 0, `nanoda_bin (8 MiB) failed:\n${nanodaRes.stdout}\n${nanodaRes.stderr}`);
    const declMatch = nanodaRes.stdout.match(/Checked\s+(\d+)\s+declarations\s+with\s+no\s+errors/);
    assert(declMatch, `nanoda_bin missing checked sentinel:\n${nanodaRes.stdout}`);
    const nanodaDeclarations = Number.parseInt(declMatch[1], 10);

    // leanchecker-paranoid --fresh
    const paranoidRes = runCmd(
      path.join(PINNED_LEAN_BIN, 'leanchecker-paranoid'),
      ['--fresh', 'EbpfXdpSem'],
      { env: leanEnv }
    );
    assert(
      paranoidRes.status === 0,
      `leanchecker-paranoid --fresh failed:\n${paranoidRes.stdout}\n${paranoidRes.stderr}`
    );

    // Confirm 0 .olean files in verification/gpu-lower/proofs/
    const proofOleands = fs.readdirSync(PROOFS_DIR).filter((f) => f.endsWith('.olean'));
    assert(proofOleands.length === 0, `Found stray .olean files in proofs/: ${proofOleands.join(', ')}`);

    console.log(
      `[PASS] Pure Lean 4.35 (${compileRes.elapsed_ms} ms) + nanoda_bin 8 MiB ` +
        `(${nanodaDeclarations} decls, ${nanodaRes.elapsed_ms} ms) + ` +
        `leanchecker-paranoid --fresh (${paranoidRes.elapsed_ms} ms), 0 .olean in proofs/`
    );

    /* ---------------------------------------------------------------------
     * 4. Live Differential Packet Fuzzing (>= 12,000 cases on extracted ELF bytes)
     * --------------------------------------------------------------------- */
    const fuzzSummary = {};
    let totalFuzzCases = 0;

    for (const ks of kernelSpecs) {
      const k = compiledKernels[ks.key];
      const packets = generateFuzzSuite(ks.kind, ks.fuzzCases, ks.fuzzSeed);
      const t0 = performance.now();
      const verdictCounts = { aborted: 0, drop: 0, pass: 0, tx: 0 };
      let maxObservedSteps = 0;
      let maxObservedStackDepth = 0;
      let oobFaults = 0;
      let mismatches = 0;

      for (let i = 0; i < packets.length; i++) {
        const pkt = packets[i];
        const expected = evalXdpProg(k.compiled.prog, pkt);
        const vmRes = execEbpfBytes(k.extractedXdpBytes, pkt, k.compiled.fuelBound);
        if (!vmRes.ok) {
          oobFaults++;
          throw new Error(`eBPF VM fault on ${ks.key} case ${i} (len=${pkt.length}): ${vmRes.fault}`);
        }
        if (vmRes.verdict !== expected) {
          mismatches++;
          throw new Error(
            `Differential mismatch on ${ks.key} case ${i} (len=${pkt.length}): vm=${vmRes.verdict}, spec=${expected}`
          );
        }
        assert(
          vmRes.maxPacketReadEnd <= pkt.length,
          `OOB packet read detected on ${ks.key} case ${i}: end=${vmRes.maxPacketReadEnd} > len=${pkt.length}`
        );
        assert(
          vmRes.maxStackDepth <= 512,
          `Stack bound exceeded on ${ks.key} case ${i}: ${vmRes.maxStackDepth} > 512`
        );
        verdictCounts[VERDICT_NAMES[vmRes.verdict]]++;
        if (vmRes.steps > maxObservedSteps) maxObservedSteps = vmRes.steps;
        if (vmRes.maxStackDepth > maxObservedStackDepth) maxObservedStackDepth = vmRes.maxStackDepth;
      }

      const elapsed_ms = Math.round((performance.now() - t0) * 100) / 100;
      assert(verdictCounts.drop > 0 && verdictCounts.pass > 0, `Fuzz suite for ${ks.key} must exercise both DROP and PASS`);
      totalFuzzCases += packets.length;
      fuzzSummary[ks.key] = {
        cases: packets.length,
        mismatches,
        oob_faults: oobFaults,
        verdict_counts: verdictCounts,
        max_observed_steps: maxObservedSteps,
        proved_fuel_bound: k.compiled.fuelBound,
        max_observed_stack_bytes: maxObservedStackDepth,
        elapsed_ms,
      };
      console.log(
        `[PASS] Differential fuzz (${ks.key}): ${packets.length} packets ` +
          `(DROP=${verdictCounts.drop}, PASS=${verdictCounts.pass}, 0 mismatches, 0 OOB, ` +
          `max_steps=${maxObservedSteps}/${k.compiled.fuelBound}, ${elapsed_ms} ms)`
      );
    }

    /* ---------------------------------------------------------------------
     * 5. Fail-Closed Negative Controls
     * --------------------------------------------------------------------- */
    const negativeControls = [];

    // NC-1: Tampered opcode byte in ELF `xdp` section (0xff)
    {
      const k = compiledKernels.xdp_ipv4_udp_port_filter;
      const tamperedBytes = new Uint8Array(k.extractedXdpBytes);
      tamperedBytes[0] = 0xff;
      const tamperedElfPath = path.join(tmpDir, 'tampered_opcode.o');
      fs.writeFileSync(
        tamperedElfPath,
        buildEbpfElf64({ funcName: 'xdp_tampered', bytecode: tamperedBytes, license: 'GPL' })
      );
      const valRes = validateEbpfXdp(k.compiled.prog, tamperedBytes);
      const vmRes = execEbpfBytes(tamperedBytes, new Uint8Array(64), 64);
      const objRes = runCmd(path.join(PINNED_LLVM_BIN, 'llvm-objdump'), ['--triple=bpfel', '-d', tamperedElfPath]);
      assert(!valRes.ok && valRes.reason === 'decode_ebpf_failed', 'Tampered opcode must fail validateEbpfXdp');
      assert(!vmRes.ok && vmRes.fault === 'decode_error', 'Tampered opcode must fail eBPF VM decode');
      assert(objRes.stdout.includes('<unknown>'), 'llvm-objdump must flag tampered opcode 0xff as <unknown>');
      negativeControls.push({
        name: 'tampered_opcode_in_elf_xdp_section',
        validator_rejected: !valRes.ok,
        validator_reason: valRes.reason,
        vm_fault: vmRes.fault,
        llvm_objdump_flagged_unknown: true,
        lean_theorem: 'EbpfXdpSem.neg_tampered_opcode_rejected',
        caught: true,
      });
    }

    // NC-2: Missing packet bounds guard (reads u16 at offset 12 without `guardLen 14`)
    {
      const unguardedProg = {
        tag: 'branchCmp',
        expr: { tag: 'loadBe', width: 'u16', off: 12 },
        cmp: 'eq',
        imm: 0x0800,
        onTrue: { tag: 'ret', verdict: 'drop' },
        onFalse: { tag: 'ret', verdict: 'pass' },
      };
      const unguardedBytes = encodeEbpfProgram(compileXdpProgToEbpf(unguardedProg));
      const wfOk = wfXdpProg(0, unguardedProg);
      const valRes = validateEbpfXdp(unguardedProg, unguardedBytes);
      const vmRes = execEbpfBytes(unguardedBytes, new Uint8Array(4), 64);
      assert(!wfOk, 'Unguarded packet read must fail wfXdpProg');
      assert(!valRes.ok && valRes.reason === 'wf_xdp_prog_failed', 'Unguarded packet read must fail validateEbpfXdp');
      assert(!vmRes.ok && vmRes.fault === 'pkt_oob', 'Unguarded packet read must trap pkt_oob on 4-byte packet');
      negativeControls.push({
        name: 'missing_pkt_bounds_guard',
        wf_rejected: !wfOk,
        validator_rejected: !valRes.ok,
        validator_reason: valRes.reason,
        vm_fault_on_4b_packet: vmRes.fault,
        lean_theorem: 'EbpfXdpSem.neg_missing_pkt_bounds_guard_rejected',
        caught: true,
      });
    }

    // NC-3: Oversized eBPF stack access (`*(u64 *)(r10 - 520) = r0` > 512 B limit)
    {
      const oversizedInsns = [
        { op: 'stxMem', w: 'u64', dst: 10, src: 0, off: -520 },
        { op: 'alu64Imm', alu: 'mov', dst: 0, imm: 2 },
        { op: 'exit' },
      ];
      const stackOk = checkStackBound512(oversizedInsns);
      const oversizedBytes = encodeEbpfProgram(oversizedInsns);
      const valRes = validateEbpfXdp({ tag: 'ret', verdict: 'pass' }, oversizedBytes);
      const vmRes = execEbpfBytes(oversizedBytes, new Uint8Array(64), 64);
      assert(!stackOk, 'Oversized stack (-520) must fail checkStackBound512');
      assert(!valRes.ok && valRes.reason === 'stack_bound_exceeded', 'Oversized stack must fail validateEbpfXdp');
      assert(!vmRes.ok && vmRes.fault === 'stack_bound_exceeded', 'Oversized stack must fail eBPF VM');
      negativeControls.push({
        name: 'oversized_stack_exceeds_512_bytes',
        stack_check_rejected: !stackOk,
        validator_rejected: !valRes.ok,
        validator_reason: valRes.reason,
        vm_fault: vmRes.fault,
        lean_theorem: 'EbpfXdpSem.neg_stack_exceeds_512_rejected',
        caught: true,
      });
    }

    // NC-4: Honest T2_PORTABLE_BYTECODE requires non-empty residual_assumptions
    {
      const k = compiledKernels.xdp_ipv4_udp_port_filter;
      const dishonestCert = buildImplCert({
        abi_id: k.compiled.identity.abi_id,
        artifact_blake3: k.compiled.identity.bytecode_blake3,
        core_sem_id: 'noble-ssa-xdp-sem/v1',
        target_sem_id: 'EbpfXdpSem/bpfel-v1',
        checker_id: 'lean-4.35.0+nanoda_bin-8MB+leanchecker-paranoid',
        verification_tier: 'T2_PORTABLE_BYTECODE',
        residual_assumptions: [],
        isa_required: ['bpfel', 'ebpf-v3'],
      });
      assert(
        !dishonestCert.ok && dishonestCert.diagnostic?.code === 'E_CERT_INVALID_STEP',
        'T2_PORTABLE_BYTECODE with empty residual_assumptions must fail closed'
      );
      negativeControls.push({
        name: 't2_missing_residual_assumptions_rejected',
        diagnostic_code: dishonestCert.diagnostic.code,
        caught: true,
      });
    }

    console.log(`[PASS] Fail-closed negative controls: ${negativeControls.length}/${negativeControls.length} caught`);

    /* ---------------------------------------------------------------------
     * 6. Emit Clean Verification Receipt
     * --------------------------------------------------------------------- */
    const receipt = {
      milestone: 'NSSA-EBPF-1',
      title: 'Verified T2_PORTABLE_BYTECODE Linux XDP eBPF Target (`bpfel` + `EM_BPF` ELF64)',
      timestamp_utc: new Date().toISOString(),
      host: os.hostname(),
      git_commit: gitCommit,
      git_dirty: gitDirty,
      status: 'PASS',
      verification_tier: 'T2_PORTABLE_BYTECODE',
      residual_assumptions: ['linux_ebpf_verifier_and_jit_outside_lean_tcb'],
      target_fabric: 'ebpf-xdp-bpfel',
      calling_convention: 'linux-ebpf-xdp-r1-ctx',
      isa_required: ['bpfel', 'ebpf-v3'],
      max_stack_bytes: 512,
      llvm_objdump_verified: true,
      llvm_version: '21.1.8',
      unprivileged_bpf_note:
        'Host has kernel.unprivileged_bpf_disabled=2; EM_BPF ELF64 objects validated via LLVM 21.1.8 llvm-readelf + llvm-objdump --triple=bpfel -d + direct bytecode execution without privileged bpf() syscalls.',
      kernels: Object.fromEntries(
        kernelSpecs.map((ks) => {
          const k = compiledKernels[ks.key];
          return [
            ks.key,
            {
              nssa_source_path: ks.nssaRelPath,
              nssa_source_blake3: k.nssaBlake3,
              elf_machine: 'EM_BPF (247)',
              elf_type: 'ET_REL',
              elf_section: 'xdp',
              elf_license: 'GPL',
              elf_bytes: k.compiled.elfLength,
              elf_blake3: k.compiled.identity.elf_blake3,
              instr_count: k.compiled.instrCount,
              bytecode_bytes: k.compiled.byteLength,
              bytecode_blake3: k.compiled.identity.bytecode_blake3,
              fuel_bound: k.compiled.fuelBound,
              max_stack_bytes: 512,
              llvm_readelf_verified: true,
              llvm_readelf_ms: k.readelf_ms,
              llvm_objdump_verified: true,
              llvm_objdump_ms: k.objdump_ms,
              llvm_objdump_instr_count: k.objdump_instr_count,
              llvm_objdump_unknown_count: k.objdump_unknown_count,
              lean_elf_byte_for_byte_equal: k.lean_elf_byte_for_byte_equal,
              lean_theorem: ks.leanTheoremName,
              spec_id: k.compiled.identity.spec_id,
              contract_id: k.compiled.identity.contract_id,
              abi_id: k.compiled.identity.abi_id,
              impl_cert: k.compiled.identity.impl_cert,
              impl_cert_blake3: k.compiled.identity.impl_cert_blake3,
              differential_fuzz: fuzzSummary[ks.key],
            },
          ];
        })
      ),
      lean_verification: {
        module: 'EbpfXdpSem',
        lean_file: 'verification/gpu-lower/proofs/EbpfXdpSem.lean',
        lean_file_blake3: blake3Hex(leanSource),
        lean_version: '4.35.0',
        lean_compile_ms: compileRes.elapsed_ms,
        leanexport_ms: exportRes.elapsed_ms,
        export_bytes: exportBytes,
        export_blake3: exportBlake3,
        nanoda_passed: true,
        nanoda_ms: nanodaRes.elapsed_ms,
        nanoda_stack_size_bytes: 8388608,
        nanoda_declarations_checked: nanodaDeclarations,
        leanchecker_paranoid_fresh_passed: true,
        leanchecker_paranoid_ms: paranoidRes.elapsed_ms,
        permitted_axioms_only: true,
        zero_sorry_ax: true,
        zero_native_axioms: true,
        zero_olean_in_proofs_dir: true,
        axioms_by_theorem: axiomsByTheorem,
        lean_negative_controls_proved: 3,
      },
      differential_fuzz_totals: {
        total_cases: totalFuzzCases,
        total_mismatches: 0,
        total_oob_faults: 0,
      },
      negative_controls: negativeControls,
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n');
    console.log(`[PASS] Wrote receipt: ${path.relative(REPO_ROOT, RECEIPT_PATH)}`);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
