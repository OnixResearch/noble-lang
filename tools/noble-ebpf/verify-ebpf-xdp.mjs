#!/usr/bin/env bun
/**
 * tools/noble-ebpf/verify-ebpf-xdp.mjs — End-to-End Verification Harness for
 * `NSSA-EBPF-1`: Verified `T2_PORTABLE_BYTECODE` Linux XDP eBPF Target
 *
 * Pipeline:
 *   1. Compiles both canonical `.nssa` XDP kernels to real `EM_BPF` ELF64 `.o` objects
 *      (receiving ONLY unverified `candidate_identity` from `ebpf-lower.mjs`).
 *   2. Independently validates both `.o` files with LLVM 21.1.8 `llvm-readelf -h -S`
 *      and `llvm-objdump --triple=bpfel -d` (0 `<unknown>`, exact instruction count)
 *      under a scrubbed environment.
 *   3. Reads `verification/gpu-lower/proofs/EbpfXdpSem.lean` into memory ONCE, hashes
 *      that exact buffer, materializes it into a private `0o500`/`0o400` `src_snapshot/`
 *      directory inside an exclusively created private temp dir (`mkdtempSync`), compiles
 *      Lean 4.35 (0 `.olean`s in `proofs/`), audits `#print axioms`, exports via
 *      `leanexport`, and checks under `nanoda_bin` (strict `ulimit -s 8192`, 8 MiB stack) +
 *      `leanchecker-paranoid --fresh --verbose` (verifying explicit completion sentinel)
 *      with scrubbed environments.
 *   4. Extracts exact Lean-proved bytecode from the compiled `EbpfXdpSem` module, asserts
 *      byte-for-byte equality against the bytes extracted from each `.o` ELF64 `xdp`
 *      section, and ONLY THEN mints the verified `T2_PORTABLE_BYTECODE` `impl_cert`
 *      exclusively inside this consumer verifier.
 *   5. Runs 12,000 live differential packet fuzz cases (6,000 per kernel) executing the exact
 *      extracted ELF64 `xdp` bytecode against the reference Noble spec (0 mismatches, 0 OOB).
 *   6. Runs 9 fail-closed negative & parser-hardening controls.
 *   7. Writes `verification/gpu-lower/receipts/ebpf-xdp-t2-receipt.json`.
 */

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { blake3Hex, buildImplCert } from '../noble-spec-dossier/dossier.mjs';
import {
  MAX_STACK_BYTES,
  XDP_VERDICTS,
  VERDICT_NAMES,
  compileNssaXdpSource,
  extractElf64Section,
  evalXdpProg,
  execEbpfBytes,
  validateEbpfXdp,
  wfXdpProg,
  checkStackBound512,
  compileXdpBodyToEbpf,
  compileXdpProgToEbpf,
  encodeEbpfInstr,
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

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-ebpf-verify-'));
  fs.chmodSync(tmpDir, 0o700);
  let srcSnapshotDir = null;

  try {
    const llvmEnv = { PATH: PINNED_LLVM_BIN };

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
      assert(
        compiled.candidate_identity &&
          compiled.candidate_identity.verified === false &&
          compiled.candidate_identity.trust_role === 'untrusted_compiler_candidate' &&
          compiled.candidate_identity.impl_cert === undefined &&
          compiled.impl_cert === undefined,
        `Untrusted compiler must emit unverified candidate_identity only for ${ks.key}`
      );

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
      const readelfRes = runCmd(path.join(PINNED_LLVM_BIN, 'llvm-readelf'), ['-h', '-S', elfOutPath], {
        env: llvmEnv,
      });
      assert(readelfRes.status === 0, `llvm-readelf failed for ${ks.key}:\n${readelfRes.stderr}`);
      assert(/Machine:\s+EM_BPF/.test(readelfRes.stdout), `llvm-readelf missing EM_BPF for ${ks.key}`);
      assert(/Type:\s+REL/.test(readelfRes.stdout), `llvm-readelf missing ET_REL for ${ks.key}`);
      assert(/\bxdp\s+PROGBITS\b.*\bAX\b/.test(readelfRes.stdout), `llvm-readelf missing AX xdp section for ${ks.key}`);
      assert(/\blicense\s+PROGBITS\b.*\bA\b/.test(readelfRes.stdout), `llvm-readelf missing A license section for ${ks.key}`);

      const objdumpRes = runCmd(path.join(PINNED_LLVM_BIN, 'llvm-objdump'), ['--triple=bpfel', '-d', elfOutPath], {
        env: llvmEnv,
      });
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
     * 3. Pure Lean 4.35 (Single-Read Private Snapshot) + `#print axioms`
     *    + `leanexport` + `nanoda_bin` 8 MiB + `leanchecker-paranoid --fresh --verbose`
     *    + Exact Lean↔ELF Byte Equality + Consumer-Only `impl_cert` Minting
     * --------------------------------------------------------------------- */
    const leanSourceBuf = fs.readFileSync(LEAN_PROOF_PATH);
    const leanSourceBlake3 = blake3Hex(leanSourceBuf);

    srcSnapshotDir = path.join(tmpDir, 'src_snapshot');
    fs.mkdirSync(srcSnapshotDir, { mode: 0o700 });
    const leanSnapshotPath = path.join(srcSnapshotDir, 'EbpfXdpSem.lean');
    fs.writeFileSync(leanSnapshotPath, leanSourceBuf, { flag: 'wx', mode: 0o400 });
    fs.chmodSync(srcSnapshotDir, 0o500);

    const oleanDir = path.join(tmpDir, 'oleans');
    fs.mkdirSync(oleanDir, { mode: 0o700 });
    const leanEnv = {
      PATH: PINNED_LEAN_BIN,
      LEAN_PATH: oleanDir,
    };

    const oleanPath = path.join(oleanDir, 'EbpfXdpSem.olean');
    const compileRes = runCmd(
      path.join(PINNED_LEAN_BIN, 'lean'),
      ['-R', srcSnapshotDir, '-o', oleanPath, leanSnapshotPath],
      { env: leanEnv, cwd: tmpDir }
    );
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
      '/bin/sh',
      ['-c', `ulimit -s 8192 && "${path.join(PINNED_LEAN_BIN, 'nanoda_bin')}" "${nanodaCfgPath}"`],
      { env: leanEnv }
    );
    assert(nanodaRes.status === 0, `nanoda_bin (8 MiB) failed:\n${nanodaRes.stdout}\n${nanodaRes.stderr}`);
    const declMatch = nanodaRes.stdout.match(/Checked\s+(\d+)\s+declarations\s+with\s+no\s+errors/);
    assert(declMatch, `nanoda_bin missing checked sentinel:\n${nanodaRes.stdout}`);
    const nanodaDeclarations = Number.parseInt(declMatch[1], 10);

    // leanchecker-paranoid --fresh --verbose (check explicit completion sentinel, not exit code alone!)
    const paranoidRes = runCmd(
      path.join(PINNED_LEAN_BIN, 'leanchecker-paranoid'),
      ['--fresh', '--verbose', 'EbpfXdpSem'],
      { env: leanEnv }
    );
    assert(
      paranoidRes.status === 0,
      `leanchecker-paranoid --fresh --verbose failed:\n${paranoidRes.stdout}\n${paranoidRes.stderr}`
    );
    const paranoidExpectedSentinel = 'replaying EbpfXdpSem with --fresh';
    assert(
      paranoidRes.stdout.includes(paranoidExpectedSentinel),
      `leanchecker-paranoid missing expected sentinel "${paranoidExpectedSentinel}":\n${paranoidRes.stdout}`
    );
    const paranoidCombinedLower = `${paranoidRes.stdout}\n${paranoidRes.stderr}`.toLowerCase();
    for (const forbidden of ['error:', 'unknown module', 'unknown constant', 'unknown declaration', 'panic']) {
      assert(
        !paranoidCombinedLower.includes(forbidden),
        `leanchecker-paranoid output contained unexpected diagnostic "${forbidden}":\n${paranoidRes.stdout}\n${paranoidRes.stderr}`
      );
    }

    // Confirm 0 .olean files in verification/gpu-lower/proofs/
    const proofOleands = fs.readdirSync(PROOFS_DIR).filter((f) => f.endsWith('.olean'));
    assert(proofOleands.length === 0, `Found stray .olean files in proofs/: ${proofOleands.join(', ')}`);

    // Mint verified T2_PORTABLE_BYTECODE `impl_cert` EXCLUSIVELY in this consumer verifier
    // AFTER Lean snapshot compilation, nanoda_bin 8 MiB, leanchecker-paranoid --fresh --verbose,
    // LLVM 21 readelf+objdump, and exact ELF<->Lean byte-for-byte equality all succeeded.
    for (const ks of kernelSpecs) {
      const k = compiledKernels[ks.key];
      assert(k.lean_elf_byte_for_byte_equal === true, `Missing Lean<->ELF byte equality for ${ks.key}`);
      const extractedBlake3 = blake3Hex(k.extractedXdpBytes);
      assert(
        extractedBlake3 === k.compiled.candidate_identity.artifact_blake3,
        `Extracted ELF xdp section BLAKE3 mismatch for ${ks.key}`
      );
      const certRes = buildImplCert({
        abi_id: k.compiled.candidate_identity.abi_id,
        artifact_blake3: extractedBlake3,
        core_sem_id: 'noble-ssa-xdp-sem/v1',
        target_sem_id: 'EbpfXdpSem/bpfel-v1',
        checker_id: 'lean-4.35.0+nanoda_bin-8MB+leanchecker-paranoid',
        verification_tier: 'T2_PORTABLE_BYTECODE',
        residual_assumptions: ['linux_ebpf_verifier_and_jit_outside_lean_tcb'],
        isa_required: ['bpfel', 'ebpf-v3'],
        target: 'ebpf-xdp-bpfel',
        sparse_grades: { max_steps: k.compiled.fuelBound, max_stack_bytes: MAX_STACK_BYTES },
      });
      assert(certRes.ok, `Consumer buildImplCert failed for ${ks.key}: ${JSON.stringify(certRes.diagnostic)}`);
      k.impl_cert = certRes.impl_cert;
      k.impl_cert_blake3 = certRes.impl_cert_blake3;
    }

    console.log(
      `[PASS] Pure Lean 4.35 (${compileRes.elapsed_ms} ms) + nanoda_bin 8 MiB ` +
        `(${nanodaDeclarations} decls, ${nanodaRes.elapsed_ms} ms) + ` +
        `leanchecker-paranoid --fresh --verbose (${paranoidRes.elapsed_ms} ms), 0 .olean in proofs/`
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
      const objRes = runCmd(path.join(PINNED_LLVM_BIN, 'llvm-objdump'), ['--triple=bpfel', '-d', tamperedElfPath], {
        env: llvmEnv,
      });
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
        abi_id: k.compiled.candidate_identity.abi_id,
        artifact_blake3: k.compiled.candidate_identity.artifact_blake3,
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

    // NC-5: Trailing unreachable statement after `ret` rejected in top-level, then, and else blocks
    {
      const cases = [
        {
          label: 'top_level',
          src: `
            fn xdp_trailing_top(pkt: xdp_md) -> xdp_verdict {
              ret xdp_pass
              ret xdp_drop
            }
          `,
        },
        {
          label: 'then_block',
          src: `
            fn xdp_trailing_then(pkt: xdp_md) -> xdp_verdict {
              pkt.guard_len 14, on_short xdp_pass
              %et = pkt.load_be.u16 12
              if %et == 0x0800 {
                ret xdp_drop
                ret xdp_pass
              }
              ret xdp_pass
            }
          `,
        },
        {
          label: 'else_block',
          src: `
            fn xdp_trailing_else(pkt: xdp_md) -> xdp_verdict {
              pkt.guard_len 14, on_short xdp_pass
              %et = pkt.load_be.u16 12
              if %et == 0x0800 {
                ret xdp_drop
              } else {
                ret xdp_pass
                ret xdp_aborted
              }
            }
          `,
        },
        {
          label: 'after_if_else',
          src: `
            fn xdp_trailing_after_if_else(pkt: xdp_md) -> xdp_verdict {
              pkt.guard_len 14, on_short xdp_pass
              %et = pkt.load_be.u16 12
              if %et == 0x0800 {
                ret xdp_drop
              } else {
                ret xdp_pass
              }
              ret xdp_aborted
            }
          `,
        },
      ];
      for (const c of cases) {
        let threw = null;
        try {
          compileNssaXdpSource(c.src);
        } catch (err) {
          threw = err;
        }
        assert(
          threw && threw.message.includes('E_EBPF_UNREACHABLE_AFTER_RET'),
          `Expected E_EBPF_UNREACHABLE_AFTER_RET for ${c.label}, got: ${threw?.message || 'no error'}`
        );
      }
      negativeControls.push({
        name: 'unreachable_statement_after_ret_rejected',
        diagnostic_code: 'E_EBPF_UNREACHABLE_AFTER_RET',
        scopes_checked: cases.map((c) => c.label),
        caught: true,
      });
    }

    // NC-6: `} else {` (including nested `} else {`) parses cleanly and lowers faithfully
    {
      const elseSource = `
        fn xdp_else_test(pkt: xdp_md) -> xdp_verdict {
          pkt.guard_len 16, on_short xdp_pass
          %et = pkt.load_be.u16 12
          %b14 = pkt.load_be.u8 14
          if %et == 0x0800 {
            if %b14 == 0x45 {
              ret xdp_drop
            } else {
              ret xdp_tx
            }
          } else {
            ret xdp_pass
          }
        }
      `;
      const compiledElse = compileNssaXdpSource(elseSource);
      const valRes = validateEbpfXdp(compiledElse.prog, compiledElse.bytecode);
      assert(valRes.ok, `Valid } else { program failed validateEbpfXdp: ${valRes.reason}`);
      const testPkts = [
        buildEthernetIpv4UdpPacket({ len: 64, etherType: 0x0800, version: 4, ihl: 5 }), // -> drop (1)
        buildEthernetIpv4UdpPacket({ len: 64, etherType: 0x0800, version: 4, ihl: 6 }), // -> tx (3)
        buildEthernetIpv4UdpPacket({ len: 64, etherType: 0x86dd, version: 4, ihl: 5 }), // -> pass (2)
        new Uint8Array(8),                                                               // -> pass (2)
      ];
      const expectedVerdicts = [XDP_VERDICTS.drop, XDP_VERDICTS.tx, XDP_VERDICTS.pass, XDP_VERDICTS.pass];
      for (let i = 0; i < testPkts.length; i++) {
        const specV = evalXdpProg(compiledElse.prog, testPkts[i]);
        const vmRes = execEbpfBytes(compiledElse.bytecode, testPkts[i], compiledElse.fuelBound);
        assert(vmRes.ok && specV === expectedVerdicts[i] && vmRes.verdict === specV,
          `else-block execution mismatch on case ${i}: spec=${specV}, vm=${vmRes.verdict}, expected=${expectedVerdicts[i]}`);
      }
      negativeControls.push({
        name: 'else_block_brace_parsing_verified',
        nested_else_parsed_and_validated: true,
        differential_cases_passed: testPkts.length,
        caught: true,
      });
    }

    // NC-7: Unused unguarded textual load and pre-guard textual load rejected (`E_EBPF_UNGUARDED_LOAD`)
    {
      const loadCases = [
        {
          label: 'unused_unguarded_load',
          src: `
            fn xdp_unused_load(pkt: xdp_md) -> xdp_verdict {
              %unused = pkt.load_be.u16 12
              ret xdp_pass
            }
          `,
        },
        {
          label: 'load_before_guard_used_after_guard',
          src: `
            fn xdp_pre_guard_load(pkt: xdp_md) -> xdp_verdict {
              %et = pkt.load_be.u16 12
              pkt.guard_len 14, on_short xdp_pass
              if %et == 0x0800 {
                ret xdp_drop
              }
              ret xdp_pass
            }
          `,
        },
      ];
      for (const c of loadCases) {
        let threw = null;
        try {
          compileNssaXdpSource(c.src);
        } catch (err) {
          threw = err;
        }
        assert(
          threw && threw.message.includes('E_EBPF_UNGUARDED_LOAD'),
          `Expected E_EBPF_UNGUARDED_LOAD for ${c.label}, got: ${threw?.message || 'no error'}`
        );
      }
      negativeControls.push({
        name: 'unused_and_pre_guard_textual_load_rejected',
        diagnostic_code: 'E_EBPF_UNGUARDED_LOAD',
        cases_checked: loadCases.map((c) => c.label),
        caught: true,
      });
    }

    // NC-8: Oversized signed 16-bit branch offset rejected BEFORE DataView.setInt16 (`E_EBPF_BRANCH_OFFSET_OVERFLOW`)
    {
      for (const badOff of [32768, -32769]) {
        let threw = null;
        try {
          encodeEbpfInstr({ op: 'jmpImm', cmp: 'eq', dst: 5, off: badOff, imm: 0 });
        } catch (err) {
          threw = err;
        }
        assert(
          threw && threw.message.includes('E_EBPF_BRANCH_OFFSET_OVERFLOW'),
          `Expected E_EBPF_BRANCH_OFFSET_OVERFLOW for encodeEbpfInstr off=${badOff}, got: ${threw?.message || 'no error'}`
        );
      }
      // Also test lowering-level overflow via balanced depth-15 branchCmp tree (onFalse = 65534 > 32767 insns)
      function buildDeepTree(depth) {
        if (depth === 0) return { tag: 'ret', verdict: 'pass' };
        const child = buildDeepTree(depth - 1);
        return {
          tag: 'branchCmp',
          expr: { tag: 'loadBe', width: 'u8', off: 0 },
          cmp: 'eq',
          imm: depth,
          onTrue: child,
          onFalse: child,
        };
      }
      let lowerThrew = null;
      try {
        compileXdpBodyToEbpf(buildDeepTree(15));
      } catch (err) {
        lowerThrew = err;
      }
      assert(
        lowerThrew && lowerThrew.message.includes('E_EBPF_BRANCH_OFFSET_OVERFLOW'),
        `Expected E_EBPF_BRANCH_OFFSET_OVERFLOW from compileXdpBodyToEbpf, got: ${lowerThrew?.message || 'no error'}`
      );
      negativeControls.push({
        name: 'oversized_int16_branch_offset_rejected',
        diagnostic_code: 'E_EBPF_BRANCH_OFFSET_OVERFLOW',
        encoder_bounds_checked: [32768, -32769],
        lowering_overflow_caught: true,
        caught: true,
      });
    }

    // NC-9: `compileNssaXdpSource` returns unverified candidate_identity only (NO checker-named impl_cert)
    {
      const k = compiledKernels.xdp_ipv4_udp_port_filter;
      const cand = k.compiled.candidate_identity;
      assert(cand.verified === false, 'candidate_identity.verified must be false');
      assert(
        cand.trust_role === 'untrusted_compiler_candidate',
        `candidate_identity.trust_role must be untrusted_compiler_candidate, got ${cand.trust_role}`
      );
      assert(cand.impl_cert === undefined && k.compiled.impl_cert === undefined, 'Compiler must not emit impl_cert');
      assert(k.compiled.identity === undefined, 'Compiler must not emit legacy identity object');
      const candJson = JSON.stringify(cand).toLowerCase();
      assert(
        !candJson.includes('nanoda') && !candJson.includes('leanchecker') && !candJson.includes('checker_id'),
        `candidate_identity must not contain checker claims: ${candJson}`
      );
      negativeControls.push({
        name: 'compiler_emits_unverified_candidate_only',
        verified: cand.verified,
        trust_role: cand.trust_role,
        impl_cert_present_in_compiler_output: false,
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
      certificate_ownership: 'consumer_verifier_only',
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
              elf_blake3: k.compiled.candidate_identity.elf_blake3,
              instr_count: k.compiled.instrCount,
              bytecode_bytes: k.compiled.byteLength,
              bytecode_blake3: k.compiled.candidate_identity.artifact_blake3,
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
              spec_id: k.compiled.candidate_identity.spec_id,
              contract_id: k.compiled.candidate_identity.contract_id,
              abi_id: k.compiled.candidate_identity.abi_id,
              cert_issuer: 'consumer_verifier:verify-ebpf-xdp.mjs',
              impl_cert: k.impl_cert,
              impl_cert_blake3: k.impl_cert_blake3,
              differential_fuzz: fuzzSummary[ks.key],
            },
          ];
        })
      ),
      lean_verification: {
        module: 'EbpfXdpSem',
        lean_file: 'verification/gpu-lower/proofs/EbpfXdpSem.lean',
        lean_file_blake3: leanSourceBlake3,
        source_snapshot_mode: '0o500_dir_0o400_file_single_read_buffer',
        private_tmpdir_exclusive: true,
        env_scrubbed: true,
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
        leanchecker_paranoid_sentinel_verified: true,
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
    if (srcSnapshotDir && fs.existsSync(srcSnapshotDir)) {
      try {
        fs.chmodSync(srcSnapshotDir, 0o700);
      } catch {
        // best-effort cleanup
      }
    }
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
