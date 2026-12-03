#!/usr/bin/env bun
/**
 * tools/noble-ebpf/verify-ebpf-xdp.mjs — End-to-End Verification Harness for
 * `NSSA-EBPF-1`: Verified `T2_PORTABLE_BYTECODE` Linux XDP eBPF Target
 *
 * Pipeline:
 *   1. Compiles both canonical `.nssa` XDP kernels to real `EM_BPF` ELF64 `.o` objects
 *      (receiving ONLY unverified `candidate_identity` from `ebpf-lower.mjs`).
 *   2. Independently validates both `.o` files against the strict relocation-free & CO-RE-free
 *      6-section `EM_BPF` ELF64 object profile (`verifyStrictRelocationFreeEbpfObject`: exact
 *      `ET_REL`/`EM_BPF`/`e_phnum=0`/`e_shnum=6`, exact section set `{ "", "xdp", "license",
 *      ".symtab", ".strtab", ".shstrtab" }`, rejecting any `SHT_REL`/`SHT_RELA` or `.BTF`/
 *      `.BTF.ext`/`.maps`/etc. section, exhaustive `.symtab` check allowing ONLY NULL + sole
 *      global `STT_FUNC` `<funcName>` bound to `xdp`), plus LLVM 21.1.8 `llvm-readelf -h -S`,
 *      `llvm-readelf -r` (asserting `'There are no relocations in this file.'`), and
 *      `llvm-objdump --triple=bpfel -d --section=xdp` (0 `<unknown>`, exact byte-for-byte
 *      disassembly equality against ELF `xdp` bytes and Lean-proved bytes) under a scrubbed
 *      environment.
 *   3. In canonical release mode (`!allowDirtyDiagnostic`), reads EVERY verified release
 *      input (`EbpfXdpSem.lean` and each kernel's `.nssa` file) directly from the immutable
 *      Git commit object via `git --no-replace-objects show <gitCommit>:<relPath>` under a
 *      scrubbed env with `GIT_NO_REPLACE_OBJECTS=1` (verifying `status === 0` and
 *      byte-for-byte equality with the working-tree file — zero provenance TOCTOU), verifies
 *      `EbpfXdpSem.lean`'s BLAKE3 digest against consumer-pinned `PINNED_EBPF_XDP_SEM_BLAKE3`
 *      BEFORE elaboration (`E_EBPF_SEMANTICS_PIN_MISMATCH`), materializes it into a private
 *      `0o500`/`0o400` `src_snapshot/` directory inside an exclusively created private
 *      temp dir (`mkdtempSync`), compiles Lean 4.35 (0 `.olean`s in `proofs/`), audits
 *      `#print axioms`, exports via `leanexport`, and checks under `nanoda_bin` (strict
 *      `ulimit -s 8192`, 8 MiB stack via constant shell fragment) +
 *      `leanchecker-paranoid --fresh --verbose` (verifying explicit completion sentinel)
 *      with scrubbed environments.
 *   4. Extracts exact Lean-proved bytecode and `fuelFor` directly from the compiled
 *      `EbpfXdpSem` module, asserts byte-for-byte equality against the bytes extracted
 *      from each on-disk `.o` ELF64 `xdp` section and `llvm-objdump` disassembly,
 *      independently derives and verifies consumer-pinned `spec_id`/`contract_id`/`abi_id`
 *      (explicitly binding the `EbpfXdpSem.XdpCtx.noWrap` 65,536-byte address-domain
 *      headroom precondition in `calling_conv` + `residual_assumptions`) + actual on-disk
 *      ELF BLAKE3, and ONLY THEN mints the verified `T2_PORTABLE_BYTECODE` `impl_cert`
 *      exclusively inside this consumer verifier on a clean git tree.
 *   5. Runs 12,000 live differential packet fuzz cases (6,000 per kernel) executing the exact
 *      extracted ELF64 `xdp` bytecode against the consumer-owned canonical Noble spec
 *      (0 mismatches, 0 OOB).
 *   6. Runs 16 fail-closed negative & parser/ELF/relocation-free/provenance/nanoda-hardening controls.
 *   7. Re-verifies `git --no-replace-objects rev-parse HEAD === gitCommit` and
 *      `git --no-replace-objects status --porcelain === ""` immediately before writing
 *      `verification/gpu-lower/receipts/ebpf-xdp-t2-receipt.json` (release mode only).
 */

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import {
  blake3Hex,
  computeSpecId,
  computeContractId,
  computeAbiId,
  buildImplCert,
} from '../noble-spec-dossier/dossier.mjs';
import {
  XDP_VERDICTS,
  VERDICT_NAMES,
  compileNssaXdpSource,
  extractElf64Section,
  extractUniqueElf64Section,
  extractElf64Symbol,
  verifyElf64XdpSectionAndSymbol,
  verifyStrictRelocationFreeEbpfObject,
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
const LEAN_PROOF_REL_PATH = 'verification/gpu-lower/proofs/EbpfXdpSem.lean';
const RECEIPT_PATH = path.join(REPO_ROOT, 'verification/gpu-lower/receipts/ebpf-xdp-t2-receipt.json');

const SCRUBBED_GIT_ENV = Object.freeze({
  PATH: '/run/current-system/sw/bin:/usr/bin:/bin',
  GIT_NO_REPLACE_OBJECTS: '1',
  GIT_CONFIG_NOSYSTEM: '1',
  GIT_CONFIG_GLOBAL: '/dev/null',
  LC_ALL: 'C',
});

/**
 * Consumer-owned pre-elaboration release source pin for `verification/gpu-lower/proofs/EbpfXdpSem.lean`.
 * Checked immediately after single-read buffer load and BEFORE invoking `lean`.
 */
const PINNED_EBPF_XDP_SEM_BLAKE3 = 'cfcab5b7a4f49b40b8e8c38ae2908780488ce3ffe486cae0fd6ad2754197f1db';

const CONSUMER_MAX_STACK_BYTES = 512;
const CONSUMER_CALLING_CONV = 'linux-ebpf-xdp-r1-ctx+nowrap64k';
const CONSUMER_RESIDUAL_ASSUMPTIONS = Object.freeze([
  'linux_ebpf_verifier_and_jit_outside_lean_tcb',
  'xdp_md_nowrap_65536_headroom_precondition',
]);
/**
 * Consumer-owned disclosure of the Lean `EbpfXdpSem.XdpCtx.noWrap` address-domain premise
 * quantified over by both concrete Lean verification theorems (`EbpfXdpSem.lean:1039-1041, 1799-1812`).
 * Emits a single authoritative strict `< 2^64` predicate matching Lean (`base + 65536 < 2^64`).
 */
const CONSUMER_XDP_ABI_DOMAIN_PRECONDITIONS = Object.freeze({
  lean_predicate: 'EbpfXdpSem.XdpCtx.noWrap',
  lean_source_lines: 'verification/gpu-lower/proofs/EbpfXdpSem.lean:1039-1041',
  formula: 'data <= data_end && data + pkt_len < 2^64 && data + 65536 < 2^64',
  lean_exact_formula:
    'ctx.pktBase.toNat + ctx.pkt.length < 18446744073709551616 && ctx.pktBase.toNat + 65536 < 18446744073709551616',
  headroom_bytes: 65536,
  address_space_bits: 64,
  bound_in_abi_calling_conv: CONSUMER_CALLING_CONV,
  bound_in_residual_assumption: 'xdp_md_nowrap_65536_headroom_precondition',
});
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
 * Consumer-Owned Canonical Program Specs, Identity Derivation & Release Gates
 * ========================================================================= */

const CANONICAL_XDP_IPV4_UDP_FILTER_PROG = Object.freeze({
  tag: 'guardLen',
  minLen: 14,
  onShort: 'pass',
  next: {
    tag: 'branchCmp',
    expr: { tag: 'loadBe', width: 'u16', off: 12 },
    cmp: 'ne',
    imm: 0x0800,
    onTrue: { tag: 'ret', verdict: 'pass' },
    onFalse: {
      tag: 'guardLen',
      minLen: 34,
      onShort: 'pass',
      next: {
        tag: 'branchCmp',
        expr: { tag: 'rshImm', expr: { tag: 'loadBe', width: 'u8', off: 14 }, shift: 4 },
        cmp: 'ne',
        imm: 4,
        onTrue: { tag: 'ret', verdict: 'pass' },
        onFalse: {
          tag: 'branchCmp',
          expr: { tag: 'andImm', expr: { tag: 'loadBe', width: 'u8', off: 14 }, mask: 0x0f },
          cmp: 'ne',
          imm: 5,
          onTrue: { tag: 'ret', verdict: 'pass' },
          onFalse: {
            tag: 'branchCmp',
            expr: { tag: 'loadBe', width: 'u8', off: 23 },
            cmp: 'ne',
            imm: 17,
            onTrue: { tag: 'ret', verdict: 'pass' },
            onFalse: {
              tag: 'guardLen',
              minLen: 42,
              onShort: 'pass',
              next: {
                tag: 'branchCmp',
                expr: { tag: 'loadBe', width: 'u16', off: 36 },
                cmp: 'eq',
                imm: 6379,
                onTrue: { tag: 'ret', verdict: 'drop' },
                onFalse: { tag: 'ret', verdict: 'pass' },
              },
            },
          },
        },
      },
    },
  },
});

const CANONICAL_XDP_RESP_SYN_GUARD_PROG = Object.freeze({
  tag: 'guardLen',
  minLen: 14,
  onShort: 'pass',
  next: {
    tag: 'branchCmp',
    expr: { tag: 'loadBe', width: 'u16', off: 12 },
    cmp: 'ne',
    imm: 0x0800,
    onTrue: { tag: 'ret', verdict: 'pass' },
    onFalse: {
      tag: 'guardLen',
      minLen: 34,
      onShort: 'pass',
      next: {
        tag: 'branchCmp',
        expr: { tag: 'rshImm', expr: { tag: 'loadBe', width: 'u8', off: 14 }, shift: 4 },
        cmp: 'ne',
        imm: 4,
        onTrue: { tag: 'ret', verdict: 'pass' },
        onFalse: {
          tag: 'branchCmp',
          expr: { tag: 'andImm', expr: { tag: 'loadBe', width: 'u8', off: 14 }, mask: 0x0f },
          cmp: 'ne',
          imm: 5,
          onTrue: { tag: 'ret', verdict: 'pass' },
          onFalse: {
            tag: 'branchCmp',
            expr: { tag: 'loadBe', width: 'u8', off: 23 },
            cmp: 'ne',
            imm: 6,
            onTrue: { tag: 'ret', verdict: 'pass' },
            onFalse: {
              tag: 'guardLen',
              minLen: 54,
              onShort: 'pass',
              next: {
                tag: 'branchCmp',
                expr: { tag: 'loadBe', width: 'u16', off: 36 },
                cmp: 'ne',
                imm: 6379,
                onTrue: { tag: 'ret', verdict: 'pass' },
                onFalse: {
                  tag: 'branchCmp',
                  expr: { tag: 'andImm', expr: { tag: 'loadBe', width: 'u8', off: 47 }, mask: 0x03 },
                  cmp: 'eq',
                  imm: 0x03,
                  onTrue: { tag: 'ret', verdict: 'drop' },
                  onFalse: {
                    tag: 'branchCmp',
                    expr: { tag: 'andImm', expr: { tag: 'loadBe', width: 'u8', off: 47 }, mask: 0x06 },
                    cmp: 'eq',
                    imm: 0x06,
                    onTrue: { tag: 'ret', verdict: 'drop' },
                    onFalse: {
                      tag: 'branchCmp',
                      expr: { tag: 'loadBe', width: 'u8', off: 47 },
                      cmp: 'eq',
                      imm: 0x02,
                      onTrue: { tag: 'ret', verdict: 'drop' },
                      onFalse: { tag: 'ret', verdict: 'pass' },
                    },
                  },
                },
              },
            },
          },
        },
      },
    },
  },
});

function parseCliArgs(argv) {
  let allowUnpinnedSemantics = false;
  let allowDirtyDiagnostic = false;
  for (const arg of argv) {
    if (arg === '--allow-unpinned-semantics') {
      allowUnpinnedSemantics = true;
    } else if (arg === '--allow-dirty-diagnostic') {
      allowDirtyDiagnostic = true;
    } else {
      throw new Error(
        `E_EBPF_UNKNOWN_CLI_ARG: unrecognized CLI argument "${arg}" (allowed: --allow-unpinned-semantics, --allow-dirty-diagnostic)`
      );
    }
  }
  return { allowUnpinnedSemantics, allowDirtyDiagnostic };
}

function checkGitCleanTree({ allowDirtyDiagnostic = false } = {}) {
  const gitCommitRes = runCmd('git', ['--no-replace-objects', 'rev-parse', 'HEAD'], {
    cwd: REPO_ROOT,
    env: SCRUBBED_GIT_ENV,
  });
  if (gitCommitRes.error || gitCommitRes.status !== 0) {
    throw new Error(
      `E_EBPF_GIT_STATUS_FAILED: git --no-replace-objects rev-parse HEAD failed (status=${gitCommitRes.status}): ${gitCommitRes.stderr || gitCommitRes.error?.message || ''}`
    );
  }
  const gitCommit = gitCommitRes.stdout.trim();
  if (!/^[0-9a-f]{40}$/.test(gitCommit)) {
    throw new Error(
      `E_EBPF_GIT_STATUS_FAILED: git --no-replace-objects rev-parse HEAD did not return a 40-hex commit SHA: ${JSON.stringify(gitCommit)}`
    );
  }

  const gitStatusRes = runCmd('git', ['--no-replace-objects', 'status', '--porcelain'], {
    cwd: REPO_ROOT,
    env: SCRUBBED_GIT_ENV,
  });
  if (gitStatusRes.error || gitStatusRes.status !== 0) {
    throw new Error(
      `E_EBPF_GIT_STATUS_FAILED: git --no-replace-objects status --porcelain failed (status=${gitStatusRes.status}): ${gitStatusRes.stderr || gitStatusRes.error?.message || ''}`
    );
  }
  const gitDirty = gitStatusRes.stdout.trim().length > 0;
  if (gitDirty && !allowDirtyDiagnostic) {
    throw new Error(
      `E_EBPF_DIRTY_WORKING_TREE: refusing canonical release verification on dirty git working tree ` +
        `(commit=${gitCommit}; pass --allow-dirty-diagnostic ONLY for non-release diagnostics)`
    );
  }
  return { gitCommit, gitDirty };
}

function readImmutableGitBlob(gitCommit, relPath) {
  const res = spawnSync('git', ['--no-replace-objects', 'show', `${gitCommit}:${relPath}`], {
    cwd: REPO_ROOT,
    env: SCRUBBED_GIT_ENV,
    encoding: 'buffer',
    maxBuffer: 64 * 1024 * 1024,
  });
  if (res.error || res.status !== 0) {
    const errText = Buffer.isBuffer(res.stderr) ? res.stderr.toString('utf8') : String(res.stderr || '');
    throw new Error(
      `E_EBPF_PROVENANCE_MISMATCH: git --no-replace-objects show ${gitCommit}:${relPath} failed (status=${res.status}): ${errText || res.error?.message || ''}`
    );
  }
  return Buffer.isBuffer(res.stdout) ? res.stdout : Buffer.from(res.stdout || '');
}

/**
 * Parse every 8-byte eBPF instruction's hex bytes directly from
 * `llvm-objdump --triple=bpfel -d --section=xdp` stdout and assert exact
 * byte-for-byte equality with `expectedBytes`.
 */
function parseAndVerifyLlvmObjdumpXdpBytes(objdumpStdout, expectedFuncName, expectedBytes) {
  if (objdumpStdout.includes('<unknown>')) {
    throw new Error(
      `E_EBPF_OBJDUMP_BYTES_MISMATCH: llvm-objdump emitted <unknown> for ${expectedFuncName}`
    );
  }
  const lines = objdumpStdout.split(/\r?\n/);
  const sectionHeaders = [];
  for (let idx = 0; idx < lines.length; idx++) {
    const m = lines[idx].match(/^Disassembly of section (.+):$/);
    if (m) sectionHeaders.push({ lineIdx: idx, section: m[1] });
  }
  if (sectionHeaders.length !== 1 || sectionHeaders[0].section !== 'xdp') {
    throw new Error(
      `E_EBPF_OBJDUMP_BYTES_MISMATCH: expected exactly 1 "Disassembly of section xdp:" header for ${expectedFuncName}, ` +
        `found ${sectionHeaders.map((h) => h.section).join(', ') || 'none'}`
    );
  }

  let sawFuncLabel = false;
  let expectedInsnIdx = 0;
  const parsedBytes = [];

  for (let i = sectionHeaders[0].lineIdx + 1; i < lines.length; i++) {
    const line = lines[i];
    if (line.trim() === '') continue;

    const symMatch = line.match(/^([0-9a-f]{16}) <([^>]+)>:$/i);
    if (symMatch) {
      if (sawFuncLabel || symMatch[1] !== '0000000000000000' || symMatch[2] !== expectedFuncName) {
        throw new Error(
          `E_EBPF_OBJDUMP_BYTES_MISMATCH: unexpected symbol label "${line}" in xdp disassembly ` +
            `(expected single "0000000000000000 <${expectedFuncName}>:")`
        );
      }
      sawFuncLabel = true;
      continue;
    }

    if (!sawFuncLabel) {
      throw new Error(
        `E_EBPF_OBJDUMP_BYTES_MISMATCH: instruction or text before symbol <${expectedFuncName}>: "${line}"`
      );
    }

    const insnMatch = line.match(/^\s*(\d+):\s+([0-9a-f]{2}(?:\s+[0-9a-f]{2}){7})\s+(\S.*)$/i);
    if (!insnMatch) {
      throw new Error(
        `E_EBPF_OBJDUMP_BYTES_MISMATCH: malformed or non-8-byte llvm-objdump line in xdp section for ${expectedFuncName}: "${line}"`
      );
    }
    const insnIdx = Number.parseInt(insnMatch[1], 10);
    if (insnIdx !== expectedInsnIdx) {
      throw new Error(
        `E_EBPF_OBJDUMP_BYTES_MISMATCH: non-contiguous instruction index in llvm-objdump for ${expectedFuncName}: ` +
          `expected ${expectedInsnIdx}, got ${insnIdx}`
      );
    }
    const hexTokens = insnMatch[2].trim().split(/\s+/);
    if (hexTokens.length !== 8) {
      throw new Error(
        `E_EBPF_OBJDUMP_BYTES_MISMATCH: expected 8 hex bytes on instruction ${insnIdx} for ${expectedFuncName}`
      );
    }
    for (const tok of hexTokens) {
      parsedBytes.push(Number.parseInt(tok, 16));
    }
    expectedInsnIdx++;
  }

  if (!sawFuncLabel) {
    throw new Error(
      `E_EBPF_OBJDUMP_BYTES_MISMATCH: llvm-objdump missing symbol header <${expectedFuncName}> in section xdp`
    );
  }

  const objdumpBytes = new Uint8Array(parsedBytes);
  const objdumpHex = bytesToHex(objdumpBytes);
  const expectedHex = bytesToHex(expectedBytes);
  if (objdumpHex !== expectedHex) {
    throw new Error(
      `E_EBPF_OBJDUMP_BYTES_MISMATCH: llvm-objdump disassembled xdp bytes != ELF xdp section bytes for ${expectedFuncName} ` +
        `(objdump=${objdumpBytes.length} B, elf=${expectedBytes.length} B)`
    );
  }

  return {
    instrCount: expectedInsnIdx,
    bytes: objdumpBytes,
    hex: objdumpHex,
  };
}

/**
 * Independently invoke `llvm-readelf -r <elfPath>` under scrubbed `llvmEnv` and
 * require `status === 0` AND stdout stating `'There are no relocations in this file.'`.
 * Fails closed with `E_EBPF_LLVM_RELOCATIONS_PRESENT` if any relocation table or entry exists.
 */
function verifyLlvmReadelfNoRelocations(elfPath, kernelKey, llvmEnv) {
  const relocRes = runCmd(path.join(PINNED_LLVM_BIN, 'llvm-readelf'), ['-r', elfPath], {
    env: llvmEnv,
  });
  if (relocRes.error || relocRes.status !== 0) {
    throw new Error(
      `E_EBPF_LLVM_RELOCATIONS_PRESENT: llvm-readelf -r failed for ${kernelKey} ` +
        `(status=${relocRes.status}): ${relocRes.stderr || relocRes.error?.message || ''}`
    );
  }
  const trimmed = relocRes.stdout.trim();
  if (
    !relocRes.stdout.includes('There are no relocations in this file.') ||
    trimmed !== 'There are no relocations in this file.'
  ) {
    throw new Error(
      `E_EBPF_LLVM_RELOCATIONS_PRESENT: llvm-readelf -r detected relocations or unexpected output for ${kernelKey}:\n${relocRes.stdout}`
    );
  }
  return relocRes;
}

/**
 * Parse the `nanoda_bin` checked-declaration summary from stdout and assert a
 * strictly positive safe integer (`count > 0`) so an empty export printing
 * `Checked 0 declarations with no errors` can never pass.
 */
function parseNanodaCheckedDeclarations(stdout) {
  const text = typeof stdout === 'string' ? stdout : '';
  const declMatch = text.match(/Checked\s+(\d+)\s+declarations\s+with\s+no\s+errors/);
  if (!declMatch) {
    throw new Error(`E_EBPF_NANODA_MISSING_SENTINEL: nanoda_bin missing checked sentinel:\n${text}`);
  }
  const count = Number.parseInt(declMatch[1], 10);
  if (!Number.isSafeInteger(count) || count <= 0) {
    throw new Error(
      `E_EBPF_NANODA_ZERO_DECLS: nanoda_bin checked declaration count must be a positive safe integer (> 0), got ${declMatch[1]}:\n${text}`
    );
  }
  return count;
}

/**
 * Zero-TOCTOU release input loader:
 * In canonical release mode (`!allowDirtyDiagnostic`), reads the verified release input directly
 * from the immutable Git commit object (`git show ${gitCommit}:${relPath}`) AND asserts exact
 * byte-for-byte equality with the working-tree file, returning the immutable Git blob buffer.
 */
function loadVerifiedReleaseInput({
  gitCommit,
  relPath,
  allowDirtyDiagnostic = false,
  readGitBlobFn = readImmutableGitBlob,
  readWorktreeFn = (absPath) => fs.readFileSync(absPath),
}) {
  const absPath = path.join(REPO_ROOT, relPath);
  const worktreeRaw = readWorktreeFn(absPath);
  const worktreeBuf = Buffer.isBuffer(worktreeRaw) ? worktreeRaw : Buffer.from(worktreeRaw);

  if (allowDirtyDiagnostic) {
    return {
      buf: worktreeBuf,
      sourceOrigin: 'working_tree_diagnostic',
      gitBlobVerified: false,
    };
  }

  const gitRaw = readGitBlobFn(gitCommit, relPath);
  const gitBuf = Buffer.isBuffer(gitRaw) ? gitRaw : Buffer.from(gitRaw);
  if (!gitBuf.equals(worktreeBuf)) {
    throw new Error(
      `E_EBPF_PROVENANCE_MISMATCH: working-tree file "${relPath}" differs from immutable git object ` +
        `${gitCommit}:${relPath} (git_blake3=${blake3Hex(gitBuf)}, worktree_blake3=${blake3Hex(worktreeBuf)}; ` +
        `refusing canonical release issuance)`
    );
  }

  return {
    buf: gitBuf,
    sourceOrigin: 'git_show_immutable_commit',
    gitBlobVerified: true,
  };
}

/**
 * Re-verifies `git rev-parse HEAD === expectedGitCommit` and `git status --porcelain === ""`
 * immediately before writing the canonical release receipt so concurrent HEAD movement or
 * working-tree edits cannot slip past startup checks.
 */
function reverifyGitCleanTreeBeforeReceipt({
  expectedGitCommit,
  allowDirtyDiagnostic = false,
  checkGitFn = checkGitCleanTree,
}) {
  if (allowDirtyDiagnostic) {
    return { verified: false, gitCommit: expectedGitCommit, gitDirty: true };
  }
  const post = checkGitFn({ allowDirtyDiagnostic: true });
  if (post.gitCommit !== expectedGitCommit) {
    throw new Error(
      `E_EBPF_PROVENANCE_MISMATCH: git HEAD moved during verification ` +
        `(expected=${expectedGitCommit}, observed=${post.gitCommit}; refusing canonical release receipt)`
    );
  }
  if (post.gitDirty) {
    throw new Error(
      `E_EBPF_PROVENANCE_MISMATCH: git working tree became dirty before receipt write ` +
        `(commit=${expectedGitCommit}; refusing canonical release receipt)`
    );
  }
  return { verified: true, gitCommit: post.gitCommit, gitDirty: false };
}

function verifyLeanSemanticsSourcePin(leanSourceBuf, { allowUnpinnedSemantics = false } = {}) {
  const leanSourceBlake3 = blake3Hex(leanSourceBuf);
  const pinnedMatch = leanSourceBlake3 === PINNED_EBPF_XDP_SEM_BLAKE3;
  if (!pinnedMatch && !allowUnpinnedSemantics) {
    throw new Error(
      `E_EBPF_SEMANTICS_PIN_MISMATCH: EbpfXdpSem.lean BLAKE3 ${leanSourceBlake3} does not match ` +
        `consumer-pinned release digest ${PINNED_EBPF_XDP_SEM_BLAKE3} (refusing Lean elaboration; ` +
        `pass --allow-unpinned-semantics ONLY for non-release diagnostics)`
    );
  }
  return { leanSourceBlake3, pinnedMatch };
}

function consumerExprFuel(expr) {
  if (expr.tag === 'loadBe') return expr.width === 'u8' ? 1 : 2;
  return consumerExprFuel(expr.expr) + 1;
}

function consumerBodyFuel(prog) {
  if (prog.tag === 'ret') return 2;
  if (prog.tag === 'guardLen') return 3 + Math.max(consumerBodyFuel(prog.next), 2);
  if (prog.tag === 'branchCmp') {
    return consumerExprFuel(prog.expr) + 1 + Math.max(consumerBodyFuel(prog.onTrue), consumerBodyFuel(prog.onFalse));
  }
  throw new Error(`Unknown consumer XdpProg tag: ${prog.tag}`);
}

function consumerFuelFor(prog) {
  return 2 + consumerBodyFuel(prog);
}

function deriveConsumerXdpIdentity({ funcName, canonicalProg, verifiedMaxSteps }) {
  const specLayer = computeSpecId({
    pure_spec_ast: { kind: 'xdp_packet_filter', name: funcName, body: canonicalProg },
    spec_sem_id: 'noble-xdp-spec/v1',
  });
  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    types: {
      params: [{ name: 'pkt', type: 'xdp_md_readonly_slice_u8' }],
      ret: 'xdp_verdict_u64',
    },
    ownership: {
      pkt: 'borrow_immutable_bounded',
      stack: 'local_private_le_512b',
    },
    capabilities: ['pkt_read_bounded'],
    sparse_grades: {
      max_stack_bytes: CONSUMER_MAX_STACK_BYTES,
      max_steps: verifiedMaxSteps,
    },
  });
  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    target: 'ebpf-xdp-bpfel',
    calling_conv: CONSUMER_CALLING_CONV,
    max_stack_bytes: CONSUMER_MAX_STACK_BYTES,
    allowed_clobbers: ['r0', 'r1', 'r2', 'r3', 'r4', 'r5'],
  });
  return {
    spec_id: specLayer.spec_id,
    contract_id: contractLayer.contract_id,
    abi_id: abiLayer.abi_id,
    calling_conv: CONSUMER_CALLING_CONV,
    abi_domain_preconditions: CONSUMER_XDP_ABI_DOMAIN_PRECONDITIONS,
    max_steps: verifiedMaxSteps,
    max_stack_bytes: CONSUMER_MAX_STACK_BYTES,
  };
}

function verifyConsumerIdentityAndMintCert({
  kernelSpec,
  candidateIdentity,
  extractedXdpBytes,
  elfOnDiskBlake3,
  leanFuelBound,
  leanElfByteEqual,
  releaseCertIssued,
}) {
  assert(leanElfByteEqual === true, `Missing Lean<->ELF byte equality for ${kernelSpec.key}`);
  const expectedConsumerFuel = consumerFuelFor(kernelSpec.canonicalProg);
  if (!Number.isInteger(leanFuelBound) || leanFuelBound !== expectedConsumerFuel) {
    throw new Error(
      `E_EBPF_CONSUMER_IDENTITY_MISMATCH: Lean-verified fuel bound (${leanFuelBound}) != ` +
        `consumer canonical fuel bound (${expectedConsumerFuel}) for ${kernelSpec.key}`
    );
  }

  const consumerIdentity = deriveConsumerXdpIdentity({
    funcName: kernelSpec.key,
    canonicalProg: kernelSpec.canonicalProg,
    verifiedMaxSteps: leanFuelBound,
  });

  if (
    consumerIdentity.spec_id !== kernelSpec.expected_spec_id ||
    consumerIdentity.contract_id !== kernelSpec.expected_contract_id ||
    consumerIdentity.abi_id !== kernelSpec.expected_abi_id
  ) {
    throw new Error(
      `E_EBPF_CONSUMER_IDENTITY_MISMATCH: consumer-derived identity for ${kernelSpec.key} ` +
        `does not match consumer-pinned expected IDs ` +
        `(spec=${consumerIdentity.spec_id} vs ${kernelSpec.expected_spec_id}, ` +
        `contract=${consumerIdentity.contract_id} vs ${kernelSpec.expected_contract_id}, ` +
        `abi=${consumerIdentity.abi_id} vs ${kernelSpec.expected_abi_id})`
    );
  }

  const extractedBlake3 = blake3Hex(extractedXdpBytes);
  if (
    !candidateIdentity ||
    candidateIdentity.spec_id !== consumerIdentity.spec_id ||
    candidateIdentity.contract_id !== consumerIdentity.contract_id ||
    candidateIdentity.abi_id !== consumerIdentity.abi_id ||
    candidateIdentity.artifact_blake3 !== extractedBlake3 ||
    candidateIdentity.elf_blake3 !== elfOnDiskBlake3
  ) {
    throw new Error(
      `E_EBPF_CONSUMER_IDENTITY_MISMATCH: untrusted producer candidate_identity for ${kernelSpec.key} ` +
        `disagrees with consumer-derived identity / actual read-ELF hashes ` +
        `(producer abi_id=${candidateIdentity?.abi_id}, consumer abi_id=${consumerIdentity.abi_id})`
    );
  }

  if (!releaseCertIssued) {
    return {
      consumerIdentity,
      extractedBlake3,
      elfOnDiskBlake3,
      impl_cert: null,
      impl_cert_blake3: null,
    };
  }

  const certRes = buildImplCert({
    abi_id: consumerIdentity.abi_id,
    artifact_blake3: extractedBlake3,
    core_sem_id: 'noble-ssa-xdp-sem/v1',
    target_sem_id: 'EbpfXdpSem/bpfel-v1',
    checker_id: 'lean-4.35.0+nanoda_bin-8MB+leanchecker-paranoid',
    verification_tier: 'T2_PORTABLE_BYTECODE',
    residual_assumptions: [...CONSUMER_RESIDUAL_ASSUMPTIONS],
    isa_required: ['bpfel', 'ebpf-v3'],
    target: 'ebpf-xdp-bpfel',
    sparse_grades: { max_steps: consumerIdentity.max_steps, max_stack_bytes: CONSUMER_MAX_STACK_BYTES },
  });
  assert(certRes.ok, `Consumer buildImplCert failed for ${kernelSpec.key}: ${JSON.stringify(certRes.diagnostic)}`);
  assert(
    certRes.impl_cert.residual_assumptions.includes('linux_ebpf_verifier_and_jit_outside_lean_tcb') &&
      certRes.impl_cert.residual_assumptions.includes('xdp_md_nowrap_65536_headroom_precondition'),
    `Consumer impl_cert for ${kernelSpec.key} must explicitly bind both T2 JIT and ctx.noWrap 65536-byte headroom residual assumptions`
  );
  return {
    consumerIdentity,
    extractedBlake3,
    elfOnDiskBlake3,
    impl_cert: certRes.impl_cert,
    impl_cert_blake3: certRes.impl_cert_blake3,
  };
}

/* =========================================================================
 * Main Verification Pipeline
 * ========================================================================= */

function main() {
  const { allowUnpinnedSemantics, allowDirtyDiagnostic } = parseCliArgs(process.argv.slice(2));
  const { gitCommit, gitDirty } = checkGitCleanTree({ allowDirtyDiagnostic });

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
        canonicalProg: CANONICAL_XDP_IPV4_UDP_FILTER_PROG,
        expected_spec_id: '277f4b11b4daba3836273de5d2e4129db097d425d5038dd2d61f99390dd81f04',
        expected_contract_id: '2e514a77daef87fd868967c97ac5d3139c3dadf30cbd75b038a12ad9318d5ce9',
        expected_abi_id: 'f90bf38c676ff101a0425f9bdcd398a05aeed88b67bedfc14412e29a5ec932c8',
        fuzzCases: 6000,
        fuzzSeed: 0x2026120300000001n,
      },
      {
        key: 'xdp_resp_syn_guard',
        kind: 'syn',
        nssaRelPath: 'tools/noble-ebpf/kernels/xdp_resp_syn_guard.nssa',
        leanConstName: 'EbpfXdpSem.xdpRespSynGuardBytes',
        leanTheoremName: 'EbpfXdpSem.xdp_resp_syn_guard_verified',
        canonicalProg: CANONICAL_XDP_RESP_SYN_GUARD_PROG,
        expected_spec_id: 'eedae6f7cb13e9c3d97d05e3ce33de10b38ffa89541dbb0b1474d9adebe1e135',
        expected_contract_id: '4484729ee54e2603ff93059f08a3000ac883fa627055770f5b32ab9ba8b11fb3',
        expected_abi_id: '9132ef5f96434185ab982e05b258114dde03246be59d5eba62139f894c1a14f3',
        fuzzCases: 6000,
        fuzzSeed: 0x2026120300000002n,
      },
    ];

    const compiledKernels = {};

    for (const ks of kernelSpecs) {
      const nssaLoaded = loadVerifiedReleaseInput({
        gitCommit,
        relPath: ks.nssaRelPath,
        allowDirtyDiagnostic,
      });
      const nssaBuf = nssaLoaded.buf;
      const nssaSource = nssaBuf.toString('utf8');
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

      // Independent ELF64 section extraction & consumer hash of ACTUAL on-disk ELF buffer
      const elfOnDisk = fs.readFileSync(elfOutPath);
      const elfOnDiskBlake3 = blake3Hex(elfOnDisk);
      assert(
        elfOnDiskBlake3 === compiled.candidate_identity.elf_blake3,
        `E_EBPF_ELF_HASH_MISMATCH: actual read-ELF BLAKE3 (${elfOnDiskBlake3}) != candidate elf_blake3 (${compiled.candidate_identity.elf_blake3}) for ${ks.key}`
      );
      assert(
        elfOnDisk.length === compiled.elfLength,
        `On-disk ELF byte length mismatch for ${ks.key}: read ${elfOnDisk.length}, candidate reported ${compiled.elfLength}`
      );
      // Strict consumer-side relocation-free & CO-RE-free 6-section ELF64 object profile check
      const strictElfProfile = verifyStrictRelocationFreeEbpfObject(elfOnDisk, ks.key);
      const { xdpSection, symbol: xdpSymbol, licenseSection } = strictElfProfile;
      const licenseStr = new TextDecoder().decode(licenseSection.bytes);
      assert(licenseStr === 'GPL\0', `Expected license "GPL\\0", got ${JSON.stringify(licenseStr)}`);
      assert(
        bytesToHex(xdpSection.bytes) === bytesToHex(compiled.bytecode),
        `Extracted ELF xdp section mismatch for ${ks.key}`
      );
      assert(
        xdpSection.bytes.length % 8 === 0,
        `Extracted ELF xdp section length (${xdpSection.bytes.length}) is not 8-byte aligned for ${ks.key}`
      );

      /* -------------------------------------------------------------------
       * 2. Independent LLVM 21.1.8 `llvm-readelf -h -S`, `llvm-readelf -r` & `llvm-objdump`
       * ------------------------------------------------------------------- */
      const readelfRes = runCmd(path.join(PINNED_LLVM_BIN, 'llvm-readelf'), ['-h', '-S', elfOutPath], {
        env: llvmEnv,
      });
      assert(readelfRes.status === 0, `llvm-readelf failed for ${ks.key}:\n${readelfRes.stderr}`);
      assert(/Machine:\s+EM_BPF/.test(readelfRes.stdout), `llvm-readelf missing EM_BPF for ${ks.key}`);
      assert(/Type:\s+REL/.test(readelfRes.stdout), `llvm-readelf missing ET_REL for ${ks.key}`);
      assert(/\bxdp\s+PROGBITS\b.*\bAX\b/.test(readelfRes.stdout), `llvm-readelf missing AX xdp section for ${ks.key}`);
      assert(/\blicense\s+PROGBITS\b.*\bA\b/.test(readelfRes.stdout), `llvm-readelf missing A license section for ${ks.key}`);

      const readelfRelocRes = verifyLlvmReadelfNoRelocations(elfOutPath, ks.key, llvmEnv);

      const objdumpRes = runCmd(
        path.join(PINNED_LLVM_BIN, 'llvm-objdump'),
        ['--triple=bpfel', '-d', '--section=xdp', elfOutPath],
        { env: llvmEnv }
      );
      assert(objdumpRes.status === 0, `llvm-objdump failed for ${ks.key}:\n${objdumpRes.stderr}`);

      // Parse EVERY 8-byte instruction's hex bytes directly from `llvm-objdump --section=xdp`
      // and assert EXACT BYTE-FOR-BYTE EQUALITY against `xdpSection.bytes` (`E_EBPF_OBJDUMP_BYTES_MISMATCH`).
      const objdumpParsed = parseAndVerifyLlvmObjdumpXdpBytes(objdumpRes.stdout, ks.key, xdpSection.bytes);
      const consumerInstrCount = xdpSection.bytes.length / 8;
      assert(
        objdumpParsed.instrCount === consumerInstrCount && objdumpParsed.instrCount === compiled.instrCount,
        `E_EBPF_OBJDUMP_BYTES_MISMATCH: llvm-objdump instruction count mismatch for ${ks.key}: disasm=${objdumpParsed.instrCount}, extracted=${consumerInstrCount}, candidate=${compiled.instrCount}`
      );

      compiledKernels[ks.key] = {
        ...ks,
        nssaBuf,
        nssaSource,
        nssaBlake3: blake3Hex(nssaBuf),
        nssaSourceOrigin: nssaLoaded.sourceOrigin,
        nssaGitBlobVerified: nssaLoaded.gitBlobVerified,
        elfOutPath,
        elfOnDiskBuf: elfOnDisk,
        elfOnDiskLength: elfOnDisk.length,
        elfOnDiskBlake3,
        strictElfProfile,
        xdpSectionIndex: xdpSection.index,
        xdpSymbol,
        compiled,
        extractedXdpBytes: xdpSection.bytes,
        consumerInstrCount,
        readelf_ms: readelfRes.elapsed_ms,
        readelf_reloc_ms: readelfRelocRes.elapsed_ms,
        objdump_ms: objdumpRes.elapsed_ms,
        objdumpStdout: objdumpRes.stdout,
        objdumpBytesHex: objdumpParsed.hex,
        objdump_instr_count: objdumpParsed.instrCount,
        objdump_unknown_count: 0,
      };
      console.log(
        `[PASS] LLVM 21.1.8 EM_BPF ELF64 + strict 6-section reloc-free profile + bpfel --section=xdp byte-exact disassembly (${ks.key}): ` +
          `${objdumpParsed.instrCount} insns (${xdpSection.bytes.length} B), sections=${strictElfProfile.sectionCount}, ` +
          `syms=${strictElfProfile.symtabCount}, xdp shndx=${xdpSection.index}, sym st_shndx=${xdpSymbol.st_shndx}, ` +
          `0 relocs, 0 <unknown>, license="GPL"`
      );
    }

    /* ---------------------------------------------------------------------
     * 3. Pre-Elaboration Source Pin + Pure Lean 4.35 (Immutable Git-Show Snapshot)
     *    + `#print axioms` + `leanexport` + `nanoda_bin` 8 MiB (constant sh)
     *    + `leanchecker-paranoid --fresh --verbose` + Exact Lean↔ELF Byte Equality
     *    + Consumer-Derived & Pinned Identity + Consumer-Only `impl_cert` Minting
     * --------------------------------------------------------------------- */
    const leanLoaded = loadVerifiedReleaseInput({
      gitCommit,
      relPath: LEAN_PROOF_REL_PATH,
      allowDirtyDiagnostic,
    });
    const leanSourceBuf = leanLoaded.buf;
    const { leanSourceBlake3, pinnedMatch: semanticsPinnedMatch } = verifyLeanSemanticsSourcePin(leanSourceBuf, {
      allowUnpinnedSemantics,
    });

    let trustModel = 'pinned-release';
    let releaseCertIssued = true;
    if (!semanticsPinnedMatch || allowUnpinnedSemantics) {
      trustModel = 'unpinned-dev';
      releaseCertIssued = false;
    } else if (gitDirty || allowDirtyDiagnostic) {
      trustModel = 'diagnostic-dirty';
      releaseCertIssued = false;
    }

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

    // Extract exact proved bytecode + fuel bounds directly from Lean 4.35 and audit `#print axioms`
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
        '#eval IO.println s!"LEAN_FUEL xdp_ipv4_udp_port_filter {EbpfXdpSem.fuelFor EbpfXdpSem.xdpIpv4UdpFilterProg}"',
        '#eval IO.println s!"LEAN_FUEL xdp_resp_syn_guard {EbpfXdpSem.fuelFor EbpfXdpSem.xdpRespSynGuardProg}"',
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
    const leanFuelByKernel = {};
    for (const line of inspectRes.stdout.split(/\r?\n/)) {
      const mb = line.match(/^LEAN_BYTES\s+(\S+)\s+([0-9a-f]+)$/);
      if (mb) leanHexByKernel[mb[1]] = mb[2];
      const mf = line.match(/^LEAN_FUEL\s+(\S+)\s+(\d+)$/);
      if (mf) leanFuelByKernel[mf[1]] = Number.parseInt(mf[2], 10);
    }
    for (const ks of kernelSpecs) {
      const leanHex = leanHexByKernel[ks.key];
      const leanFuel = leanFuelByKernel[ks.key];
      assert(leanHex && leanHex.length > 0, `Missing Lean-evaluated bytecode for ${ks.key}`);
      assert(Number.isInteger(leanFuel) && leanFuel > 0, `Missing Lean-evaluated fuelFor for ${ks.key}`);
      const elfHex = bytesToHex(compiledKernels[ks.key].extractedXdpBytes);
      assert(
        leanHex === elfHex,
        `Byte-for-byte ELF<->Lean mismatch for ${ks.key}!\n  Lean: ${leanHex}\n  ELF:  ${elfHex}`
      );
      const objdumpHex = compiledKernels[ks.key].objdumpBytesHex;
      assert(
        leanHex === objdumpHex && objdumpHex === elfHex,
        `E_EBPF_OBJDUMP_BYTES_MISMATCH: byte-for-byte llvm-objdump<->ELF<->Lean mismatch for ${ks.key}!\n  Lean:    ${leanHex}\n  ELF:     ${elfHex}\n  Objdump: ${objdumpHex}`
      );
      compiledKernels[ks.key].lean_elf_byte_for_byte_equal = true;
      compiledKernels[ks.key].llvm_objdump_bytes_equal_elf_and_lean = true;
      compiledKernels[ks.key].leanFuelBound = leanFuel;
      compiledKernels[ks.key].bytecode_hex = elfHex;
      console.log(
        `[PASS] Exact byte-for-byte llvm-objdump == ELF xdp section == Lean-proved bytecode (${ks.key}): ${elfHex.length / 2} B, fuel=${leanFuel}`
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

    // nanoda_bin under strict 8 MiB stack (`ulimit -s 8192`) via constant shell fragment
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
      ['-c', 'ulimit -s 8192 && exec "$1" "$2"', '_', path.join(PINNED_LEAN_BIN, 'nanoda_bin'), nanodaCfgPath],
      { env: leanEnv }
    );
    assert(nanodaRes.status === 0, `nanoda_bin (8 MiB) failed:\n${nanodaRes.stdout}\n${nanodaRes.stderr}`);
    const nanodaDeclarations = parseNanodaCheckedDeclarations(nanodaRes.stdout);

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

    // Derive consumer-owned & pinned `spec_id`/`contract_id`/`abi_id`, verify producer candidate
    // identity agrees even when bytecode matches, and ONLY in pinned clean release mode mint
    // verified T2_PORTABLE_BYTECODE `impl_cert` EXCLUSIVELY in this consumer verifier.
    for (const ks of kernelSpecs) {
      const k = compiledKernels[ks.key];
      const verified = verifyConsumerIdentityAndMintCert({
        kernelSpec: ks,
        candidateIdentity: k.compiled.candidate_identity,
        extractedXdpBytes: k.extractedXdpBytes,
        elfOnDiskBlake3: k.elfOnDiskBlake3,
        leanFuelBound: k.leanFuelBound,
        leanElfByteEqual: k.lean_elf_byte_for_byte_equal,
        releaseCertIssued,
      });
      k.consumerIdentity = verified.consumerIdentity;
      k.extractedBlake3 = verified.extractedBlake3;
      k.impl_cert = verified.impl_cert;
      k.impl_cert_blake3 = verified.impl_cert_blake3;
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
        const expected = evalXdpProg(ks.canonicalProg, pkt);
        const vmRes = execEbpfBytes(k.extractedXdpBytes, pkt, k.consumerIdentity.max_steps);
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
        proved_fuel_bound: k.consumerIdentity.max_steps,
        max_observed_stack_bytes: maxObservedStackDepth,
        elapsed_ms,
      };
      console.log(
        `[PASS] Differential fuzz (${ks.key}): ${packets.length} packets ` +
          `(DROP=${verdictCounts.drop}, PASS=${verdictCounts.pass}, 0 mismatches, 0 OOB, ` +
          `max_steps=${maxObservedSteps}/${k.consumerIdentity.max_steps}, ${elapsed_ms} ms)`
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
      const objRes = runCmd(
        path.join(PINNED_LLVM_BIN, 'llvm-objdump'),
        ['--triple=bpfel', '-d', '--section=xdp', tamperedElfPath],
        { env: llvmEnv }
      );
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
        abi_id: k.consumerIdentity.abi_id,
        artifact_blake3: k.extractedBlake3,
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

    // NC-10: Mutating untrusted `candidate_identity.{abi_id,spec_id,contract_id}` (or consumer pin)
    // while keeping valid Lean-matching bytecode is REJECTED BEFORE `impl_cert` issuance (`E_EBPF_CONSUMER_IDENTITY_MISMATCH`)
    {
      const ks = kernelSpecs[0];
      const k = compiledKernels[ks.key];
      const tamperedAbiId = '0'.repeat(64);
      const tamperedSpecId = '1'.repeat(64);
      const tamperedContractId = '2'.repeat(64);
      const omittedNoWrapAbiId = computeAbiId({
        contract_id: k.consumerIdentity.contract_id,
        target: 'ebpf-xdp-bpfel',
        calling_conv: 'linux-ebpf-xdp-r1-ctx',
        max_stack_bytes: CONSUMER_MAX_STACK_BYTES,
        allowed_clobbers: ['r0', 'r1', 'r2', 'r3', 'r4', 'r5'],
      }).abi_id;

      const mutationCases = [
        {
          label: 'mutated_candidate_abi_id',
          kernelSpec: ks,
          candidateIdentity: { ...k.compiled.candidate_identity, abi_id: tamperedAbiId },
        },
        {
          label: 'producer_omitted_nowrap64k_calling_conv',
          kernelSpec: ks,
          candidateIdentity: { ...k.compiled.candidate_identity, abi_id: omittedNoWrapAbiId },
        },
        {
          label: 'mutated_candidate_spec_id',
          kernelSpec: ks,
          candidateIdentity: { ...k.compiled.candidate_identity, spec_id: tamperedSpecId },
        },
        {
          label: 'mutated_candidate_contract_id',
          kernelSpec: ks,
          candidateIdentity: { ...k.compiled.candidate_identity, contract_id: tamperedContractId },
        },
        {
          label: 'mutated_consumer_expected_abi_pin',
          kernelSpec: { ...ks, expected_abi_id: tamperedAbiId },
          candidateIdentity: k.compiled.candidate_identity,
        },
      ];

      for (const mc of mutationCases) {
        let threw = null;
        let issuedCert = null;
        try {
          const res = verifyConsumerIdentityAndMintCert({
            kernelSpec: mc.kernelSpec,
            candidateIdentity: mc.candidateIdentity,
            extractedXdpBytes: k.extractedXdpBytes,
            elfOnDiskBlake3: k.elfOnDiskBlake3,
            leanFuelBound: k.leanFuelBound,
            leanElfByteEqual: true,
            releaseCertIssued: true,
          });
          issuedCert = res.impl_cert;
        } catch (err) {
          threw = err;
        }
        assert(
          issuedCert === null && threw && threw.message.includes('E_EBPF_CONSUMER_IDENTITY_MISMATCH'),
          `Expected E_EBPF_CONSUMER_IDENTITY_MISMATCH before cert issuance for ${mc.label}, got: ${threw?.message || 'no error'}`
        );
      }
      negativeControls.push({
        name: 'mutated_candidate_identity_rejected_before_cert',
        diagnostic_code: 'E_EBPF_CONSUMER_IDENTITY_MISMATCH',
        cases_checked: mutationCases.map((c) => c.label),
        bytecode_matched_lean: true,
        cert_issued: false,
        caught: true,
      });
    }

    // NC-11: Tampered `EbpfXdpSem.lean` buffer digest is REJECTED BEFORE Lean elaboration (`E_EBPF_SEMANTICS_PIN_MISMATCH`)
    {
      const tamperedLeanBuf = Buffer.concat([leanSourceBuf, Buffer.from('\n-- tampered-ebpf-sem\n', 'utf8')]);
      let threw = null;
      try {
        verifyLeanSemanticsSourcePin(tamperedLeanBuf, { allowUnpinnedSemantics: false });
      } catch (err) {
        threw = err;
      }
      assert(
        threw && threw.message.includes('E_EBPF_SEMANTICS_PIN_MISMATCH'),
        `Expected E_EBPF_SEMANTICS_PIN_MISMATCH for tampered EbpfXdpSem.lean buffer, got: ${threw?.message || 'no error'}`
      );
      negativeControls.push({
        name: 'tampered_lean_semantics_source_rejected_pre_elaboration',
        diagnostic_code: 'E_EBPF_SEMANTICS_PIN_MISMATCH',
        pinned_blake3: PINNED_EBPF_XDP_SEM_BLAKE3,
        tampered_blake3: blake3Hex(tamperedLeanBuf),
        caught: true,
      });
    }

    // NC-12: Dead/unused out-of-range shift and mask literals rejected at parse time (`E_EBPF_INVALID_SHIFT_OR_MASK`)
    {
      const shiftMaskCases = [
        {
          label: 'dead_out_of_range_shift_99',
          src: `
            fn xdp_dead_shift_99(pkt: xdp_md) -> xdp_verdict {
              pkt.guard_len 16, on_short xdp_pass
              %x = pkt.load_be.u8 14
              %unused = u64.rsh %x, 99
              ret xdp_pass
            }
          `,
        },
        {
          label: 'dead_shift_boundary_64',
          src: `
            fn xdp_dead_shift_64(pkt: xdp_md) -> xdp_verdict {
              pkt.guard_len 16, on_short xdp_pass
              %x = pkt.load_be.u8 14
              %unused = u64.rsh %x, 64
              ret xdp_pass
            }
          `,
        },
        {
          label: 'dead_negative_shift',
          src: `
            fn xdp_dead_neg_shift(pkt: xdp_md) -> xdp_verdict {
              pkt.guard_len 16, on_short xdp_pass
              %x = pkt.load_be.u8 14
              %unused = u64.rsh %x, -1
              ret xdp_pass
            }
          `,
        },
        {
          label: 'dead_out_of_range_mask_0x80000000',
          src: `
            fn xdp_dead_bad_mask(pkt: xdp_md) -> xdp_verdict {
              pkt.guard_len 16, on_short xdp_pass
              %x = pkt.load_be.u8 14
              %unused = u64.and %x, 0x80000000
              ret xdp_pass
            }
          `,
        },
        {
          label: 'dead_negative_mask',
          src: `
            fn xdp_dead_neg_mask(pkt: xdp_md) -> xdp_verdict {
              pkt.guard_len 16, on_short xdp_pass
              %x = pkt.load_be.u8 14
              %unused = u64.and %x, -1
              ret xdp_pass
            }
          `,
        },
      ];
      for (const c of shiftMaskCases) {
        let threw = null;
        try {
          compileNssaXdpSource(c.src);
        } catch (err) {
          threw = err;
        }
        assert(
          threw && threw.message.includes('E_EBPF_INVALID_SHIFT_OR_MASK'),
          `Expected E_EBPF_INVALID_SHIFT_OR_MASK for ${c.label}, got: ${threw?.message || 'no error'}`
        );
      }
      negativeControls.push({
        name: 'dead_out_of_range_shift_and_mask_rejected',
        diagnostic_code: 'E_EBPF_INVALID_SHIFT_OR_MASK',
        cases_checked: shiftMaskCases.map((c) => c.label),
        caught: true,
      });
    }

    // NC-13: Source mismatch against immutable `git show` or dirty/moved-HEAD pre-receipt post-check
    // refuses canonical release issuance (`E_EBPF_PROVENANCE_MISMATCH`)
    {
      const k = compiledKernels.xdp_ipv4_udp_port_filter;
      const provenanceCases = [
        {
          label: 'nssa_worktree_mismatch_vs_git_show',
          fn: () =>
            loadVerifiedReleaseInput({
              gitCommit,
              relPath: k.nssaRelPath,
              allowDirtyDiagnostic: false,
              readGitBlobFn: () => k.nssaBuf,
              readWorktreeFn: () => Buffer.concat([k.nssaBuf, Buffer.from('\n// toctou-comment-edit\n', 'utf8')]),
            }),
        },
        {
          label: 'lean_worktree_mismatch_vs_git_show',
          fn: () =>
            loadVerifiedReleaseInput({
              gitCommit,
              relPath: LEAN_PROOF_REL_PATH,
              allowDirtyDiagnostic: false,
              readGitBlobFn: () => leanSourceBuf,
              readWorktreeFn: () => Buffer.concat([leanSourceBuf, Buffer.from('\n-- toctou-comment-edit\n', 'utf8')]),
            }),
        },
        {
          label: 'missing_git_commit_blob',
          fn: () =>
            readImmutableGitBlob(gitCommit, 'tools/noble-ebpf/kernels/__nonexistent_toctou_probe__.nssa'),
        },
        {
          label: 'dirty_post_check_before_receipt',
          fn: () =>
            reverifyGitCleanTreeBeforeReceipt({
              expectedGitCommit: gitCommit,
              allowDirtyDiagnostic: false,
              checkGitFn: () => ({ gitCommit, gitDirty: true }),
            }),
        },
        {
          label: 'moved_head_post_check_before_receipt',
          fn: () =>
            reverifyGitCleanTreeBeforeReceipt({
              expectedGitCommit: gitCommit,
              allowDirtyDiagnostic: false,
              checkGitFn: () => ({ gitCommit: '0'.repeat(40), gitDirty: false }),
            }),
        },
      ];

      for (const pc of provenanceCases) {
        let threw = null;
        try {
          pc.fn();
        } catch (err) {
          threw = err;
        }
        assert(
          threw && threw.message.includes('E_EBPF_PROVENANCE_MISMATCH'),
          `Expected E_EBPF_PROVENANCE_MISMATCH for ${pc.label}, got: ${threw?.message || 'no error'}`
        );
      }
      negativeControls.push({
        name: 'provenance_git_show_mismatch_or_dirty_post_check_rejected',
        diagnostic_code: 'E_EBPF_PROVENANCE_MISMATCH',
        cases_checked: provenanceCases.map((c) => c.label),
        caught: true,
      });
    }

    // NC-14: Crafted ELF64 with duplicate `xdp` (or `license`) sections rejected (`E_EBPF_AMBIGUOUS_SECTION`),
    // mismatched symbol `st_shndx` (or `st_value`/`st_size`) rejected (`E_EBPF_SYMBOL_SECTION_MISMATCH`),
    // non-AX `xdp` flags rejected (`E_EBPF_INVALID_SECTION_ATTRS`), and mutated `llvm-objdump` bytes
    // rejected (`E_EBPF_OBJDUMP_BYTES_MISMATCH`).
    {
      const k = compiledKernels.xdp_ipv4_udp_port_filter;
      const baseElf = k.elfOnDiskBuf;
      const baseDv = new DataView(baseElf.buffer, baseElf.byteOffset, baseElf.byteLength);
      const eShoff = Number(baseDv.getBigUint64(40, true));
      const eShentsize = baseDv.getUint16(58, true);
      const eShnum = baseDv.getUint16(60, true);

      // (a1) Craft ELF64 with TWO `xdp` sections by appending a duplicate `xdp` section header and bumping e_shnum
      const dupXdpElf = new Uint8Array(baseElf.length + eShentsize);
      dupXdpElf.set(baseElf, 0);
      const xdpHdrStart = eShoff + k.xdpSectionIndex * eShentsize;
      dupXdpElf.set(baseElf.subarray(xdpHdrStart, xdpHdrStart + eShentsize), eShoff + eShnum * eShentsize);
      new DataView(dupXdpElf.buffer).setUint16(60, eShnum + 1, true);

      // (a2) Craft ELF64 with TWO `license` sections
      const dupLicElf = new Uint8Array(baseElf.length + eShentsize);
      dupLicElf.set(baseElf, 0);
      const licHdrStart = eShoff + 2 * eShentsize;
      dupLicElf.set(baseElf.subarray(licHdrStart, licHdrStart + eShentsize), eShoff + eShnum * eShentsize);
      new DataView(dupLicElf.buffer).setUint16(60, eShnum + 1, true);

      // (b1) Craft ELF64 where `<ks.key>`'s `st_shndx` points to section 2 (`license`) instead of section 1 (`xdp`)
      const badSymShndxElf = new Uint8Array(baseElf);
      const badSymDv = new DataView(badSymShndxElf.buffer);
      const symtabHdrStart = eShoff + k.xdpSymbol.symtab_section_index * eShentsize;
      const symtabOff = Number(badSymDv.getBigUint64(symtabHdrStart + 24, true));
      const symEntryOff = symtabOff + k.xdpSymbol.sym_index * 24;
      badSymDv.setUint16(symEntryOff + 6, 2, true); // st_shndx = 2 (license != xdp)

      // (b2) Craft ELF64 where `<ks.key>`'s `st_size` does not match `xdp` section byte length
      const badSymSizeElf = new Uint8Array(baseElf);
      new DataView(badSymSizeElf.buffer).setBigUint64(symEntryOff + 16, BigInt(k.extractedXdpBytes.length - 8), true);

      // (b3) Craft ELF64 where `xdp` section lacks SHF_EXECINSTR (flags = 0x2 instead of 0x6)
      const badXdpFlagsElf = new Uint8Array(baseElf);
      new DataView(badXdpFlagsElf.buffer).setBigUint64(xdpHdrStart + 8, 0x2n, true);

      // (c) Mutate a single hex byte in `llvm-objdump` disassembly output
      const mutatedObjdump = k.objdumpStdout.replace(
        /(\s+0:\s+)([0-9a-f]{2})/,
        (_, pfx, b0) => `${pfx}${b0 === '61' ? '62' : '61'}`
      );
      assert(mutatedObjdump !== k.objdumpStdout, 'NC-14 failed to mutate llvm-objdump first byte');

      const elfBindingCases = [
        {
          label: 'duplicate_xdp_section_extractElf64Section',
          expectedCode: 'E_EBPF_AMBIGUOUS_SECTION',
          fn: () => extractElf64Section(dupXdpElf, 'xdp'),
        },
        {
          label: 'duplicate_xdp_section_verifyBinding',
          expectedCode: 'E_EBPF_AMBIGUOUS_SECTION',
          fn: () => verifyElf64XdpSectionAndSymbol(dupXdpElf, k.key),
        },
        {
          label: 'duplicate_license_section',
          expectedCode: 'E_EBPF_AMBIGUOUS_SECTION',
          fn: () => extractUniqueElf64Section(dupLicElf, 'license'),
        },
        {
          label: 'symbol_st_shndx_points_to_wrong_section',
          expectedCode: 'E_EBPF_SYMBOL_SECTION_MISMATCH',
          fn: () => verifyElf64XdpSectionAndSymbol(badSymShndxElf, k.key),
        },
        {
          label: 'symbol_st_size_mismatch',
          expectedCode: 'E_EBPF_SYMBOL_SECTION_MISMATCH',
          fn: () => verifyElf64XdpSectionAndSymbol(badSymSizeElf, k.key),
        },
        {
          label: 'xdp_missing_shf_execinstr',
          expectedCode: 'E_EBPF_INVALID_SECTION_ATTRS',
          fn: () => extractUniqueElf64Section(badXdpFlagsElf, 'xdp'),
        },
        {
          label: 'objdump_disassembled_byte_mismatch',
          expectedCode: 'E_EBPF_OBJDUMP_BYTES_MISMATCH',
          fn: () => parseAndVerifyLlvmObjdumpXdpBytes(mutatedObjdump, k.key, k.extractedXdpBytes),
        },
      ];

      for (const ec of elfBindingCases) {
        let threw = null;
        try {
          ec.fn();
        } catch (err) {
          threw = err;
        }
        assert(
          threw && threw.message.includes(ec.expectedCode),
          `Expected ${ec.expectedCode} for ${ec.label}, got: ${threw?.message || 'no error'}`
        );
      }

      negativeControls.push({
        name: 'ambiguous_elf_section_symbol_binding_and_objdump_bytes_rejected',
        diagnostic_codes: [
          'E_EBPF_AMBIGUOUS_SECTION',
          'E_EBPF_SYMBOL_SECTION_MISMATCH',
          'E_EBPF_INVALID_SECTION_ATTRS',
          'E_EBPF_OBJDUMP_BYTES_MISMATCH',
        ],
        cases_checked: elfBindingCases.map((c) => c.label),
        caught: true,
      });
    }

    // NC-15: `nanoda_bin` reporting 0 checked declarations (empty export) is REJECTED (`E_EBPF_NANODA_ZERO_DECLS`)
    {
      const nanodaZeroCases = [
        {
          label: 'nanoda_zero_declarations',
          expectedCode: 'E_EBPF_NANODA_ZERO_DECLS',
          stdout: 'Checked 0 declarations with no errors',
        },
        {
          label: 'nanoda_missing_sentinel',
          expectedCode: 'E_EBPF_NANODA_MISSING_SENTINEL',
          stdout: 'nanoda completed without checked declaration sentinel',
        },
      ];
      for (const nc of nanodaZeroCases) {
        let threw = null;
        try {
          parseNanodaCheckedDeclarations(nc.stdout);
        } catch (err) {
          threw = err;
        }
        assert(
          threw && threw.message.includes(nc.expectedCode),
          `Expected ${nc.expectedCode} for ${nc.label}, got: ${threw?.message || 'no error'}`
        );
      }
      negativeControls.push({
        name: 'nanoda_zero_checked_declarations_rejected',
        diagnostic_code: 'E_EBPF_NANODA_ZERO_DECLS',
        cases_checked: nanodaZeroCases.map((c) => c.label),
        caught: true,
      });
    }

    // NC-16: Strict relocation-free & CO-RE-free ELF64 object profile fail-closed controls:
    //   - Appended `SHT_REL` (`.rel.xdp`) / `SHT_RELA` (`.rela.xdp`) section rejected
    //     (`E_EBPF_RELOCATION_SECTION_FORBIDDEN`) AND caught by `llvm-readelf -r` (`E_EBPF_LLVM_RELOCATIONS_PRESENT`),
    //   - Appended `.BTF.ext` / `.BTF` / `.maps` (`SHT_PROGBITS`) section rejected (`E_EBPF_FORBIDDEN_ELF_SECTION`),
    //   - Extra `SHN_UNDEF` external symbol or extra defined symbol in `.symtab` rejected (`E_EBPF_FORBIDDEN_SYMBOL`),
    //   - Non-zero `e_phnum` rejected (`E_EBPF_INVALID_ELF`).
    {
      const k = compiledKernels.xdp_ipv4_udp_port_filter;
      const baseElf = k.elfOnDiskBuf;
      const alignUp8 = (n) => (n + 7) & ~7;
      const enc = new TextEncoder();

      function appendElf64Section(
        srcElf,
        { name, type, flags = 0n, link = 0, info = 0, addralign = 8n, entsize = 0n, payload = new Uint8Array(0) }
      ) {
        const srcDv = new DataView(srcElf.buffer, srcElf.byteOffset, srcElf.byteLength);
        const eShoff = Number(srcDv.getBigUint64(40, true));
        const eShentsize = srcDv.getUint16(58, true);
        const eShnum = srcDv.getUint16(60, true);
        const eShstrndx = srcDv.getUint16(62, true);

        const shstrHdrOff = eShoff + eShstrndx * eShentsize;
        const oldShstrOff = Number(srcDv.getBigUint64(shstrHdrOff + 24, true));
        const oldShstrSize = Number(srcDv.getBigUint64(shstrHdrOff + 32, true));
        const oldShstr = srcElf.subarray(oldShstrOff, oldShstrOff + oldShstrSize);
        const nameBytes = enc.encode(`${name}\0`);
        const newNameOff = oldShstr.length;
        const newShstr = new Uint8Array(oldShstr.length + nameBytes.length);
        newShstr.set(oldShstr, 0);
        newShstr.set(nameBytes, oldShstr.length);

        const payloadOff = alignUp8(eShoff);
        const newShstrOff = alignUp8(payloadOff + payload.length);
        const newShoff = alignUp8(newShstrOff + newShstr.length);
        const newShnum = eShnum + 1;
        const out = new Uint8Array(newShoff + newShnum * eShentsize);
        const outDv = new DataView(out.buffer);

        out.set(srcElf.subarray(0, eShoff), 0);
        out.set(payload, payloadOff);
        out.set(newShstr, newShstrOff);
        out.set(srcElf.subarray(eShoff, eShoff + eShnum * eShentsize), newShoff);

        // Update .shstrtab sh_offset/sh_size
        const outShstrHdr = newShoff + eShstrndx * eShentsize;
        outDv.setBigUint64(outShstrHdr + 24, BigInt(newShstrOff), true);
        outDv.setBigUint64(outShstrHdr + 32, BigInt(newShstr.length), true);

        // Append new section header at index eShnum
        const newHdr = newShoff + eShnum * eShentsize;
        outDv.setUint32(newHdr + 0, newNameOff, true);
        outDv.setUint32(newHdr + 4, type, true);
        outDv.setBigUint64(newHdr + 8, BigInt(flags), true);
        outDv.setBigUint64(newHdr + 16, 0n, true);
        outDv.setBigUint64(newHdr + 24, BigInt(payloadOff), true);
        outDv.setBigUint64(newHdr + 32, BigInt(payload.length), true);
        outDv.setUint32(newHdr + 40, link, true);
        outDv.setUint32(newHdr + 44, info, true);
        outDv.setBigUint64(newHdr + 48, BigInt(addralign), true);
        outDv.setBigUint64(newHdr + 56, BigInt(entsize), true);

        // Update ELF64 header e_shoff & e_shnum
        outDv.setBigUint64(40, BigInt(newShoff), true);
        outDv.setUint16(60, newShnum, true);
        return out;
      }

      function appendElf64Symbol(srcElf, { name, bind, type, other = 0, shndx, value = 0n, size = 0n }) {
        const srcDv = new DataView(srcElf.buffer, srcElf.byteOffset, srcElf.byteLength);
        const eShoff = Number(srcDv.getBigUint64(40, true));
        const eShentsize = srcDv.getUint16(58, true);
        const eShnum = srcDv.getUint16(60, true);
        const symtabIdx = k.xdpSymbol.symtab_section_index;
        const strtabIdx = k.xdpSymbol.strtab_section_index;

        const symtabHdrOff = eShoff + symtabIdx * eShentsize;
        const strtabHdrOff = eShoff + strtabIdx * eShentsize;
        const oldSymtabOff = Number(srcDv.getBigUint64(symtabHdrOff + 24, true));
        const oldSymtabSize = Number(srcDv.getBigUint64(symtabHdrOff + 32, true));
        const oldStrtabOff = Number(srcDv.getBigUint64(strtabHdrOff + 24, true));
        const oldStrtabSize = Number(srcDv.getBigUint64(strtabHdrOff + 32, true));

        const oldSymtab = srcElf.subarray(oldSymtabOff, oldSymtabOff + oldSymtabSize);
        const oldStrtab = srcElf.subarray(oldStrtabOff, oldStrtabOff + oldStrtabSize);
        const nameBytes = enc.encode(`${name}\0`);
        const newNameOff = oldStrtab.length;
        const newStrtab = new Uint8Array(oldStrtab.length + nameBytes.length);
        newStrtab.set(oldStrtab, 0);
        newStrtab.set(nameBytes, oldStrtab.length);

        const newSymtab = new Uint8Array(oldSymtab.length + 24);
        newSymtab.set(oldSymtab, 0);
        const symDv = new DataView(newSymtab.buffer);
        const entryOff = oldSymtab.length;
        symDv.setUint32(entryOff + 0, newNameOff, true);
        newSymtab[entryOff + 4] = ((bind & 0x0f) << 4) | (type & 0x0f);
        newSymtab[entryOff + 5] = other;
        symDv.setUint16(entryOff + 6, shndx, true);
        symDv.setBigUint64(entryOff + 8, BigInt(value), true);
        symDv.setBigUint64(entryOff + 16, BigInt(size), true);

        const newSymtabOff = alignUp8(eShoff);
        const newStrtabOff = alignUp8(newSymtabOff + newSymtab.length);
        const newShoff = alignUp8(newStrtabOff + newStrtab.length);
        const out = new Uint8Array(newShoff + eShnum * eShentsize);
        const outDv = new DataView(out.buffer);

        out.set(srcElf.subarray(0, eShoff), 0);
        out.set(newSymtab, newSymtabOff);
        out.set(newStrtab, newStrtabOff);
        out.set(srcElf.subarray(eShoff, eShoff + eShnum * eShentsize), newShoff);

        outDv.setBigUint64(newShoff + symtabIdx * eShentsize + 24, BigInt(newSymtabOff), true);
        outDv.setBigUint64(newShoff + symtabIdx * eShentsize + 32, BigInt(newSymtab.length), true);
        outDv.setBigUint64(newShoff + strtabIdx * eShentsize + 24, BigInt(newStrtabOff), true);
        outDv.setBigUint64(newShoff + strtabIdx * eShentsize + 32, BigInt(newStrtab.length), true);
        outDv.setBigUint64(40, BigInt(newShoff), true);
        return out;
      }

      // (1) Appended SHT_REL (9) `.rel.xdp` section with real 16-byte Elf64_Rel entry
      const relPayload = new Uint8Array(16);
      const relDv = new DataView(relPayload.buffer);
      relDv.setBigUint64(0, 0n, true);               // r_offset = 0
      relDv.setBigUint64(8, (1n << 32n) | 1n, true); // r_info = (sym=1, type=R_BPF_64_64)
      const relXdpElf = appendElf64Section(baseElf, {
        name: '.rel.xdp',
        type: 9, // SHT_REL
        flags: 0n,
        link: k.xdpSymbol.symtab_section_index,
        info: k.xdpSectionIndex,
        addralign: 8n,
        entsize: 16n,
        payload: relPayload,
      });
      const relXdpElfPath = path.join(tmpDir, 'nc16_rel_xdp.o');
      fs.writeFileSync(relXdpElfPath, relXdpElf);

      // (2) Appended SHT_RELA (4) `.rela.xdp` section
      const relaPayload = new Uint8Array(24);
      const relaXdpElf = appendElf64Section(baseElf, {
        name: '.rela.xdp',
        type: 4, // SHT_RELA
        flags: 0n,
        link: k.xdpSymbol.symtab_section_index,
        info: k.xdpSectionIndex,
        addralign: 8n,
        entsize: 24n,
        payload: relaPayload,
      });

      // (3) Appended `.BTF.ext` (`SHT_PROGBITS = 1`) section (CO-RE relocation table carrier)
      const btfExtElf = appendElf64Section(baseElf, {
        name: '.BTF.ext',
        type: 1, // SHT_PROGBITS
        flags: 0n,
        addralign: 4n,
        payload: new Uint8Array(16),
      });

      // (4) Appended `.BTF` and `.maps` (`SHT_PROGBITS = 1`) sections
      const btfElf = appendElf64Section(baseElf, {
        name: '.BTF',
        type: 1,
        flags: 0n,
        addralign: 4n,
        payload: new Uint8Array(16),
      });
      const mapsElf = appendElf64Section(baseElf, {
        name: '.maps',
        type: 1,
        flags: 0x3n, // SHF_WRITE | SHF_ALLOC
        addralign: 8n,
        payload: new Uint8Array(16),
      });

      // (5) Extra `SHN_UNDEF` external symbol in `.symtab`
      const undefSymElf = appendElf64Symbol(baseElf, {
        name: 'bpf_map_lookup_elem',
        bind: 1, // STB_GLOBAL
        type: 0, // STT_NOTYPE
        shndx: 0, // SHN_UNDEF
      });

      // (6) Extra defined symbol (`_license` STT_OBJECT) in `.symtab`
      const extraDefinedSymElf = appendElf64Symbol(baseElf, {
        name: '_license',
        bind: 1, // STB_GLOBAL
        type: 1, // STT_OBJECT
        shndx: 2, // license section
        value: 0n,
        size: 4n,
      });

      // (7) Non-zero `e_phnum`
      const nonZeroPhnumElf = new Uint8Array(baseElf);
      new DataView(nonZeroPhnumElf.buffer).setUint16(56, 1, true);

      const relocFreeCases = [
        {
          label: 'appended_sht_rel_section',
          expectedCode: 'E_EBPF_RELOCATION_SECTION_FORBIDDEN',
          fn: () => verifyStrictRelocationFreeEbpfObject(relXdpElf, k.key),
        },
        {
          label: 'llvm_readelf_r_rejects_rel_xdp',
          expectedCode: 'E_EBPF_LLVM_RELOCATIONS_PRESENT',
          fn: () => verifyLlvmReadelfNoRelocations(relXdpElfPath, k.key, llvmEnv),
        },
        {
          label: 'appended_sht_rela_section',
          expectedCode: 'E_EBPF_RELOCATION_SECTION_FORBIDDEN',
          fn: () => verifyStrictRelocationFreeEbpfObject(relaXdpElf, k.key),
        },
        {
          label: 'appended_btf_ext_section',
          expectedCode: 'E_EBPF_FORBIDDEN_ELF_SECTION',
          fn: () => verifyStrictRelocationFreeEbpfObject(btfExtElf, k.key),
        },
        {
          label: 'appended_btf_section',
          expectedCode: 'E_EBPF_FORBIDDEN_ELF_SECTION',
          fn: () => verifyStrictRelocationFreeEbpfObject(btfElf, k.key),
        },
        {
          label: 'appended_maps_section',
          expectedCode: 'E_EBPF_FORBIDDEN_ELF_SECTION',
          fn: () => verifyStrictRelocationFreeEbpfObject(mapsElf, k.key),
        },
        {
          label: 'extra_shn_undef_external_symbol',
          expectedCode: 'E_EBPF_FORBIDDEN_SYMBOL',
          fn: () => verifyStrictRelocationFreeEbpfObject(undefSymElf, k.key),
        },
        {
          label: 'extra_defined_object_symbol',
          expectedCode: 'E_EBPF_FORBIDDEN_SYMBOL',
          fn: () => verifyStrictRelocationFreeEbpfObject(extraDefinedSymElf, k.key),
        },
        {
          label: 'nonzero_e_phnum',
          expectedCode: 'E_EBPF_INVALID_ELF',
          fn: () => verifyStrictRelocationFreeEbpfObject(nonZeroPhnumElf, k.key),
        },
      ];

      for (const rc of relocFreeCases) {
        let threw = null;
        try {
          rc.fn();
        } catch (err) {
          threw = err;
        }
        assert(
          threw && threw.message.includes(rc.expectedCode),
          `Expected ${rc.expectedCode} for ${rc.label}, got: ${threw?.message || 'no error'}`
        );
      }

      negativeControls.push({
        name: 'relocation_and_core_sections_or_extra_symbols_rejected',
        diagnostic_codes: [
          'E_EBPF_RELOCATION_SECTION_FORBIDDEN',
          'E_EBPF_LLVM_RELOCATIONS_PRESENT',
          'E_EBPF_FORBIDDEN_ELF_SECTION',
          'E_EBPF_FORBIDDEN_SYMBOL',
          'E_EBPF_INVALID_ELF',
        ],
        cases_checked: relocFreeCases.map((c) => c.label),
        caught: true,
      });
    }

    console.log(`[PASS] Fail-closed negative controls: ${negativeControls.length}/${negativeControls.length} caught`);

    /* ---------------------------------------------------------------------
     * 6. Emit Clean Verification Receipt (Canonical Release Mode Only)
     * --------------------------------------------------------------------- */
    const receipt = {
      milestone: 'NSSA-EBPF-1',
      title: 'Verified T2_PORTABLE_BYTECODE Linux XDP eBPF Target (`bpfel` + `EM_BPF` ELF64)',
      timestamp_utc: new Date().toISOString(),
      host: os.hostname(),
      git_commit: gitCommit,
      git_dirty: gitDirty,
      git_replace_objects_disabled: true,
      provenance_source_mode: releaseCertIssued
        ? 'git_show_immutable_commit_plus_pre_post_clean_check'
        : 'working_tree_diagnostic',
      pre_receipt_git_reverified: false,
      status: 'PASS',
      trust_model: trustModel,
      release_cert_issued: releaseCertIssued,
      verification_tier: 'T2_PORTABLE_BYTECODE',
      certificate_ownership: 'consumer_verifier_only',
      identity_derivation: 'consumer_derived_and_pinned',
      residual_assumptions: [...CONSUMER_RESIDUAL_ASSUMPTIONS],
      target_fabric: 'ebpf-xdp-bpfel',
      calling_convention: CONSUMER_CALLING_CONV,
      abi_domain_preconditions: CONSUMER_XDP_ABI_DOMAIN_PRECONDITIONS,
      isa_required: ['bpfel', 'ebpf-v3'],
      max_stack_bytes: CONSUMER_MAX_STACK_BYTES,
      relocation_free_object_profile_verified: true,
      llvm_readelf_no_relocations_verified: true,
      llvm_objdump_verified: true,
      llvm_version: '21.1.8',
      unprivileged_bpf_note:
        'Host has kernel.unprivileged_bpf_disabled=2; EM_BPF ELF64 objects validated via strict 6-section relocation-free/CO-RE-free object profile + LLVM 21.1.8 llvm-readelf (-h -S and -r) + llvm-objdump --triple=bpfel -d --section=xdp (exact byte-for-byte equality) + direct bytecode execution without privileged bpf() syscalls.',
      kernels: Object.fromEntries(
        kernelSpecs.map((ks) => {
          const k = compiledKernels[ks.key];
          return [
            ks.key,
            {
              nssa_source_path: ks.nssaRelPath,
              nssa_source_origin: k.nssaSourceOrigin,
              nssa_source_git_verified: k.nssaGitBlobVerified,
              nssa_source_blake3: k.nssaBlake3,
              elf_machine: 'EM_BPF (247)',
              elf_type: 'ET_REL',
              elf_section: 'xdp',
              elf_section_index: k.xdpSectionIndex,
              elf_section_count: k.strictElfProfile.sectionCount,
              elf_symtab_count: k.strictElfProfile.symtabCount,
              elf_symbol_bound_to_section: true,
              relocation_free_object_profile_verified: k.strictElfProfile.relocationFreeObjectProfileVerified,
              elf_license: 'GPL',
              elf_bytes: k.elfOnDiskLength,
              elf_blake3: k.elfOnDiskBlake3,
              instr_count: k.consumerInstrCount,
              bytecode_bytes: k.extractedXdpBytes.length,
              bytecode_blake3: k.extractedBlake3,
              artifact_blake3: k.extractedBlake3,
              fuel_bound: k.consumerIdentity.max_steps,
              max_stack_bytes: CONSUMER_MAX_STACK_BYTES,
              llvm_readelf_verified: true,
              llvm_readelf_ms: k.readelf_ms,
              llvm_readelf_no_relocations_verified: true,
              llvm_readelf_reloc_ms: k.readelf_reloc_ms,
              llvm_objdump_verified: true,
              llvm_objdump_section: 'xdp',
              llvm_objdump_bytes_equal_elf_and_lean: k.llvm_objdump_bytes_equal_elf_and_lean,
              llvm_objdump_ms: k.objdump_ms,
              llvm_objdump_instr_count: k.objdump_instr_count,
              llvm_objdump_unknown_count: k.objdump_unknown_count,
              lean_elf_byte_for_byte_equal: k.lean_elf_byte_for_byte_equal,
              lean_theorem: ks.leanTheoremName,
              spec_id: k.consumerIdentity.spec_id,
              contract_id: k.consumerIdentity.contract_id,
              abi_id: k.consumerIdentity.abi_id,
              abi_calling_convention: k.consumerIdentity.calling_conv,
              abi_domain_preconditions: k.consumerIdentity.abi_domain_preconditions,
              consumer_identity_pinned_match: true,
              cert_issuer: releaseCertIssued ? 'consumer_verifier:verify-ebpf-xdp.mjs' : null,
              impl_cert: k.impl_cert,
              impl_cert_blake3: k.impl_cert_blake3,
              differential_fuzz: fuzzSummary[ks.key],
            },
          ];
        })
      ),
      lean_verification: {
        module: 'EbpfXdpSem',
        lean_file: LEAN_PROOF_REL_PATH,
        lean_file_source_origin: leanLoaded.sourceOrigin,
        lean_file_git_verified: leanLoaded.gitBlobVerified,
        lean_file_blake3: leanSourceBlake3,
        lean_file_pinned_blake3: PINNED_EBPF_XDP_SEM_BLAKE3,
        lean_file_pin_verified_pre_elaboration: semanticsPinnedMatch,
        source_snapshot_mode: releaseCertIssued
          ? '0o500_dir_0o400_file_git_show_immutable_buffer'
          : '0o500_dir_0o400_file_single_read_buffer',
        private_tmpdir_exclusive: true,
        env_scrubbed: true,
        nanoda_shell_invocation: 'constant_sh_fragment_exec_positional_args',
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

    if (releaseCertIssued) {
      const preReceiptGit = reverifyGitCleanTreeBeforeReceipt({
        expectedGitCommit: gitCommit,
        allowDirtyDiagnostic,
      });
      assert(
        trustModel === 'pinned-release' &&
          gitDirty === false &&
          preReceiptGit.verified === true &&
          preReceiptGit.gitCommit === gitCommit &&
          preReceiptGit.gitDirty === false &&
          leanLoaded.gitBlobVerified === true &&
          kernelSpecs.every((ks) => compiledKernels[ks.key].nssaGitBlobVerified === true) &&
          semanticsPinnedMatch === true,
        'Refusing to write canonical release receipt outside pinned clean release mode'
      );
      receipt.pre_receipt_git_reverified = true;
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n');
      console.log(`[PASS] Wrote canonical release receipt: ${path.relative(REPO_ROOT, RECEIPT_PATH)}`);
    } else {
      console.log(
        `[DIAG] trust_model=${trustModel} release_cert_issued=false git_dirty=${gitDirty} ` +
          `semantics_pinned=${semanticsPinnedMatch} — no release impl_cert minted and canonical receipt NOT overwritten`
      );
    }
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
