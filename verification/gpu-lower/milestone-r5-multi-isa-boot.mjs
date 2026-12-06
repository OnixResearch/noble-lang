#!/usr/bin/env bun
/**
 * Round 5 Track 4: True Multi-ISA Bare-Metal Live Boot & 4-Architecture Cross-ISA SIP Migration
 *
 * Proves ONE canonical BLAKE3 `.nssa` OS (`kernels/os/os_sip_exec.nssa` + `os_kv_engine.nssa`)
 * executing across 4 distinct architectures with ZERO C11, ZERO Clang, ZERO `ld.lld`, ZERO UEFI:
 *   1. `riscv64`: Live `qemu-system-riscv64 -M virt -bios none -nographic` (Hardware Reset Vector
 *      at `0x80000000`, NS16550 UART, SiFive Test Finisher clean exit `rc == 0`) — SIP `step 0 -> 1`
 *   2. `aarch64`: Live `qemu-system-aarch64 -M virt -cpu cortex-a57 -nographic` (Hardware Reset
 *      Vector at `0x40080000`, PL011 UART, PSCI `SYSTEM_OFF` clean exit `rc == 0`) — imports exact
 *      `riscv64` snapshot, SIP `step 1 -> 2`
 *   3. `x86_64` (`oreboot` Direct Flat Payload): Verified `NOBLE_OREBOOT_PAYLOAD` (strict W^X,
 *      zero UEFI, BLAKE3 RX + header self-digests + 1-bit tamper fail-closed controls), extracts
 *      native x86-64 `os_sip_exec_step` bytes, imports exact `aarch64` snapshot, SIP `step 2 -> 3`
 *   4. `wasm32`: Compiles via `tools/noble-wasm-unikernel/pure-os-wasm-peer.mjs` AND cross-checks
 *      via `tools/noble-wasm-unikernel/nssa-to-wasm.mjs`, imports exact `x86_64` snapshot,
 *      SIP `step 3 -> 4` — bit-identical 4-way migration (`riscv64 -> aarch64 -> x86_64 -> wasm32`)!
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/r5-multi-isa-boot-receipt.json
 */
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { CFunction, dlopen, FFIType, ptr } from 'bun:ffi';
import { compileNssaToWasm, blake3Bytes, bytesToHex } from '../../tools/noble-wasm-unikernel/nssa-to-wasm.mjs';
import { compileStoreWorldBundleToWasm } from '../../tools/noble-wasm-unikernel/pure-os-wasm-peer.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const SIP_SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_sip_exec.nssa');
const KV_SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_kv_engine.nssa');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'r5-multi-isa-boot-receipt.json',
);

const QEMU_RISCV64 =
  process.env.NOBLE_QEMU_RISCV64 || '/run/current-system/sw/bin/qemu-system-riscv64';
const QEMU_AARCH64 =
  process.env.NOBLE_QEMU_AARCH64 || '/run/current-system/sw/bin/qemu-system-aarch64';

const U64_MASK = (1n << 64n) - 1n;
const INITIAL_SIP_WORLD0 = 0x4e4f424c00000001n;
const SIP_STEP_GOLDEN_GAMMA = 0x9e3779b97f4a7c15n;
const SNAP_AUTH_FNV_OFFSET = 0xcbf29ce484222325n;
const SNAP_AUTH_FNV_PRIME = 0x00000100000001b3n;
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');

function computeSnapshotAuthTag(snap80) {
  assert.equal(snap80.length, 80, 'snapshot payload must be exactly 80 bytes');
  let h = SNAP_AUTH_FNV_OFFSET;
  for (let i = 0; i < 80; i++) {
    h ^= BigInt(snap80[i]);
    h = (h * SNAP_AUTH_FNV_PRIME) & U64_MASK;
  }
  return h;
}

function packAuthenticatedSnapshot(snap80) {
  const out = new Uint8Array(88);
  out.set(snap80, 0);
  writeU64LE(out, 80, computeSnapshotAuthTag(snap80));
  return out;
}

function verifyAuthenticatedSnapshot(snap88) {
  if (!(snap88 instanceof Uint8Array) || snap88.length !== 88) {
    throw new Error(`E_SNAP_AUTH_TAG_MISMATCH: expected 88-byte authenticated snapshot, got ${snap88?.length}`);
  }
  const payload = snap88.subarray(0, 80);
  const expectedTag = computeSnapshotAuthTag(payload);
  const actualTag = readU64LE(snap88, 80);
  if (expectedTag !== actualTag) {
    throw new Error(
      `E_SNAP_AUTH_TAG_MISMATCH: expected 0x${hex64(expectedTag)}, got 0x${hex64(actualTag)}`,
    );
  }
  return payload;
}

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
    maxBuffer: 32 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 120000,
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

function nextSipWorld0(curW0, curSteps) {
  return ((curW0 + SIP_STEP_GOLDEN_GAMMA) & U64_MASK) ^ ((curSteps + 1n) & U64_MASK);
}

function hex64(v) {
  return (v & U64_MASK).toString(16).padStart(16, '0');
}

function packAsciiU64LE(str) {
  let acc = 0n;
  for (let i = 0; i < Math.min(str.length, 8); i++) {
    acc |= BigInt(str.charCodeAt(i) & 0xff) << BigInt(i * 8);
  }
  return acc;
}

function readU64LE(u8, off) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  return dv.getBigUint64(off, true);
}

function writeU64LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setBigUint64(off, val & U64_MASK, true);
}

function hexToBytes(hex) {
  assert.equal(hex.length % 2, 0, 'hex length must be even');
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

/**
 * Interactive serial driver for QEMU `-nographic` bare-metal guests.
 * Waits for each expected regex match before sending the next command,
 * then asserts clean process exit (`rc === 0`).
 */
function runInteractiveQemu(qemuBin, qemuArgs, scriptSteps, timeoutMs = 25000) {
  return new Promise((resolve, reject) => {
    const t0 = performance.now();
    const child = spawn(qemuBin, qemuArgs, { stdio: ['pipe', 'pipe', 'pipe'] });
    let stdoutBuf = '';
    let stderrBuf = '';
    let stepIdx = 0;
    let settled = false;
    const transcripts = [];

    const timer = setTimeout(() => {
      if (!settled) {
        settled = true;
        child.kill('SIGKILL');
        reject(
          new Error(
            `QEMU timed out at step ${stepIdx}/${scriptSteps.length}.\nSTDOUT:\n${stdoutBuf}\nSTDERR:\n${stderrBuf}`,
          ),
        );
      }
    }, timeoutMs);

    const advance = () => {
      while (stepIdx < scriptSteps.length) {
        const step = scriptSteps[stepIdx];
        const m = stdoutBuf.match(step.expect);
        if (!m) break;
        transcripts.push({ label: step.label, matched: m[0] });
        if (step.onMatch) {
          step.onMatch(m);
        }
        stepIdx++;
        if (step.send !== undefined) {
          child.stdin.write(`${step.send}\n`);
        }
      }
    };

    child.stdout.on('data', (chunk) => {
      stdoutBuf += chunk.toString('utf8');
      advance();
    });
    child.stderr.on('data', (chunk) => {
      stderrBuf += chunk.toString('utf8');
    });
    child.on('error', (err) => {
      if (!settled) {
        settled = true;
        clearTimeout(timer);
        reject(err);
      }
    });
    child.on('close', (code, signal) => {
      if (!settled) {
        settled = true;
        clearTimeout(timer);
        if (stepIdx < scriptSteps.length) {
          reject(
            new Error(
              `QEMU exited early (rc=${code}, sig=${signal}) at step ${stepIdx}/${scriptSteps.length}.\nSTDOUT:\n${stdoutBuf}\nSTDERR:\n${stderrBuf}`,
            ),
          );
          return;
        }
        resolve({
          exit_code: code ?? -1,
          signal: signal || null,
          wall_ms: Number((performance.now() - t0).toFixed(3)),
          stdout: stdoutBuf,
          stderr: stderrBuf,
          transcripts,
        });
      }
    });
  });
}

function executeX86SipStep(sipCodeBytes, snapFromAarch64) {
  const verifiedPayload80 = verifyAuthenticatedSnapshot(snapFromAarch64);
  const libc = dlopen('libc.so.6', {
    mmap: {
      args: [FFIType.ptr, FFIType.u64, FFIType.i32, FFIType.i32, FFIType.i32, FFIType.i64],
      returns: FFIType.ptr,
    },
    mprotect: {
      args: [FFIType.ptr, FFIType.u64, FFIType.i32],
      returns: FFIType.i32,
    },
    munmap: {
      args: [FFIType.ptr, FFIType.u64],
      returns: FFIType.i32,
    },
  });

  const PROT_READ = 1;
  const PROT_WRITE = 2;
  const PROT_EXEC = 4;
  const MAP_PRIVATE = 0x02;
  const MAP_ANONYMOUS = 0x20;
  const mapSize = Math.max(4096, Math.ceil(sipCodeBytes.length / 4096) * 4096);

  // Strict W^X: map RW, copy bytes, flip to RX (never RWX!)
  const codePtr = libc.symbols.mmap(
    null,
    BigInt(mapSize),
    PROT_READ | PROT_WRITE,
    MAP_PRIVATE | MAP_ANONYMOUS,
    -1,
    0n,
  );
  assert.ok(codePtr && BigInt(codePtr) !== 0xffffffffffffffffn, 'mmap failed for x86_64 SIP');

  try {
    const { toArrayBuffer } = require('bun:ffi');
    const codeView = new Uint8Array(toArrayBuffer(codePtr, 0, sipCodeBytes.length));
    codeView.set(sipCodeBytes);
    const mpRc = libc.symbols.mprotect(codePtr, BigInt(mapSize), PROT_READ | PROT_EXEC);
    assert.equal(mpRc, 0, 'mprotect RX failed');

    const sipFn = new CFunction({
      ptr: codePtr,
      args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    });

    const sipTable = new Uint8Array(2048);
    const ioBuf = new Uint8Array(64);
    writeU64LE(sipTable, 0, 8n); // verified_slot_count = 8
    sipTable.set(verifiedPayload80, 64);
    writeU64LE(sipTable, 64 + 8, 1n); // run_state = RUNNING

    const curW0 = readU64LE(sipTable, 64 + 64);
    const curSteps = readU64LE(sipTable, 64 + 72);
    const nextW0 = nextSipWorld0(curW0, curSteps);

    writeU64LE(ioBuf, 0, 0n); // slot 0
    writeU64LE(ioBuf, 8, nextW0);
    const rc = sipFn(ptr(sipTable), ptr(ioBuf), 2n, 0n);
    assert.equal(rc, 0n, `x86_64 os_sip_exec_step returned ${rc}`);

    const newSteps = readU64LE(sipTable, 64 + 72);
    const newW0 = readU64LE(sipTable, 64 + 64);
    const exported = packAuthenticatedSnapshot(new Uint8Array(sipTable.slice(64, 144)));

    // Linear migration transition: RUNNING -> FROZEN -> TRANSFERRED
    writeU64LE(ioBuf, 0, 0n);
    writeU64LE(ioBuf, 8, 2n);
    assert.equal(sipFn(ptr(sipTable), ptr(ioBuf), 4n, 0n), 0n);
    writeU64LE(ioBuf, 8, 3n);
    assert.equal(sipFn(ptr(sipTable), ptr(ioBuf), 4n, 0n), 0n);
    // Verify post-transfer split-brain refusal (-17)
    writeU64LE(ioBuf, 8, nextSipWorld0(newW0, newSteps));
    const postXferRc = sipFn(ptr(sipTable), ptr(ioBuf), 2n, 0n);
    assert.equal(postXferRc, -17n, 'x86_64 post-export step must fail closed with -17');

    return {
      rc: Number(rc),
      steps: Number(newSteps),
      world0_hex: hex64(newW0),
      post_export_rc: Number(postXferRc),
      exported_bytes: exported,
      exported_hex: bytesToHex(exported),
      exported_blake3: bytesToHex(blake3Bytes(exported)),
    };
  } finally {
    libc.symbols.munmap(codePtr, BigInt(mapSize));
  }
}

async function executeWasm32SipStep(sipSsaSrc, snapFromX86) {
  const verifiedPayload80 = verifyAuthenticatedSnapshot(snapFromX86);
  // 1. Compile canonical `os_sip_exec.nssa` directly to WebAssembly 1.0 via pure-os-wasm-peer.mjs
  const bundle = compileStoreWorldBundleToWasm({ os_sip_exec: sipSsaSrc });
  const mod = await WebAssembly.compile(bundle.wasmBytes);
  const inst = await WebAssembly.instantiate(mod, {});
  const mem = new Uint8Array(inst.exports.memory.buffer);
  const sipExec = inst.exports.os_sip_exec_step;
  assert.equal(typeof sipExec, 'function', 'wasm32 must export os_sip_exec_step');

  const TABLE_OFF = 0;
  const IO_OFF = 4096;
  mem.fill(0, TABLE_OFF, TABLE_OFF + 2048);
  mem.fill(0, IO_OFF, IO_OFF + 64);
  writeU64LE(mem, TABLE_OFF, 8n); // verified_slot_count = 8
  mem.set(verifiedPayload80, TABLE_OFF + 64);
  writeU64LE(mem, TABLE_OFF + 64 + 8, 1n); // run_state = RUNNING

  const curW0 = readU64LE(mem, TABLE_OFF + 64 + 64);
  const curSteps = readU64LE(mem, TABLE_OFF + 64 + 72);

  // 2. Also compile the deterministic SIP transition formula via `nssa-to-wasm.mjs` and execute it!
  const sipNextNssa = `
fn sip_next_world0(%cur_w0: i64, %cur_steps: i64) -> i64 {
  %sum = i64.add %cur_w0, -7046029254386353131
  %s1 = i64.add %cur_steps, 1
  %next = i64.xor %sum, %s1
  ret %next
}
`;
  const nssaWasm = compileNssaToWasm(sipNextNssa);
  const nssaInst = await WebAssembly.instantiate(nssaWasm.wasmBytes, {
    env: { memory: new WebAssembly.Memory({ initial: 1 }) },
  });
  const nextW0Signed = nssaInst.instance.exports.sip_next_world0(
    BigInt.asIntN(64, curW0),
    BigInt.asIntN(64, curSteps),
  );
  const nextW0 = BigInt.asUintN(64, nextW0Signed);
  assert.equal(nextW0, nextSipWorld0(curW0, curSteps), 'nssa-to-wasm.mjs step formula mismatch');

  writeU64LE(mem, IO_OFF, 0n);
  writeU64LE(mem, IO_OFF + 8, nextW0);
  const rc = sipExec(BigInt(TABLE_OFF), BigInt(IO_OFF), 2n, 0n);
  assert.equal(rc, 0n, `wasm32 os_sip_exec_step returned ${rc}`);

  const newSteps = readU64LE(mem, TABLE_OFF + 64 + 72);
  const newW0 = readU64LE(mem, TABLE_OFF + 64 + 64);
  const exported = new Uint8Array(mem.slice(TABLE_OFF + 64, TABLE_OFF + 144));

  return {
    rc: Number(rc),
    steps: Number(newSteps),
    world0_hex: hex64(newW0),
    wasm_bundle_bytes: bundle.wasmBytes.length,
    wasm_bundle_blake3: bytesToHex(blake3Bytes(bundle.wasmBytes)),
    nssa_to_wasm_bytes: nssaWasm.wasmBytes.length,
    nssa_to_wasm_blake3: bytesToHex(blake3Bytes(nssaWasm.wasmBytes)),
    exported_hex: bytesToHex(exported),
    exported_blake3: bytesToHex(blake3Bytes(exported)),
  };
}

async function main() {
  const tStart = performance.now();
  const multiIsaBin = resolveBin('noble-multi-isa');
  const sipSsaSrc = fs.readFileSync(SIP_SSA_PATH, 'utf8');
  const kvSsaSrc = fs.readFileSync(KV_SSA_PATH, 'utf8');
  const expectedSipBlake3 = bytesToHex(blake3Bytes(new TextEncoder().encode(sipSsaSrc)));
  const expectedKvBlake3 = bytesToHex(blake3Bytes(new TextEncoder().encode(kvSsaSrc)));

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-r5-misa-'));
  try {
    const rvElf = path.join(workDir, 'noble-os-riscv64.elf');
    const a64Elf = path.join(workDir, 'noble-os-aarch64.elf');
    const orebootBin = path.join(workDir, 'noble-os-oreboot-x86_64.bin');
    const x86SipBin = path.join(workDir, 'os_sip_exec_x86_64.bin');

    // =========================================================================
    // Stage 1: Build all 3 native targets (0 C11, 0 Clang, 0 lld, 0 UEFI)
    // =========================================================================
    const rvBuildRes = runCmd(multiIsaBin, ['build', '--target', 'riscv64', '--out', rvElf]);
    assert.equal(rvBuildRes.status, 0, `riscv64 build failed: ${rvBuildRes.stderr}`);
    const rvBuild = JSON.parse(rvBuildRes.stdout);

    const a64BuildRes = runCmd(multiIsaBin, ['build', '--target', 'aarch64', '--out', a64Elf]);
    assert.equal(a64BuildRes.status, 0, `aarch64 build failed: ${a64BuildRes.stderr}`);
    const a64Build = JSON.parse(a64BuildRes.stdout);

    const oreBuildRes = runCmd(multiIsaBin, [
      'build',
      '--target',
      'oreboot-x86_64',
      '--out',
      orebootBin,
    ]);
    assert.equal(oreBuildRes.status, 0, `oreboot build failed: ${oreBuildRes.stderr}`);
    const oreBuild = JSON.parse(oreBuildRes.stdout);

    for (const b of [rvBuild, a64Build, oreBuild]) {
      assert.equal(b.c_lines, 0);
      assert.equal(b.clang, 0);
      assert.equal(b.lld, 0);
      assert.equal(b.uefi, 0);
      assert.equal(b.wx_enforced, true);
      assert.equal(b.sip_nssa_blake3, expectedSipBlake3);
      assert.equal(b.kv_nssa_blake3, expectedKvBlake3);
    }

    // =========================================================================
    // Stage 2: LIVE `qemu-system-riscv64 -M virt -bios none` (step 0 -> 1)
    // =========================================================================
    const expectedW0Step1 = nextSipWorld0(INITIAL_SIP_WORLD0, 0n);
    const expectedW0Step2 = nextSipWorld0(expectedW0Step1, 1n);
    const expectedW0Step3 = nextSipWorld0(expectedW0Step2, 2n);
    const expectedW0Step4 = nextSipWorld0(expectedW0Step3, 3n);

    let rvExportHex = '';
    const rvRun = await runInteractiveQemu(
      QEMU_RISCV64,
      ['-M', 'virt', '-bios', 'none', '-nographic', '-monitor', 'none', '-kernel', rvElf],
      [
        {
          label: 'boot_banner',
          expect: new RegExp(
            `NOBLE_MULTI_ISA_READY arch=riscv64 bios=none uefi=0 c_lines=0 clang=0 lld=0 sip_blake3=${expectedSipBlake3} kv_blake3=${expectedKvBlake3}`,
          ),
          send: 'status',
        },
        {
          label: 'status',
          expect: new RegExp(
            `STATUS arch=riscv64 sip_state=1 sip_steps=0 world0=${hex64(INITIAL_SIP_WORLD0)} kv_count=0 nssa_verified=1`,
          ),
          send: 'pddb_check',
        },
        {
          label: 'pddb_check',
          expect: new RegExp(
            `PDDB_OK arch=riscv64 sip_hash=${expectedSipBlake3.slice(0, 16)} kv_hash=${expectedKvBlake3.slice(0, 16)} tables_valid=1`,
          ),
          send: 'kv_set arch rv64ok',
        },
        {
          label: 'kv_set',
          expect: /KV_SET rc=0/,
          send: 'kv_get arch',
        },
        {
          label: 'kv_get',
          expect: new RegExp(`KV_GET rc=0 val=${hex64(packAsciiU64LE('rv64ok'))}`),
          send: 'sip_step',
        },
        {
          label: 'sip_step_0_to_1',
          expect: new RegExp(`SIP_STEP rc=0 steps=1 world0=${hex64(expectedW0Step1)}`),
          send: 'sip_export',
        },
        {
          label: 'sip_export',
          expect: /SIP_EXPORT ([0-9a-f]{176})/,
          onMatch: (m) => {
            rvExportHex = m[1];
          },
          send: 'sip_step',
        },
        {
          label: 'post_export_split_brain_refused',
          expect: /SIP_STEP rc=-17 steps=1/,
          send: 'shutdown',
        },
        {
          label: 'shutdown',
          expect: /NOBLE_SHUTDOWN arch=riscv64/,
        },
      ],
    );
    assert.equal(rvRun.exit_code, 0, `riscv64 QEMU exit_code=${rvRun.exit_code}`);
    assert.equal(rvExportHex.length, 176, 'riscv64 authenticated SIP snapshot must be 88 bytes (176 hex)');
    const rvSnapBytes = hexToBytes(rvExportHex);
    verifyAuthenticatedSnapshot(rvSnapBytes);
    const rvSnapBlake3 = bytesToHex(blake3Bytes(rvSnapBytes));

    // P1-8 negative control payload: flip 1 bit in mutable `world_state` (byte 64)
    const rvTamperedWorld = new Uint8Array(rvSnapBytes);
    rvTamperedWorld[64] ^= 0x01;
    const rvTamperedWorldHex = bytesToHex(rvTamperedWorld);

    // =========================================================================
    // Stage 3: LIVE `qemu-system-aarch64 -M virt -cpu cortex-a57` (step 1 -> 2)
    // =========================================================================
    let a64ExportHex = '';
    const a64Run = await runInteractiveQemu(
      QEMU_AARCH64,
      ['-M', 'virt', '-cpu', 'cortex-a57', '-nographic', '-monitor', 'none', '-kernel', a64Elf],
      [
        {
          label: 'boot_banner',
          expect: new RegExp(
            `NOBLE_MULTI_ISA_READY arch=aarch64 bios=none uefi=0 c_lines=0 clang=0 lld=0 sip_blake3=${expectedSipBlake3} kv_blake3=${expectedKvBlake3}`,
          ),
          send: 'pddb_check',
        },
        {
          label: 'pddb_check',
          expect: new RegExp(
            `PDDB_OK arch=aarch64 sip_hash=${expectedSipBlake3.slice(0, 16)} kv_hash=${expectedKvBlake3.slice(0, 16)} tables_valid=1`,
          ),
          send: 'kv_set arch arm64ok',
        },
        {
          label: 'kv_set',
          expect: /KV_SET rc=0/,
          send: 'kv_get arch',
        },
        {
          label: 'kv_get',
          expect: new RegExp(`KV_GET rc=0 val=${hex64(packAsciiU64LE('arm64ok'))}`),
          send: `sip_import ${rvTamperedWorldHex}`,
        },
        {
          label: 'sip_import_tampered_world_state_rejected',
          expect: /SIP_IMPORT err/,
          send: `sip_import ${rvExportHex}`,
        },
        {
          label: 'sip_import_from_riscv64',
          expect: new RegExp(`SIP_IMPORT ok steps=1 world0=${hex64(expectedW0Step1)}`),
          send: 'sip_step',
        },
        {
          label: 'sip_step_1_to_2',
          expect: new RegExp(`SIP_STEP rc=0 steps=2 world0=${hex64(expectedW0Step2)}`),
          send: 'sip_export',
        },
        {
          label: 'sip_export',
          expect: /SIP_EXPORT ([0-9a-f]{176})/,
          onMatch: (m) => {
            a64ExportHex = m[1];
          },
          send: 'sip_step',
        },
        {
          label: 'post_export_split_brain_refused',
          expect: /SIP_STEP rc=-17 steps=2/,
          send: 'shutdown',
        },
        {
          label: 'shutdown',
          expect: /NOBLE_SHUTDOWN arch=aarch64/,
        },
      ],
    );
    assert.equal(a64Run.exit_code, 0, `aarch64 QEMU exit_code=${a64Run.exit_code}`);
    assert.equal(a64ExportHex.length, 176, 'aarch64 authenticated SIP snapshot must be 88 bytes (176 hex)');
    const a64SnapBytes = hexToBytes(a64ExportHex);
    verifyAuthenticatedSnapshot(a64SnapBytes);
    const a64SnapBlake3 = bytesToHex(blake3Bytes(a64SnapBytes));

    // =========================================================================
    // Stage 4: `oreboot-x86_64` Flat Payload Verify + 1-Bit Tamper Controls + Hop 3 (step 2 -> 3)
    // =========================================================================
    const oreVerifyRes = runCmd(multiIsaBin, ['verify-oreboot', '--image', orebootBin]);
    assert.equal(oreVerifyRes.status, 0, `verify-oreboot failed: ${oreVerifyRes.stderr}`);
    const oreVerify = JSON.parse(oreVerifyRes.stdout);
    assert.equal(oreVerify.ok, true);
    assert.equal(oreVerify.zero_uefi, true);
    assert.equal(oreVerify.wx_enforced, true);
    assert.equal(oreVerify.zero_c11, true);

    // Negative control 1: 1-bit tamper in RX segment -> E_OREBOOT_RX_TAMPER
    const tamperedRxPath = path.join(workDir, 'tampered-rx.bin');
    const tamperedRx = fs.readFileSync(orebootBin);
    tamperedRx[oreVerify.rx_offset] ^= 0x01;
    fs.writeFileSync(tamperedRxPath, tamperedRx);
    const tamperRxRes = runCmd(multiIsaBin, ['verify-oreboot', '--image', tamperedRxPath]);
    assert.notEqual(tamperRxRes.status, 0, 'tampered RX must fail closed');
    assert.ok(
      tamperRxRes.stderr.includes('E_OREBOOT_RX_TAMPER'),
      `unexpected tamper error: ${tamperRxRes.stderr}`,
    );

    // Negative control 2: 1-bit tamper in header -> E_OREBOOT_HEADER_TAMPER
    const tamperedHdrPath = path.join(workDir, 'tampered-hdr.bin');
    const tamperedHdr = fs.readFileSync(orebootBin);
    tamperedHdr[40] ^= 0x01;
    fs.writeFileSync(tamperedHdrPath, tamperedHdr);
    const tamperHdrRes = runCmd(multiIsaBin, ['verify-oreboot', '--image', tamperedHdrPath]);
    assert.notEqual(tamperHdrRes.status, 0, 'tampered header must fail closed');
    assert.ok(
      tamperHdrRes.stderr.includes('E_OREBOOT_HEADER_TAMPER'),
      `unexpected tamper error: ${tamperHdrRes.stderr}`,
    );

    // Extract native x86-64 `os_sip_exec_step` bytes directly from verified oreboot payload
    const extractRes = runCmd(multiIsaBin, [
      'extract-x86-sip',
      '--image',
      orebootBin,
      '--out',
      x86SipBin,
    ]);
    assert.equal(extractRes.status, 0, `extract-x86-sip failed: ${extractRes.stderr}`);
    const extractMeta = JSON.parse(extractRes.stdout);
    const x86SipBytes = fs.readFileSync(x86SipBin);
    // P1-8 negative control: flipping 1 bit in mutable `world_state` must be rejected by x86-64 importer
    const a64TamperedWorld = new Uint8Array(a64SnapBytes);
    a64TamperedWorld[64] ^= 0x01;
    assert.throws(
      () => executeX86SipStep(x86SipBytes, a64TamperedWorld),
      /E_SNAP_AUTH_TAG_MISMATCH/,
      'x86_64 importer must reject 1-bit tamper in world_state',
    );
    const x86Hop = executeX86SipStep(x86SipBytes, a64SnapBytes);
    assert.equal(x86Hop.steps, 3);
    assert.equal(x86Hop.world0_hex, hex64(expectedW0Step3));

    // =========================================================================
    // Stage 5: `wasm32` Live Execution (step 3 -> 4)
    // =========================================================================
    // P1-8 negative control: flipping 1 bit in mutable `step_count` must be rejected by wasm32 importer
    const x86TamperedSteps = new Uint8Array(x86Hop.exported_bytes);
    x86TamperedSteps[72] ^= 0x01;
    await assert.rejects(
      () => executeWasm32SipStep(sipSsaSrc, x86TamperedSteps),
      /E_SNAP_AUTH_TAG_MISMATCH/,
      'wasm32 importer must reject 1-bit tamper in step_count',
    );
    const wasmHop = await executeWasm32SipStep(sipSsaSrc, x86Hop.exported_bytes);
    assert.equal(wasmHop.steps, 4);
    assert.equal(wasmHop.world0_hex, hex64(expectedW0Step4));

    // =========================================================================
    // Stage 6: Authenticated Keyed BLAKE3-MAC Migration Envelope & Single-Use Ledger (P1-8)
    // =========================================================================
    const ledgerPath = path.join(workDir, 'transfer-ledger.json');
    const sessionKeyHex = bytesToHex(
      blake3Bytes(new TextEncoder().encode('noble-r5-multi-isa-session-key/v1')),
    );
    const wrongKeyHex = bytesToHex(
      blake3Bytes(new TextEncoder().encode('noble-r5-multi-isa-wrong-key/v1')),
    );

    const hopsToAuthenticate = [
      {
        transferId: 1,
        epoch: 1,
        srcIsa: 'riscv64',
        dstIsa: 'aarch64',
        snapHex: bytesToHex(rvSnapBytes),
      },
      {
        transferId: 2,
        epoch: 2,
        srcIsa: 'aarch64',
        dstIsa: 'x86_64',
        snapHex: bytesToHex(a64SnapBytes),
      },
      {
        transferId: 3,
        epoch: 3,
        srcIsa: 'x86_64',
        dstIsa: 'wasm32',
        snapHex: bytesToHex(x86Hop.exported_bytes),
      },
    ];

    const admittedHops = [];
    let firstEnvPath = null;
    for (const hop of hopsToAuthenticate) {
      const envPath = path.join(workDir, `env-hop-${hop.transferId}.json`);
      if (!firstEnvPath) firstEnvPath = envPath;
      const sealRes = runCmd(multiIsaBin, [
        'seal-migration',
        '--transfer-id',
        String(hop.transferId),
        '--epoch',
        String(hop.epoch),
        '--src-isa',
        hop.srcIsa,
        '--dst-isa',
        hop.dstIsa,
        '--code-abi',
        expectedSipBlake3,
        '--snapshot-hex',
        hop.snapHex,
        '--key-hex',
        sessionKeyHex,
        '--out',
        envPath,
      ]);
      assert.equal(sealRes.status, 0, `seal-migration hop ${hop.transferId} failed: ${sealRes.stderr}`);

      const admitRes = runCmd(multiIsaBin, [
        'admit-migration',
        '--ledger',
        ledgerPath,
        '--envelope',
        envPath,
        '--expected-dst-isa',
        hop.dstIsa,
        '--expected-code-abi',
        expectedSipBlake3,
        '--key-hex',
        sessionKeyHex,
      ]);
      assert.equal(
        admitRes.status,
        0,
        `admit-migration hop ${hop.transferId} failed: ${admitRes.stderr}`,
      );
      const admitJson = JSON.parse(admitRes.stdout);
      assert.equal(admitJson.admitted, true);
      assert.equal(admitJson.guest_snapshot_88_hex, hop.snapHex);
      admittedHops.push({
        transfer_id: hop.transferId,
        epoch: hop.epoch,
        src_isa: hop.srcIsa,
        dst_isa: hop.dstIsa,
        admitted: true,
      });
    }

    // Negative control 1: Replay of already-consumed transfer_id=1 must fail closed
    const replayRes = runCmd(multiIsaBin, [
      'admit-migration',
      '--ledger',
      ledgerPath,
      '--envelope',
      firstEnvPath,
      '--expected-dst-isa',
      'aarch64',
      '--expected-code-abi',
      expectedSipBlake3,
      '--key-hex',
      sessionKeyHex,
    ]);
    assert.notEqual(replayRes.status, 0, 'replayed transfer_id must fail closed');
    assert.ok(
      replayRes.stderr.includes('E_MIGRATION_REPLAY_FORBIDDEN'),
      `expected E_MIGRATION_REPLAY_FORBIDDEN, got: ${replayRes.stderr}`,
    );

    // Negative control 2: 1-bit tamper in sealed envelope payload must fail closed
    const tamperedEnvPath = path.join(workDir, 'env-tampered.json');
    const freshEnvPath = path.join(workDir, 'env-fresh-neg.json');
    const freshSeal = runCmd(multiIsaBin, [
      'seal-migration',
      '--transfer-id',
      '99',
      '--epoch',
      '99',
      '--src-isa',
      'x86_64',
      '--dst-isa',
      'wasm32',
      '--code-abi',
      expectedSipBlake3,
      '--snapshot-hex',
      bytesToHex(x86Hop.exported_bytes),
      '--key-hex',
      sessionKeyHex,
      '--out',
      freshEnvPath,
    ]);
    assert.equal(freshSeal.status, 0, `fresh seal failed: ${freshSeal.stderr}`);
    const tamperedEnvObj = JSON.parse(fs.readFileSync(freshEnvPath, 'utf8'));
    const origByte = parseInt(tamperedEnvObj.guest_snapshot_88_hex.slice(0, 2), 16);
    tamperedEnvObj.guest_snapshot_88_hex =
      (origByte ^ 0x01).toString(16).padStart(2, '0') +
      tamperedEnvObj.guest_snapshot_88_hex.slice(2);
    fs.writeFileSync(tamperedEnvPath, JSON.stringify(tamperedEnvObj, null, 2));
    const tamperEnvRes = runCmd(multiIsaBin, [
      'admit-migration',
      '--ledger',
      ledgerPath,
      '--envelope',
      tamperedEnvPath,
      '--expected-dst-isa',
      'wasm32',
      '--expected-code-abi',
      expectedSipBlake3,
      '--key-hex',
      sessionKeyHex,
    ]);
    assert.notEqual(tamperEnvRes.status, 0, 'tampered envelope must fail closed');
    assert.ok(
      tamperEnvRes.stderr.includes('E_MIGRATION_AUTH_MAC_MISMATCH'),
      `expected E_MIGRATION_AUTH_MAC_MISMATCH, got: ${tamperEnvRes.stderr}`,
    );

    // Negative control 3: Wrong session key must fail closed
    const wrongKeyRes = runCmd(multiIsaBin, [
      'admit-migration',
      '--ledger',
      ledgerPath,
      '--envelope',
      freshEnvPath,
      '--expected-dst-isa',
      'wasm32',
      '--expected-code-abi',
      expectedSipBlake3,
      '--key-hex',
      wrongKeyHex,
    ]);
    assert.notEqual(wrongKeyRes.status, 0, 'wrong key must fail closed');
    assert.ok(
      wrongKeyRes.stderr.includes('E_MIGRATION_AUTH_MAC_MISMATCH'),
      `expected E_MIGRATION_AUTH_MAC_MISMATCH, got: ${wrongKeyRes.stderr}`,
    );

    // Negative control 4: Wrong destination ISA must fail closed
    const wrongDstRes = runCmd(multiIsaBin, [
      'admit-migration',
      '--ledger',
      ledgerPath,
      '--envelope',
      freshEnvPath,
      '--expected-dst-isa',
      'riscv64',
      '--expected-code-abi',
      expectedSipBlake3,
      '--key-hex',
      sessionKeyHex,
    ]);
    assert.notEqual(wrongDstRes.status, 0, 'wrong dst ISA must fail closed');
    assert.ok(
      wrongDstRes.stderr.includes('E_MIGRATION_DST_ISA_MISMATCH'),
      `expected E_MIGRATION_DST_ISA_MISMATCH, got: ${wrongDstRes.stderr}`,
    );

    const receipt = {
      milestone: 'R5-MULTI-ISA-LIVE-BOOT',
      status: 'PASS',
      zero_c11: true,
      zero_clang: true,
      zero_lld: true,
      zero_uefi: true,
      canonical_kernels: {
        os_sip_exec_path: 'kernels/os/os_sip_exec.nssa',
        os_sip_exec_blake3: expectedSipBlake3,
        os_kv_engine_path: 'kernels/os/os_kv_engine.nssa',
        os_kv_engine_blake3: expectedKvBlake3,
      },
      targets: {
        riscv64: {
          artifact_bytes: rvBuild.artifact_bytes,
          artifact_blake3: rvBuild.artifact_blake3,
          rx_bytes: rvBuild.rx_bytes,
          rx_blake3: rvBuild.rx_blake3,
          wx_enforced: rvBuild.wx_enforced,
          qemu_machine: 'virt',
          bios: 'none',
          uart: 'NS16550@0x10000000',
          poweroff: 'SiFiveTestFinisher@0x100000',
          live_boot_exit_code: rvRun.exit_code,
          live_boot_wall_ms: rvRun.wall_ms,
          kv_roundtrip_verified: true,
          pddb_verified: true,
          post_export_split_brain_rc: -17,
        },
        aarch64: {
          artifact_bytes: a64Build.artifact_bytes,
          artifact_blake3: a64Build.artifact_blake3,
          rx_bytes: a64Build.rx_bytes,
          rx_blake3: a64Build.rx_blake3,
          wx_enforced: a64Build.wx_enforced,
          qemu_machine: 'virt',
          cpu: 'cortex-a57',
          bios: 'none',
          uart: 'PL011@0x09000000',
          poweroff: 'PSCI_SYSTEM_OFF_HVC_0x84000008',
          live_boot_exit_code: a64Run.exit_code,
          live_boot_wall_ms: a64Run.wall_ms,
          kv_roundtrip_verified: true,
          pddb_verified: true,
          post_export_split_brain_rc: -17,
        },
        oreboot_x86_64: {
          artifact_bytes: oreBuild.artifact_bytes,
          artifact_blake3: oreBuild.artifact_blake3,
          rx_bytes: oreBuild.rx_bytes,
          rx_blake3: oreBuild.rx_blake3,
          header_blake3: oreVerify.header_blake3,
          magic: oreVerify.magic,
          load_addr: oreVerify.load_addr,
          segment_count: oreVerify.segment_count,
          zero_uefi: oreVerify.zero_uefi,
          wx_enforced: oreVerify.wx_enforced,
          sip_code_bytes: extractMeta.sip_code_bytes,
          sip_code_blake3: extractMeta.sip_code_blake3,
          tamper_rx_rejected_code: 'E_OREBOOT_RX_TAMPER',
          tamper_header_rejected_code: 'E_OREBOOT_HEADER_TAMPER',
        },
        wasm32: {
          wasm_bundle_bytes: wasmHop.wasm_bundle_bytes,
          wasm_bundle_blake3: wasmHop.wasm_bundle_blake3,
          nssa_to_wasm_bytes: wasmHop.nssa_to_wasm_bytes,
          nssa_to_wasm_blake3: wasmHop.nssa_to_wasm_blake3,
        },
      },
      cross_isa_sip_migration_4way: {
        path: ['riscv64', 'aarch64', 'x86_64', 'wasm32'],
        bit_identical_verified: true,
        transfer_authority_mode: 'authenticated_single_owner_transfer_with_ledger',
        guest_wire_snapshot_mode: 'unkeyed_guest_wire_copy_restore',
        migration_scope_disclosure:
          'Authenticated cross-target transport uses keyed BLAKE3-MAC envelopes + a durable monotonic single-use TransferLedger (`authenticated_single_owner_transfer_with_ledger`); raw 88-byte bare-metal guest wire snapshots without the ledger are `unkeyed_guest_wire_copy_restore` only. Execution comprises 2 booted bare-metal QEMU guests (riscv64, aarch64) plus extracted x86_64 and wasm32 execution targets.',
        authenticated_migration_ledger: {
          domain: 'noble-sip-migration-auth/v1',
          mac_algorithm: 'blake3_keyed_hash_256',
          hops_admitted: admittedHops,
          negative_controls: {
            replay_blocked: 'E_MIGRATION_REPLAY_FORBIDDEN',
            payload_tamper_rejected: 'E_MIGRATION_AUTH_MAC_MISMATCH',
            wrong_key_rejected: 'E_MIGRATION_AUTH_MAC_MISMATCH',
            wrong_dst_isa_rejected: 'E_MIGRATION_DST_ISA_MISMATCH',
          },
        },
        snapshot_integrity_auth: {
          scheme: 'fnv1a_64_over_complete_80b_snapshot',
          wire_bytes: 88,
          tampered_world_state_rejected_aarch64_live: true,
          tampered_world_state_rejected_x86_64: true,
          tampered_step_count_rejected_wasm32: true,
        },
        initial_world0: hex64(INITIAL_SIP_WORLD0),
        hop1_riscv64: {
          step_transition: '0 -> 1',
          world0: hex64(expectedW0Step1),
          snapshot_bytes: 88,
          snapshot_blake3: rvSnapBlake3,
        },
        hop2_aarch64: {
          imported_snapshot_blake3: rvSnapBlake3,
          step_transition: '1 -> 2',
          world0: hex64(expectedW0Step2),
          snapshot_bytes: 88,
          snapshot_blake3: a64SnapBlake3,
        },
        hop3_x86_64: {
          imported_snapshot_blake3: a64SnapBlake3,
          step_transition: '2 -> 3',
          world0: x86Hop.world0_hex,
          snapshot_bytes: 88,
          snapshot_blake3: x86Hop.exported_blake3,
          post_export_split_brain_rc: x86Hop.post_export_rc,
        },
        hop4_wasm32: {
          imported_snapshot_blake3: x86Hop.exported_blake3,
          step_transition: '3 -> 4',
          world0: wasmHop.world0_hex,
          snapshot_bytes: 80,
          snapshot_blake3: wasmHop.exported_blake3,
        },
      },
      total_wall_ms: Number((performance.now() - tStart).toFixed(3)),
    };

    const receiptJson = `${JSON.stringify(receipt, null, 2)}\n`;
    assert.ok(!receiptJson.includes('/home/'), 'receipt must not contain /home/ paths');
    assert.ok(!receiptJson.includes('/Users/'), 'receipt must not contain /Users/ paths');
    assert.ok(!receiptJson.includes('/tmp/'), 'receipt must not contain /tmp/ paths');

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptJson);
    }

    console.log(receiptJson);
  } finally {
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
