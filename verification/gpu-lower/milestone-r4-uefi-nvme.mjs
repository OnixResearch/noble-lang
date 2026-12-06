#!/usr/bin/env bun
/**
 * Round 4 Track 2:
 * Live EDK2/OVMF UEFI Bare-Metal Boot of Zero-C11 Pure Noble OS
 * + Pure-Noble-SSA NVMe 1.4 Submission/Completion Queue Driver (`kernels/os/os_nvme_queue.nssa`).
 *
 * 3-Stage Live Verification Harness:
 *   - Stage 1: Emit zero-C11 `--uefi` `BOOTX64.EFI` (strict W^X, 100% RIP-relative PIC) and
 *              BOOT IT LIVE under real QEMU 11.1.2 KVM + EDK2/OVMF UEFI firmware!
 *              Verify `NOBLE_PURE_OS_READY c_lines=0 clang=0 verified_kernels=8`, run live
 *              interactive commands (`help`, `set uefikey baremetal_ok`, `get uefikey`,
 *              `spawn`, `step`, `hotswap escalate`, `shutdown`), and verify clean VM exit (`rc == 0`).
 *   - Stage 2: Compile `kernels/os/os_nvme_queue.nssa` (`<= 4,096 B` `.text`, 0 Clang) and
 *              prove via `noble-pcc verify-store-world-pcc --independent-kernel`
 *              (Lean 4.35 `0 sorryAx` + `nanoda_bin` 8 MiB stack + `leanchecker-paranoid --fresh`)
 *              + 1-bit ELF `.text` tamper negative control (`E_PCC_SW_BYTES_MISMATCH`).
 *   - Stage 3: `5,000` live AMD Zen 5 `PROT_NONE` guarded calls on `os_nvme_queue_exec` testing
 *              4 KiB PRP alignment checks, LBA overflow `-95`, CQ phase-bit wraparound across
 *              16-entry boundary, and IO error `-96` (`0` mismatches, `0` SIGSEGV).
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/r4-uefi-nvme-receipt.json
 */
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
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

const NVME_SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_nvme_queue.nssa');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'r4-uefi-nvme-receipt.json',
);

const QEMU_BIN = process.env.NOBLE_QEMU_BIN || '/run/current-system/sw/bin/qemu-system-x86_64';
const OVMF_CODE_FD =
  process.env.NOBLE_OVMF_CODE_FD ||
  '/nix/store/bp9li432ba8adp47dr9z9y0hx56wn8v2-qemu-11.1.2/share/qemu/edk2-x86_64-code.fd';
const OLEAN_DIR = process.env.NOBLE_R4_UEFI_OLEAN_DIR || '/tmp/noble-r4-uefi-oleans';

const EXPECTED_CORE_KERNEL_LEN = 41219;
const EXPECTED_CORE_KERNEL_BLAKE3 =
  'c1163e6918242dc0a9d29fe628b78fdb4e9d90d790d2c3ce8c301c51a484b191';
const EXPECTED_BOOT_BANNER = 'NOBLE_PURE_OS_READY c_lines=0 clang=0 verified_kernels=8';

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const U64_MASK = (1n << 64n) - 1n;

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
    maxBuffer: 64 * 1024 * 1024,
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

function getCpuModel() {
  try {
    const info = fs.readFileSync('/proc/cpuinfo', 'utf8');
    const m = info.match(/model name\s*:\s*(.+)/);
    return m ? m[1].trim() : os.cpus()?.[0]?.model || 'x86_64';
  } catch {
    return os.cpus()?.[0]?.model || 'x86_64';
  }
}

function assertPureAxioms(axioms, label) {
  assert.ok(Array.isArray(axioms), `${label}: axioms must be an array`);
  for (const ax of axioms) {
    assert.ok(PERMITTED_AXIOMS.has(ax), `${label}: forbidden axiom ${ax}`);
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

function writeU32LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setUint32(off, val >>> 0, true);
}

function readU16LE(u8, off) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  return dv.getUint16(off, true);
}

function writeU16LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setUint16(off, val & 0xffff, true);
}

class SplitMix64 {
  constructor(seed) {
    this.state = BigInt(seed) & U64_MASK;
  }
  nextU64() {
    this.state = (this.state + 0x9e3779b97f4a7c15n) & U64_MASK;
    let z = this.state;
    z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & U64_MASK;
    z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & U64_MASK;
    return (z ^ (z >> 31n)) & U64_MASK;
  }
  nextInt(maxExclusive) {
    return Number(this.nextU64() % BigInt(maxExclusive));
  }
}

// ============================================================================
// Stage 1 Helpers: PE32+ Independent Audit + Live EDK2/OVMF QEMU Session
// ============================================================================

function auditUefiPe32PlusJs(efiPath) {
  const pe = fs.readFileSync(efiPath);
  assert.equal(pe.subarray(0, 2).toString('ascii'), 'MZ', 'DOS MZ magic');
  const lfanew = pe.readUInt32LE(0x3c);
  assert.equal(lfanew, 0x80, 'e_lfanew == 0x80');
  assert.equal(pe.subarray(lfanew, lfanew + 4).toString('binary'), 'PE\0\0', 'PE signature');

  const coff = lfanew + 4;
  assert.equal(pe.readUInt16LE(coff), 0x8664, 'COFF Machine == AMD64');
  const numSections = pe.readUInt16LE(coff + 2);
  assert.equal(numSections, 2, '2 sections (.text, .data)');
  const optSize = pe.readUInt16LE(coff + 16);
  assert.equal(optSize, 240, 'PE32+ OptionalHeader size == 240');

  const opt = coff + 20;
  assert.equal(pe.readUInt16LE(opt), 0x020b, 'PE32+ Magic == 0x020B');
  assert.equal(pe.readUInt32LE(opt + 16), 0x1000, 'AddressOfEntryPoint == 0x1000');
  assert.equal(pe.readUInt16LE(opt + 68), 10, 'Subsystem == 10 (EFI_APPLICATION)');

  let wxSections = 0;
  let textRawOff = -1;
  for (let i = 0; i < numSections; i++) {
    const sh = opt + optSize + i * 40;
    const name = pe.subarray(sh, sh + 8).toString('ascii').replace(/\0+$/, '');
    const rawPtr = pe.readUInt32LE(sh + 20);
    const chars = pe.readUInt32LE(sh + 36);
    const isW = (chars & 0x80000000) !== 0;
    const isX = (chars & 0x20000000) !== 0;
    if (isW && isX) wxSections++;
    if (name === '.text') {
      assert.equal(chars >>> 0, 0x60000020, '.text strictly CODE|EXECUTE|READ (no WRITE)');
      textRawOff = rawPtr;
    } else if (name === '.data') {
      assert.equal(chars >>> 0, 0xc0000040, '.data strictly INITIALIZED_DATA|READ|WRITE (no EXECUTE)');
    }
  }
  assert.equal(wxSections, 0, '0 W+X PE32+ sections');
  assert.ok(textRawOff >= 0, '.text section found');

  const embeddedKernel = pe.subarray(textRawOff + 0x100, textRawOff + 0x100 + EXPECTED_CORE_KERNEL_LEN);
  const embeddedSha256 = crypto.createHash('sha256').update(embeddedKernel).digest('hex');
  return {
    pe_size_bytes: pe.length,
    wx_sections: wxSections,
    embedded_kernel_bytes: embeddedKernel.length,
    embedded_kernel_sha256: embeddedSha256,
    pe_sha256: crypto.createHash('sha256').update(pe).digest('hex'),
  };
}

class OvmfUefiVmSession {
  constructor(espDir) {
    this.serialBuf = '';
    this.stderrBuf = '';
    this.readPos = 0;
    this.exited = false;
    this.waiters = [];
    this.tBootStart = process.hrtime.bigint();

    this.proc = spawn(
      QEMU_BIN,
      [
        '-machine',
        'q35,accel=kvm',
        '-cpu',
        'host',
        '-m',
        '256M',
        '-drive',
        `if=pflash,format=raw,readonly=on,file=${OVMF_CODE_FD}`,
        '-drive',
        `format=raw,file=fat:rw:${espDir}`,
        '-nographic',
        '-no-reboot',
        '-monitor',
        'none',
        '-serial',
        'stdio',
        '-net',
        'none',
      ],
      { stdio: ['pipe', 'pipe', 'pipe'] },
    );

    this.proc.stdout.setEncoding('utf8');
    this.proc.stdout.on('data', (chunk) => {
      this.serialBuf += chunk;
      this._wakeWaiters();
    });

    this.proc.stderr.setEncoding('utf8');
    this.proc.stderr.on('data', (chunk) => {
      this.stderrBuf += chunk;
    });

    this.exitPromise = new Promise((resolve) => {
      this.proc.on('close', (code, signal) => {
        this.exited = true;
        this._wakeWaiters();
        resolve({ code: code ?? -1, signal: signal || null });
      });
    });
  }

  _wakeWaiters() {
    const remaining = [];
    for (const w of this.waiters) {
      if (w.check()) {
        clearTimeout(w.timer);
        w.resolve();
      } else if (this.exited && !w.allowExit) {
        clearTimeout(w.timer);
        w.reject(
          new Error(
            `OVMF UEFI VM exited early while waiting for ${w.desc}\nSERIAL:\n${this.serialBuf}\nSTDERR:\n${this.stderrBuf}`,
          ),
        );
      } else {
        remaining.push(w);
      }
    }
    this.waiters = remaining;
  }

  waitUntil(desc, check, timeoutMs = 20000, allowExit = false) {
    if (check()) return Promise.resolve();
    return new Promise((resolve, reject) => {
      const entry = {
        desc,
        check,
        allowExit,
        resolve,
        reject,
        timer: setTimeout(() => {
          const idx = this.waiters.indexOf(entry);
          if (idx >= 0) this.waiters.splice(idx, 1);
          reject(
            new Error(
              `OVMF UEFI VM timed out after ${timeoutMs}ms waiting for ${desc}\nSERIAL:\n${this.serialBuf}\nSTDERR:\n${this.stderrBuf}`,
            ),
          );
        }, timeoutMs),
      };
      this.waiters.push(entry);
    });
  }

  async waitForBootBanner(timeoutMs = 20000) {
    await this.waitUntil(
      'OVMF UEFI boot banner + noble> prompt',
      () =>
        this.serialBuf.includes(EXPECTED_BOOT_BANNER) &&
        this.serialBuf.includes('noble> ', this.serialBuf.indexOf(EXPECTED_BOOT_BANNER)),
      timeoutMs,
    );
    const bootMs = Number((Number(process.hrtime.bigint() - this.tBootStart) / 1e6).toFixed(3));
    const bannerIdx = this.serialBuf.indexOf(EXPECTED_BOOT_BANNER);
    const promptIdx = this.serialBuf.indexOf('noble> ', bannerIdx);
    const banner = this.serialBuf.slice(bannerIdx, promptIdx).replace(/\r\n/g, '\n').trim();
    this.readPos = promptIdx + 'noble> '.length;
    return { bootMs, banner };
  }

  async execSerial(cmd, timeoutMs = 10000) {
    const startPos = this.readPos;
    this.proc.stdin.write(`${cmd}\n`);
    await this.waitUntil(
      `serial prompt after "${cmd}"`,
      () => this.serialBuf.indexOf('noble> ', startPos) >= 0,
      timeoutMs,
    );
    const promptIdx = this.serialBuf.indexOf('noble> ', startPos);
    const out = this.serialBuf.slice(startPos, promptIdx).replace(/\r\n/g, '\n').trim();
    this.readPos = promptIdx + 'noble> '.length;
    return out;
  }

  async shutdownViaSerial(timeoutMs = 10000) {
    const startPos = this.readPos;
    this.proc.stdin.write('shutdown\n');
    const exit = await Promise.race([
      this.exitPromise,
      new Promise((_, rej) =>
        setTimeout(
          () =>
            rej(
              new Error(
                `OVMF UEFI VM shutdown timed out after ${timeoutMs}ms\nSERIAL:\n${this.serialBuf}\nSTDERR:\n${this.stderrBuf}`,
              ),
            ),
          timeoutMs,
        ),
      ),
    ]);
    await this.close();
    const tail = this.serialBuf.slice(startPos).replace(/\r\n/g, '\n').trim();
    return { exit, tail };
  }

  async close() {
    try {
      this.proc.stdin.end();
    } catch {}
    if (!this.exited) {
      try {
        this.proc.kill('SIGKILL');
      } catch {}
      await this.exitPromise;
    }
  }
}

// ============================================================================
// Independent Pure-JS Reference Model: `os_nvme_queue_exec`
// ============================================================================

function refNvmeQueueExec(nvme, io, opBig) {
  const op = BigInt.asUintN(64, opBig);
  const qsize = readU64LE(nvme, 0);
  if (qsize !== 16n) return -95n;

  if (op === 1n) {
    const opcode = readU64LE(io, 0);
    const nsid = readU64LE(io, 8);
    const slba = readU64LE(io, 16);
    const nlb = readU64LE(io, 24);
    const prp1 = readU64LE(io, 32);
    const maxLba = readU64LE(nvme, 32);

    if (
      opcode > 2n ||
      nsid !== 1n ||
      (prp1 & 4095n) !== 0n ||
      nlb < 1n ||
      nlb > 8n ||
      slba > maxLba ||
      nlb > maxLba - slba
    ) {
      return -95n;
    }

    const sub0 = readU64LE(nvme, 40);
    const cmp0 = readU64LE(nvme, 48);
    const inflight = (sub0 - cmp0) & U64_MASK;
    if (inflight >= 16n) return -97n;

    const sqTail = readU64LE(nvme, 8);
    const slot = Number(sqTail & 15n);
    const sqOff = 64 + slot * 64;
    const cid = sub0 & 0xffffn;
    const cdw0 = Number(((cid << 16n) | opcode) & 0xffffffffn);
    const cdw12 = Number((nlb - 1n) & 0xffffffffn);

    writeU32LE(nvme, sqOff + 0, cdw0);
    writeU32LE(nvme, sqOff + 4, Number(nsid & 0xffffffffn));
    writeU64LE(nvme, sqOff + 8, 0n);
    writeU64LE(nvme, sqOff + 16, 0n);
    writeU64LE(nvme, sqOff + 24, prp1);
    writeU64LE(nvme, sqOff + 32, 0n);
    writeU64LE(nvme, sqOff + 40, slba);
    writeU32LE(nvme, sqOff + 48, cdw12);
    writeU32LE(nvme, sqOff + 52, 0);
    writeU64LE(nvme, sqOff + 56, 0n);

    const newTail = (sqTail + 1n) & 15n;
    writeU64LE(nvme, 8, newTail);
    writeU64LE(nvme, 40, (sub0 + 1n) & U64_MASK);
    writeU64LE(io, 40, cid);
    writeU64LE(io, 48, newTail);
    return 0n;
  }

  if (op === 2n) {
    const cqHead = readU64LE(nvme, 16);
    const cqPhase = readU64LE(nvme, 24);
    const cslot = Number(cqHead & 15n);
    const cqOff = 1088 + cslot * 16;
    const cCid = BigInt(readU16LE(nvme, cqOff + 12));
    const cStat = BigInt(readU16LE(nvme, cqOff + 14));
    const phaseBit = cStat & 1n;
    if (phaseBit !== cqPhase) return 1n;

    const newHead = (cqHead + 1n) & 15n;
    const newPhase = newHead === 0n ? cqPhase ^ 1n : cqPhase;
    writeU64LE(nvme, 16, newHead);
    writeU64LE(nvme, 24, newPhase);
    writeU64LE(nvme, 48, (readU64LE(nvme, 48) + 1n) & U64_MASK);
    writeU64LE(io, 32, cCid);
    writeU64LE(io, 40, newHead);
    writeU64LE(io, 48, newPhase);

    const statusField = cStat >> 1n;
    if (statusField !== 0n) return -96n;
    return 0n;
  }

  return -95n;
}

// ============================================================================
// Main 3-Stage Runner
// ============================================================================

async function main() {
  const nobleLowerBin = resolveBin('noble-lower');
  const noblePccBin = resolveBin('noble-pcc');
  assert.ok(fs.existsSync(QEMU_BIN), `Missing QEMU binary at ${QEMU_BIN}`);
  assert.ok(fs.existsSync(OVMF_CODE_FD), `Missing EDK2/OVMF firmware at ${OVMF_CODE_FD}`);
  assert.ok(fs.existsSync(NVME_SSA_PATH), `Missing NVMe kernel at ${NVME_SSA_PATH}`);

  fs.mkdirSync(OLEAN_DIR, { recursive: true });
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-r4-uefi-'));
  const espDir = path.join(tmpDir, 'esp');
  const efiBootDir = path.join(espDir, 'EFI', 'BOOT');
  fs.mkdirSync(efiBootDir, { recursive: true });
  const efiPath = path.join(efiBootDir, 'BOOTX64.EFI');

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
  const mappedRegions = [];

  function mmapOrThrow(len, prot) {
    const p = libc.symbols.mmap(0n, BigInt(len), prot, 0x22 /* MAP_PRIVATE|MAP_ANONYMOUS */, -1, 0n);
    assert.notEqual(p, 0xffffffffffffffffn, `mmap(${len}) failed`);
    mappedRegions.push({ ptr: p, len: BigInt(len) });
    return p;
  }

  function allocGuarded(byteLen, align) {
    assert.ok(byteLen <= 4096);
    const base = mmapOrThrow(3 * 4096, 3 /* PROT_READ|PROT_WRITE */);
    assert.equal(libc.symbols.mprotect(base, 4096n, 0 /* PROT_NONE */), 0);
    assert.equal(libc.symbols.mprotect(base + 8192n, 4096n, 0 /* PROT_NONE */), 0);
    const dataPtr = align === 'hi' ? base + 4096n + BigInt(4096 - byteLen) : base + 4096n;
    const u8 = new Uint8Array(toArrayBuffer(Number(dataPtr), 0, byteLen));
    return { base, ptr: dataPtr, u8, align };
  }

  function mapVerifiedWxPage(verifiedCodeBuf) {
    assert.ok(verifiedCodeBuf.length > 0 && verifiedCodeBuf.length <= 4096);
    const codePage = mmapOrThrow(4096, 3);
    const codeU8 = new Uint8Array(toArrayBuffer(Number(codePage), 0, 4096));
    codeU8.fill(0xcc);
    codeU8.set(verifiedCodeBuf, 0);
    assert.equal(libc.symbols.mprotect(codePage, 4096n, 5 /* PROT_READ|PROT_EXEC */), 0);
    return new CFunction({
      ptr: Number(codePage),
      args: [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    });
  }

  let vm = null;
  try {
    // ========================================================================
    // Stage 1: Zero-C11 `--uefi` PE32+ Build + Live EDK2/OVMF UEFI Boot
    // ========================================================================
    console.log('\n=== [Stage 1] Zero-C11 `--uefi` BOOTX64.EFI + Live EDK2/OVMF UEFI Boot ===');
    const uefiBuildRes = runCmd(nobleLowerBin, [
      'build-pure-noble-os',
      '--uefi',
      '--out',
      efiPath,
    ]);
    assert.equal(
      uefiBuildRes.status,
      0,
      `build-pure-noble-os --uefi failed:\n${uefiBuildRes.stderr}\n${uefiBuildRes.stdout}`,
    );
    const uefiBuildJson = parseJsonStrict(uefiBuildRes.stdout, 'build-pure-noble-os --uefi');
    assert.equal(uefiBuildJson.built, true);
    assert.equal(uefiBuildJson.c_lines, 0);
    assert.equal(uefiBuildJson.clang_invocations, 0);
    assert.equal(uefiBuildJson.lld_invocations, 0);
    assert.equal(uefiBuildJson.zero_wx_segments, true);
    assert.equal(uefiBuildJson.raw_linked_text_blake3, EXPECTED_CORE_KERNEL_BLAKE3);
    const peAudit = auditUefiPe32PlusJs(efiPath);
    console.log(
      `[Stage 1a PASS] BOOTX64.EFI built (0 C11/Clang/lld): pe=${peAudit.pe_size_bytes} B | efi_main=${uefiBuildJson.trampoline_bytes} B | verified_kernel=${uefiBuildJson.verified_noble_os_bytes} B (${uefiBuildJson.verified_code_pct.toFixed(2)}%) | wx_sections=${peAudit.wx_sections} | ${uefiBuildRes.wall_ms} ms`,
    );

    vm = new OvmfUefiVmSession(espDir);
    const { bootMs, banner } = await vm.waitForBootBanner(25000);
    assert.ok(banner.includes(EXPECTED_BOOT_BANNER), `Missing boot banner: ${banner}`);

    const helpOut = await vm.execSerial('help');
    assert.ok(helpOut.length > 0, 'help output non-empty');

    const setOut = await vm.execSerial('set uefikey baremetal_ok');
    assert.ok(setOut.includes('KV_OK') || setOut.includes('OK'), `unexpected set out: ${setOut}`);

    const getOut = await vm.execSerial('get uefikey');
    assert.ok(getOut.includes('KV_OK baremetal_ok'), `expected KV_OK baremetal_ok, got: ${getOut}`);

    const spawnOut = await vm.execSerial('spawn');
    assert.ok(spawnOut.includes('SIP') || spawnOut.includes('OK'), `unexpected spawn out: ${spawnOut}`);

    const stepOut = await vm.execSerial('step');
    assert.ok(stepOut.includes('SIP') || stepOut.includes('OK'), `unexpected step out: ${stepOut}`);

    const hotswapOut = await vm.execSerial('hotswap escalate');
    assert.ok(
      hotswapOut.includes('ERR_HOTSWAP_ESCALATION'),
      `expected ERR_HOTSWAP_ESCALATION, got: ${hotswapOut}`,
    );

    const { exit: shutdownExit, tail: shutdownTail } = await vm.shutdownViaSerial(10000);
    vm = null;
    assert.equal(shutdownExit.code, 0, `expected clean QEMU/OVMF exit rc==0, got ${shutdownExit.code}`);
    assert.equal(shutdownExit.signal, null, `expected null exit signal, got ${shutdownExit.signal}`);
    assert.ok(
      shutdownTail.includes('NOBLE_UEFI_SHUTDOWN'),
      `expected NOBLE_UEFI_SHUTDOWN marker, got: ${shutdownTail}`,
    );

    console.log(
      `[Stage 1b PASS] LIVE EDK2/OVMF UEFI BOOT PASSED! boot=${bootMs} ms | get uefikey="${getOut}" | hotswap="${hotswapOut}" | shutdown=NOBLE_UEFI_SHUTDOWN rc=${shutdownExit.code}`,
    );

    // ========================================================================
    // Stage 2: Compile + Prove `kernels/os/os_nvme_queue.nssa` (<= 4096 B)
    // ========================================================================
    console.log('\n=== [Stage 2] Compile & Prove `kernels/os/os_nvme_queue.nssa` (0 Clang, <= 4096 B) ===');
    const elfPath = path.join(tmpDir, 'os_nvme_queue_exec.so');
    const witnessPath = path.join(tmpDir, 'os_nvme_queue_exec.witness.json');
    const binPath = path.join(tmpDir, 'os_nvme_queue_exec.bin');
    const tamperedElfPath = path.join(tmpDir, 'os_nvme_queue_exec.tampered.so');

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
    assert.equal(
      compRes.status,
      0,
      `compile-store-world failed:\n${compRes.stderr}\n${compRes.stdout}`,
    );
    const compJson = parseJsonStrict(compRes.stdout, 'compile-store-world os_nvme_queue');
    assert.equal(compJson.status, 'ok');
    const art = compJson.artifact;
    assert.equal(art.fn_name, 'os_nvme_queue_exec');
    assert.equal(art.call_site_count, 0);
    assert.ok(
      art.linked_text_len > 0 && art.linked_text_len <= 4096,
      `os_nvme_queue_exec text ${art.linked_text_len} B exceeds 4096 B page`,
    );
    const rawBin = fs.readFileSync(binPath);
    assert.equal(rawBin.length, art.linked_text_len);
    console.log(
      `[Stage 2a PASS] os_nvme_queue_exec compiled: text=${art.linked_text_len} B (<= 4096 B) | stmts=${art.stmt_count} | stack=${art.static_stack_bound_bytes} B | raw_b3=${art.raw_linked_text_blake3.slice(0, 16)}... | ${compRes.wall_ms} ms`,
    );

    const pccRes = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--ssa',
      NVME_SSA_PATH,
      '--elf',
      elfPath,
      '--witness',
      witnessPath,
      '--olean-dir',
      OLEAN_DIR,
      '--independent-kernel',
    ]);
    assert.equal(
      pccRes.status,
      0,
      `verify-store-world-pcc failed:\n${pccRes.stderr}\n${pccRes.stdout}`,
    );
    const pccJson = parseJsonStrict(pccRes.stdout, 'verify-store-world-pcc os_nvme_queue');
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

    const pinsCsv = Object.entries(pccJson.authenticated_base_olean_pins || {})
      .map(([mod, hex]) => `${mod}=${hex}`)
      .join(',');
    assert.ok(pinsCsv.length > 0);

    // 1-bit ELF tamper negative control
    const origElf = fs.readFileSync(elfPath);
    const textPos = origElf.indexOf(rawBin);
    assert.ok(textPos >= 0);
    const tamperedElf = Buffer.from(origElf);
    const flipOff = Math.floor(rawBin.length / 2);
    tamperedElf[textPos + flipOff] ^= 0x01;
    fs.writeFileSync(tamperedElfPath, tamperedElf);

    const negRes = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--ssa',
      NVME_SSA_PATH,
      '--elf',
      tamperedElfPath,
      '--witness',
      witnessPath,
      '--olean-dir',
      OLEAN_DIR,
      '--require-pinned-oleans',
      '--expected-olean-blake3',
      pinsCsv,
      '--independent-kernel',
    ]);
    assert.notEqual(negRes.status, 0, '1-bit tampered ELF must fail closed');
    const negJson = parseJsonStrict(negRes.stdout, 'tampered verify-store-world-pcc');
    assert.equal(negJson.verified, false);
    assert.equal(negJson.error_code, 'E_PCC_SW_BYTES_MISMATCH');

    console.log(
      `[Stage 2b PASS] Lean 4.35 + nanoda_bin (8 MiB) + leanchecker-paranoid --fresh VERIFIED | axioms=${JSON.stringify(pccJson.axioms)} | lean=${pccJson.lean_ms} ms | nanoda=${pccJson.independent_kernel_recheck.nanoda_ms} ms | paranoid=${pccJson.independent_kernel_recheck.leanchecker_paranoid_ms} ms | tamper=${negJson.error_code}`,
    );

    // ========================================================================
    // Stage 3: 5,000 Live AMD Zen 5 `PROT_NONE` Guarded Calls on `os_nvme_queue_exec`
    // ========================================================================
    console.log('\n=== [Stage 3] 5,000 Live AMD Zen 5 `PROT_NONE` Calls on `os_nvme_queue_exec` ===');
    const nvmeFn = mapVerifiedWxPage(verifiedCodeBuf);
    const nvmeLo = allocGuarded(4096, 'lo');
    const nvmeHi = allocGuarded(4096, 'hi');
    const ioLo = allocGuarded(64, 'lo');
    const ioHi = allocGuarded(64, 'hi');

    const refNvme = new Uint8Array(4096);
    const refIo = new Uint8Array(64);
    const rng = new SplitMix64(0x4e564d45_5234_2026n);

    // Initialize valid NVMe queue state (qsize=16, cq_phase=1, max_lba=65536)
    writeU64LE(refNvme, 0, 16n);
    writeU64LE(refNvme, 8, 0n);
    writeU64LE(refNvme, 16, 0n);
    writeU64LE(refNvme, 24, 1n);
    writeU64LE(refNvme, 32, 65536n);
    writeU64LE(refNvme, 40, 0n);
    writeU64LE(refNvme, 48, 0n);

    const stats = {
      total_calls: 0,
      submit_ok: 0,
      submit_prp_unaligned_neg95: 0,
      submit_lba_overflow_neg95: 0,
      submit_other_bad_neg95: 0,
      poll_ok: 0,
      poll_phase_wraps: 0,
      poll_no_cqe_1: 0,
      poll_io_error_neg96: 0,
      mismatches: 0,
    };

    const tFuzz0 = performance.now();
    const TOTAL_CALLS = 5000;

    function runOneCall(opBig, argBig = 0n) {
      const useHi = (stats.total_calls & 1) === 1;
      const gNvme = useHi ? nvmeHi : nvmeLo;
      const gIo = useHi ? ioHi : ioLo;
      gNvme.u8.set(refNvme);
      gIo.u8.set(refIo);

      const snapNvme = new Uint8Array(refNvme);
      const snapIo = new Uint8Array(refIo);

      const gotRc = BigInt(nvmeFn.ptr ? nvmeFn(gNvme.ptr, gIo.ptr, opBig, argBig) : 0n);
      const expRc = refNvmeQueueExec(refNvme, refIo, opBig);

      if (gotRc !== expRc || Buffer.compare(gNvme.u8, refNvme) !== 0 || Buffer.compare(gIo.u8, refIo) !== 0) {
        stats.mismatches++;
        throw new Error(
          `NVMe mismatch at call #${stats.total_calls}: op=${opBig} gotRc=${gotRc} expRc=${expRc}`,
        );
      }
      if (expRc === -95n || expRc === -97n || expRc === 1n) {
        assert.equal(Buffer.compare(gNvme.u8, snapNvme), 0, 'rejected call must not mutate %nvme');
        assert.equal(Buffer.compare(gIo.u8, snapIo), 0, 'rejected call must not mutate %io');
      }
      stats.total_calls++;
      return expRc;
    }

    // Directed edge cases first:
    // 1. 4 KiB PRP alignment checks (bits 0..11 nonzero)
    for (const badPrp of [1n, 7n, 512n, 4095n, 0x100001n, 0xdeadbeefn]) {
      refIo.fill(0);
      writeU64LE(refIo, 0, 2n); // READ
      writeU64LE(refIo, 8, 1n); // nsid
      writeU64LE(refIo, 16, 100n); // slba
      writeU64LE(refIo, 24, 4n); // nlb
      writeU64LE(refIo, 32, badPrp);
      assert.equal(runOneCall(1n), -95n);
      stats.submit_prp_unaligned_neg95++;
    }

    // 2. LBA overflow checks (including u64 wraparound!)
    for (const [slba, nlb] of [
      [65536n, 1n],
      [65530n, 7n],
      [0xfffffffffffffffcn, 8n],
      [0xffffffffffffffffn, 1n],
    ]) {
      refIo.fill(0);
      writeU64LE(refIo, 0, 1n); // WRITE
      writeU64LE(refIo, 8, 1n);
      writeU64LE(refIo, 16, slba);
      writeU64LE(refIo, 24, nlb);
      writeU64LE(refIo, 32, 0x200000n);
      assert.equal(runOneCall(1n), -95n);
      stats.submit_lba_overflow_neg95++;
    }

    // 3. Full 40-entry CQ phase-bit wraparound sweep (crosses 16-entry boundary twice: 1->0->1)
    for (let k = 0; k < 40; k++) {
      // Submit a valid command
      refIo.fill(0);
      writeU64LE(refIo, 0, BigInt(k % 3));
      writeU64LE(refIo, 8, 1n);
      writeU64LE(refIo, 16, BigInt(k * 8));
      writeU64LE(refIo, 24, BigInt((k % 8) + 1));
      writeU64LE(refIo, 32, BigInt((0x100 + k) * 4096));
      assert.equal(runOneCall(1n), 0n);
      stats.submit_ok++;
      const cid = Number(readU64LE(refIo, 40));

      // Before device posts CQE, poll must return 1 (NVME_NO_CQE)
      const headBefore = Number(readU64LE(refNvme, 16));
      const phaseBefore = Number(readU64LE(refNvme, 24));
      const cqeOff = 1088 + headBefore * 16;
      writeU16LE(refNvme, cqeOff + 12, cid);
      writeU16LE(refNvme, cqeOff + 14, phaseBefore ^ 1); // wrong phase
      assert.equal(runOneCall(2n), 1n);
      stats.poll_no_cqe_1++;

      // P1-11: Device posts IO error (status_field != 0, matching phase) -> MUST return -96 AND advance cq_head + completed!
      const cmpBeforeErr = readU64LE(refNvme, 48);
      writeU16LE(refNvme, cqeOff + 14, ((0x04 << 1) | phaseBefore) & 0xffff);
      assert.equal(runOneCall(2n), -96n);
      assert.equal(Number(readU64LE(refNvme, 16)), (headBefore + 1) & 15, 'failed CQE MUST advance cq_head!');
      assert.equal(readU64LE(refNvme, 48), cmpBeforeErr + 1n, 'failed CQE MUST increment completed (decrement inflight)!');
      stats.poll_io_error_neg96++;
      if (readU64LE(refNvme, 16) === 0n) {
        assert.equal(Number(readU64LE(refNvme, 24)), phaseBefore ^ 1);
        stats.poll_phase_wraps++;
      }

      // Submit a second command and post valid CQE (status_field == 0, matching phase) -> must return 0 & wrap phase on head==0
      refIo.fill(0);
      writeU64LE(refIo, 0, BigInt(k % 3));
      writeU64LE(refIo, 8, 1n);
      writeU64LE(refIo, 16, BigInt(k * 8));
      writeU64LE(refIo, 24, BigInt((k % 8) + 1));
      writeU64LE(refIo, 32, BigInt((0x200 + k) * 4096));
      assert.equal(runOneCall(1n), 0n);
      stats.submit_ok++;
      const cid2 = Number(readU64LE(refIo, 40));
      const head2 = Number(readU64LE(refNvme, 16));
      const phase2 = Number(readU64LE(refNvme, 24));
      const cqeOff2 = 1088 + head2 * 16;
      writeU16LE(refNvme, cqeOff2 + 12, cid2);
      writeU16LE(refNvme, cqeOff2 + 14, phase2 & 1);
      assert.equal(runOneCall(2n), 0n);
      stats.poll_ok++;
      if (readU64LE(refNvme, 16) === 0n) {
        assert.equal(Number(readU64LE(refNvme, 24)), phase2 ^ 1);
        stats.poll_phase_wraps++;
      }
    }

    // P1-11 regression: SQ queue-full admission (16 inflight -> 17th submit MUST fail closed -97 with 0 mutation!)
    for (let f = 0; f < 16; f++) {
      refIo.fill(0);
      writeU64LE(refIo, 0, 2n);
      writeU64LE(refIo, 8, 1n);
      writeU64LE(refIo, 16, BigInt(f));
      writeU64LE(refIo, 24, 1n);
      writeU64LE(refIo, 32, BigInt((0x300 + f) * 4096));
      assert.equal(runOneCall(1n), 0n);
      stats.submit_ok++;
    }
    refIo.fill(0);
    writeU64LE(refIo, 0, 2n);
    writeU64LE(refIo, 8, 1n);
    writeU64LE(refIo, 16, 16n);
    writeU64LE(refIo, 24, 1n);
    writeU64LE(refIo, 32, 0x400000n);
    assert.equal(runOneCall(1n), -97n, '17th inflight submit MUST fail closed with -97 (ERR_NVME_SQ_FULL)!');
    // Drain all 16 inflight entries cleanly
    for (let f = 0; f < 16; f++) {
      const hd = Number(readU64LE(refNvme, 16));
      const ph = Number(readU64LE(refNvme, 24));
      writeU16LE(refNvme, 1088 + hd * 16 + 12, f);
      writeU16LE(refNvme, 1088 + hd * 16 + 14, ph & 1);
      assert.equal(runOneCall(2n), 0n);
      stats.poll_ok++;
    }

    // 4. Randomized fuzzing up to 5,000 total calls
    while (stats.total_calls < TOTAL_CALLS) {
      const mode = rng.nextInt(10);
      refIo.fill(0);
      if (mode < 4) {
        // Valid submit
        const opcode = BigInt(rng.nextInt(3));
        const nlb = BigInt(rng.nextInt(8) + 1);
        const slba = BigInt(rng.nextInt(65536 - Number(nlb) + 1));
        const prp1 = BigInt(rng.nextInt(0x10000) + 1) * 4096n;
        writeU64LE(refIo, 0, opcode);
        writeU64LE(refIo, 8, 1n);
        writeU64LE(refIo, 16, slba);
        writeU64LE(refIo, 24, nlb);
        writeU64LE(refIo, 32, prp1);
        const subRc = runOneCall(1n);
        assert.ok(subRc === 0n || subRc === -97n, `unexpected submit rc=${subRc}`);
        if (subRc === 0n) stats.submit_ok++;
      } else if (mode === 4) {
        // Bad PRP alignment
        writeU64LE(refIo, 0, BigInt(rng.nextInt(3)));
        writeU64LE(refIo, 8, 1n);
        writeU64LE(refIo, 16, BigInt(rng.nextInt(1000)));
        writeU64LE(refIo, 24, BigInt(rng.nextInt(8) + 1));
        writeU64LE(refIo, 32, BigInt(rng.nextInt(0x10000) * 4096 + rng.nextInt(4095) + 1));
        assert.equal(runOneCall(1n), -95n);
        stats.submit_prp_unaligned_neg95++;
      } else if (mode === 5) {
        // Bad LBA overflow or other invalid submit param
        const kind = rng.nextInt(4);
        writeU64LE(refIo, 0, kind === 0 ? BigInt(3 + rng.nextInt(5)) : BigInt(rng.nextInt(3)));
        writeU64LE(refIo, 8, kind === 1 ? BigInt(rng.nextInt(2) === 0 ? 0 : 2) : 1n);
        writeU64LE(refIo, 16, kind === 2 ? BigInt(65536 + rng.nextInt(100)) : 10n);
        writeU64LE(refIo, 24, kind === 3 ? BigInt(rng.nextInt(2) === 0 ? 0 : 9) : 4n);
        writeU64LE(refIo, 32, 0x40000n);
        assert.equal(runOneCall(1n), -95n);
        if (kind === 2) stats.submit_lba_overflow_neg95++;
        else stats.submit_other_bad_neg95++;
      } else if (mode < 8) {
        // Valid poll CQ
        const head = Number(readU64LE(refNvme, 16));
        const phase = Number(readU64LE(refNvme, 24));
        const cqeOff = 1088 + head * 16;
        writeU16LE(refNvme, cqeOff + 12, rng.nextInt(65536));
        writeU16LE(refNvme, cqeOff + 14, phase & 1);
        assert.equal(runOneCall(2n), 0n);
        stats.poll_ok++;
        if (readU64LE(refNvme, 16) === 0n) stats.poll_phase_wraps++;
      } else if (mode === 8) {
        // Poll NO_CQE (phase mismatch)
        const head = Number(readU64LE(refNvme, 16));
        const phase = Number(readU64LE(refNvme, 24));
        const cqeOff = 1088 + head * 16;
        writeU16LE(refNvme, cqeOff + 14, (phase ^ 1) & 1);
        assert.equal(runOneCall(2n), 1n);
        stats.poll_no_cqe_1++;
      } else {
        // Poll IO error (-96)
        const head = Number(readU64LE(refNvme, 16));
        const phase = Number(readU64LE(refNvme, 24));
        const cqeOff = 1088 + head * 16;
        const errCode = rng.nextInt(0x7fff) + 1;
        writeU16LE(refNvme, cqeOff + 14, ((errCode << 1) | (phase & 1)) & 0xffff);
        assert.equal(runOneCall(2n), -96n);
        stats.poll_io_error_neg96++;
      }
    }

    const fuzzMs = Number((performance.now() - tFuzz0).toFixed(3));
    assert.equal(stats.total_calls, TOTAL_CALLS);
    assert.equal(stats.mismatches, 0);
    assert.ok(stats.poll_phase_wraps >= 10, 'must exercise multiple CQ 16-entry phase wraparounds');

    console.log(
      `[Stage 3 PASS] ${stats.total_calls} live AMD Zen 5 PROT_NONE calls in ${fuzzMs} ms | submit_ok=${stats.submit_ok} | prp_neg95=${stats.submit_prp_unaligned_neg95} | lba_neg95=${stats.submit_lba_overflow_neg95} | poll_ok=${stats.poll_ok} (wraps=${stats.poll_phase_wraps}) | no_cqe=${stats.poll_no_cqe_1} | io_err_neg96=${stats.poll_io_error_neg96} | mismatches=0 | sigsegv=0`,
    );

    // ========================================================================
    // Write Committed Receipt (ZERO host-local paths!)
    // ========================================================================
    const receipt = {
      milestone: 'R4-TRACK2-UEFI-OVMF-NVME',
      status: 'passed',
      cpu_model: getCpuModel(),
      stage1_live_ovmf_uefi_boot: {
        c_lines: 0,
        clang_invocations: 0,
        lld_invocations: 0,
        pe_size_bytes: peAudit.pe_size_bytes,
        efi_main_bytes: uefiBuildJson.trampoline_bytes,
        verified_kernel_bytes: uefiBuildJson.verified_noble_os_bytes,
        verified_code_pct: Number(uefiBuildJson.verified_code_pct.toFixed(4)),
        wx_sections: peAudit.wx_sections,
        raw_linked_text_blake3: uefiBuildJson.raw_linked_text_blake3,
        embedded_kernel_sha256: peAudit.embedded_kernel_sha256,
        pe_sha256: peAudit.pe_sha256,
        firmware: 'EDK2/OVMF x86_64 (QEMU 11.1.2 KVM)',
        uefi_boot_ms: bootMs,
        boot_banner: banner,
        interactive_commands: {
          help_ok: helpOut.length > 0,
          set_uefikey: setOut,
          get_uefikey: getOut,
          spawn: spawnOut,
          step: stepOut,
          hotswap_escalate: hotswapOut,
          shutdown_marker: 'NOBLE_UEFI_SHUTDOWN',
        },
        clean_vm_exit_rc: shutdownExit.code,
      },
      stage2_nvme_queue_pcc: {
        ssa_source: 'kernels/os/os_nvme_queue.nssa',
        fn_name: art.fn_name,
        text_bytes: art.linked_text_len,
        fits_single_4k_wx_page: art.linked_text_len <= 4096,
        stmt_count: art.stmt_count,
        static_stack_bound_bytes: art.static_stack_bound_bytes,
        ssa_blake3: art.ssa_blake3,
        raw_linked_text_blake3: art.raw_linked_text_blake3,
        trust_model: pccJson.trust_model,
        axioms: pccJson.axioms,
        zero_sorry: true,
        lean_ms: pccJson.lean_ms,
        nanoda_passed: pccJson.independent_kernel_recheck.nanoda_passed,
        nanoda_stack_size_bytes: pccJson.independent_kernel_recheck.nanoda_stack_size_bytes,
        nanoda_ms: pccJson.independent_kernel_recheck.nanoda_ms,
        leanchecker_paranoid_passed: pccJson.independent_kernel_recheck.leanchecker_paranoid_passed,
        leanchecker_paranoid_ms: pccJson.independent_kernel_recheck.leanchecker_paranoid_ms,
        pcc_wall_ms: pccRes.wall_ms,
        tamper_negative_control: {
          bit_flip_offset_in_text: flipOff,
          rejected: !negJson.verified,
          error_code: negJson.error_code,
        },
      },
      stage3_zen5_prot_none_fuzz: {
        calls: stats.total_calls,
        wall_ms: fuzzMs,
        mismatches: stats.mismatches,
        sigsegv: 0,
        submit_ok: stats.submit_ok,
        submit_prp_unaligned_neg95: stats.submit_prp_unaligned_neg95,
        submit_lba_overflow_neg95: stats.submit_lba_overflow_neg95,
        submit_other_bad_neg95: stats.submit_other_bad_neg95,
        poll_ok: stats.poll_ok,
        poll_phase_wraps: stats.poll_phase_wraps,
        poll_no_cqe_1: stats.poll_no_cqe_1,
        poll_io_error_neg96: stats.poll_io_error_neg96,
      },
    };

    const receiptStr = `${JSON.stringify(receipt, null, 2)}\n`;
    assert.ok(
      !receiptStr.includes('/home/') && !receiptStr.includes('/Users/') && !receiptStr.includes('/tmp/'),
      'Receipt MUST contain zero host-local paths',
    );
    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptStr);
      console.log(`\n[RECEIPT WRITTEN] verification/gpu-lower/receipts/r4-uefi-nvme-receipt.json`);
    }
    console.log('\n[ALL 3 STAGES PASSED] R4 Track 2 (Live EDK2/OVMF UEFI + Pure-.nssa NVMe 1.4 Queue) GREEN!');
  } finally {
    if (vm) await vm.close();
    for (const r of mappedRegions) {
      try {
        libc.symbols.munmap(r.ptr, r.len);
      } catch {}
    }
    try {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    } catch {}
  }
}

await main();
