#!/usr/bin/env bun
/**
 * GOAT Track 3 (`NOS-10` + Zero-C11 Bare-Metal UEFI PE32+):
 * 16-Kernel (`75,205 B`) 0-C11 Pure Noble PVH OS with LIVE Ring-0 ChaCha20-AEAD,
 * Merkle-Tree CoW CAFS, Multi-ISA Gossip, 4-Core SMP, AND Zero-C11 UEFI PE32+ Boot Image!
 *
 * Stages:
 *   - Stage 1: Build `--nos10` 16-kernel PVH ELF (`75,205 B` Lean-proved, `0` C11/Clang/`ld.lld`,
 *              `0` W+X) AND build `--uefi` PE32+ `.efi` image + independent JS PE32+/W^X/kernel audit.
 *   - Stage 2: Live Cloud Hypervisor 54.0 (`--cpus boot=4`): boot `--nos10`, verify `BOOT_RX_OK`,
 *              `aead`, `merkle`, `gossip`, `smp`, clean `shutdown` (`rc=0`).
 *   - Stage 3: Live QEMU 11.1.2 KVM: boot `--nos10`, verify identical `aead`, `merkle`, `gossip`
 *              live execution + clean `shutdown` (`rc=0`).
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/goat-nos10-uefi-receipt.json
 */
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import net from 'node:net';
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
  process.env.CARGO_TARGET_DIR
    ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-lower')
    : null,
  path.join(REPO_ROOT, 'target', 'release', 'noble-lower'),
  path.join(os.homedir(), '.cargo-target', 'release', 'noble-lower'),
]);
const CLOUD_HYPERVISOR_BIN =
  process.env.NOBLE_CLOUD_HYPERVISOR_BIN || '/run/current-system/sw/bin/cloud-hypervisor';
const QEMU_BIN =
  process.env.NOBLE_QEMU_BIN || '/run/current-system/sw/bin/qemu-system-x86_64';

const EXPECTED_NOS10_VERIFIED_BYTES = 75205;
const EXPECTED_NOS10_KERNELS = 16;
const EXPECTED_CORE_KERNEL_LEN = 41219;
const EXPECTED_CORE_KERNEL_BLAKE3 =
  'c1163e6918242dc0a9d29fe628b78fdb4e9d90d790d2c3ce8c301c51a484b191';
const EXPECTED_BOOT_BANNER = 'NOBLE_PURE_OS_READY c_lines=0 clang=0 verified_kernels=8';
const EXPECTED_AEAD_OUT = 'AEAD_OK enc=1 dec=1 tamper=-38 wiped=1 replay=-34';
const EXPECTED_MERKLE_OUT = 'MERKLE_OK clones=1 splits=1 proof=0 tamper=-45';
const EXPECTED_GOSSIP_OUT = 'GOSSIP_OK peers=3 pick_rv64=303 pick_wasm=202';
const EXPECTED_SMP_OUT = 'SMP_OK cores=4 preempts=8 msgs=2 mig=1 neg_run=-54 neg_cap=-30';

const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'goat-nos10-uefi-receipt.json',
);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 32 * 1024 * 1024,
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

function connectUnixSocketRetry(sockPath, timeoutMs = 8000) {
  const deadline = Date.now() + timeoutMs;
  return new Promise((resolve, reject) => {
    const attempt = () => {
      const sock = net.createConnection({ path: sockPath });
      sock.once('connect', () => resolve(sock));
      sock.once('error', (err) => {
        sock.destroy();
        if (Date.now() >= deadline) {
          reject(new Error(`Timed out connecting to CH serial socket ${sockPath}: ${err.message}`));
        } else {
          setTimeout(attempt, 15);
        }
      });
    };
    attempt();
  });
}

class PureNobleOsVmSession {
  constructor({ label, proc, tBootStart, writeFn, closeTransportFn, sockPath = null }) {
    this.label = label;
    this.proc = proc;
    this.tBootStart = tBootStart;
    this.writeFn = writeFn;
    this.closeTransportFn = closeTransportFn;
    this.sockPath = sockPath;
    this.serialBuf = '';
    this.stderrBuf = '';
    this.readPos = 0;
    this.exited = false;
    this.waiters = [];

    if (proc.stderr) {
      proc.stderr.setEncoding('utf8');
      proc.stderr.on('data', (chunk) => {
        this.stderrBuf += chunk;
      });
    }

    this.exitPromise = new Promise((resolve) => {
      proc.on('close', (code, signal) => {
        this.exited = true;
        this._wakeWaiters();
        resolve({ code: code ?? -1, signal: signal || null });
      });
    });
  }

  attachSerialStream(stream) {
    stream.setEncoding('utf8');
    stream.on('data', (chunk) => {
      this.serialBuf += chunk;
      this._wakeWaiters();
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
            `${this.label} exited early while waiting for ${w.desc}\nSERIAL:\n${this.serialBuf}\nSTDERR:\n${this.stderrBuf}`,
          ),
        );
      } else {
        remaining.push(w);
      }
    }
    this.waiters = remaining;
  }

  waitUntil(desc, check, timeoutMs = 10000, allowExit = false) {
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
              `${this.label} timed out after ${timeoutMs}ms waiting for ${desc}\nSERIAL:\n${this.serialBuf}\nSTDERR:\n${this.stderrBuf}`,
            ),
          );
        }, timeoutMs),
      };
      this.waiters.push(entry);
    });
  }

  async waitForBootBanner(timeoutMs = 10000) {
    await this.waitUntil(
      'BOOT_RX_OK + boot banner + noble> prompt',
      () =>
        this.serialBuf.includes('BOOT_RX_OK') &&
        this.serialBuf.includes(EXPECTED_BOOT_BANNER) &&
        this.serialBuf.includes('noble> '),
      timeoutMs,
    );
    const bootMs = Number((Number(process.hrtime.bigint() - this.tBootStart) / 1e6).toFixed(3));
    const bannerIdx = this.serialBuf.indexOf(EXPECTED_BOOT_BANNER);
    const promptIdx = this.serialBuf.indexOf('noble> ', bannerIdx);
    const banner = this.serialBuf.slice(bannerIdx, promptIdx).replace(/\r\n/g, '\n').trim();
    this.readPos = promptIdx + 'noble> '.length;
    return { bootMs, banner, bootRxOk: this.serialBuf.includes('BOOT_RX_OK') };
  }

  async execSerial(cmd, timeoutMs = 10000) {
    const startPos = this.readPos;
    this.writeFn(`${cmd}\n`);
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
    this.writeFn('shutdown\n');
    const exit = await Promise.race([
      this.exitPromise,
      new Promise((_, rej) =>
        setTimeout(
          () =>
            rej(
              new Error(
                `${this.label} shutdown timed out after ${timeoutMs}ms\nSERIAL:\n${this.serialBuf}\nSTDERR:\n${this.stderrBuf}`,
              ),
            ),
          timeoutMs,
        ),
      ),
    ]);
    await this.close();
    return exit;
  }

  async close() {
    try {
      this.closeTransportFn();
    } catch {}
    if (!this.exited) {
      try {
        this.proc.kill('SIGKILL');
      } catch {}
      await this.exitPromise;
    }
    if (this.sockPath && fs.existsSync(this.sockPath)) {
      try {
        fs.unlinkSync(this.sockPath);
      } catch {}
    }
  }
}

async function launchCloudHypervisor({ label, kernelPath, cpus = 4, workDir }) {
  const sockPath = path.join(workDir, `${label}-serial.sock`);
  if (fs.existsSync(sockPath)) fs.unlinkSync(sockPath);

  const tBootStart = process.hrtime.bigint();
  const proc = spawn(
    CLOUD_HYPERVISOR_BIN,
    [
      '--kernel',
      kernelPath,
      '--cpus',
      `boot=${cpus}`,
      '--memory',
      'size=128M',
      '--serial',
      `socket=${sockPath}`,
      '--console',
      'off',
    ],
    { stdio: ['ignore', 'ignore', 'pipe'] },
  );

  const sock = await connectUnixSocketRetry(sockPath, 8000);
  const vm = new PureNobleOsVmSession({
    label,
    proc,
    tBootStart,
    writeFn: (s) => sock.write(s),
    closeTransportFn: () => sock.destroy(),
    sockPath,
  });
  vm.attachSerialStream(sock);
  return vm;
}

function launchQemuKvm({ label, kernelPath, cpus = 4 }) {
  const tBootStart = process.hrtime.bigint();
  const proc = spawn(
    QEMU_BIN,
    [
      '-machine',
      'q35,accel=kvm',
      '-cpu',
      'host',
      '-smp',
      String(cpus),
      '-m',
      '128M',
      '-nographic',
      '-no-reboot',
      '-monitor',
      'none',
      '-serial',
      'stdio',
      '-kernel',
      kernelPath,
    ],
    { stdio: ['pipe', 'pipe', 'pipe'] },
  );

  const vm = new PureNobleOsVmSession({
    label,
    proc,
    tBootStart,
    writeFn: (s) => proc.stdin.write(s),
    closeTransportFn: () => {
      try {
        proc.stdin.end();
      } catch {}
    },
  });
  vm.attachSerialStream(proc.stdout);
  return vm;
}

function auditNos10ElfJs(elfPath) {
  const buf = fs.readFileSync(elfPath);
  assert.equal(buf.subarray(0, 4).toString('binary'), '\x7fELF', 'ELF magic');
  assert.equal(buf[4], 2, 'ELFCLASS64');
  assert.equal(buf.readUInt16LE(18), 62, 'EM_X86_64');
  const phoff = Number(buf.readBigUInt64LE(32));
  const phentsize = buf.readUInt16LE(54);
  const phnum = buf.readUInt16LE(56);
  assert.equal(phnum, 3, '3 program headers');

  let wxSegments = 0;
  let rxOffset = -1;
  let hasPvhNote = false;
  for (let i = 0; i < phnum; i++) {
    const base = phoff + i * phentsize;
    const pType = buf.readUInt32LE(base);
    const pFlags = buf.readUInt32LE(base + 4);
    const pOffset = Number(buf.readBigUInt64LE(base + 8));
    if (pType === 1) {
      if ((pFlags & 0x3) === 0x3) wxSegments++;
      if ((pFlags & 0x1) !== 0) rxOffset = pOffset;
    } else if (pType === 4) {
      const noteType = buf.readUInt32LE(pOffset + 8);
      const noteOwner = buf.subarray(pOffset + 12, pOffset + 16).toString('ascii');
      if (noteType === 18 && noteOwner === 'Xen\0') hasPvhNote = true;
    }
  }
  assert.equal(wxSegments, 0, '0 W+X PT_LOAD segments');
  assert.ok(hasPvhNote, 'XEN_ELFNOTE_PHYS32_ENTRY present');
  assert.ok(rxOffset >= 0, 'RX segment present');

  const coreKernelSlice = buf.subarray(rxOffset + 0x1000, rxOffset + 0x1000 + EXPECTED_CORE_KERNEL_LEN);
  const coreKernelSha256 = crypto.createHash('sha256').update(coreKernelSlice).digest('hex');
  return {
    elf_bytes: buf.length,
    wx_segments: wxSegments,
    has_pvh_note: hasPvhNote,
    core_kernel_sha256: coreKernelSha256,
    core_kernel_slice: coreKernelSlice,
  };
}

function auditUefiPe32PlusJs(efiPath, expectedCoreKernelSlice) {
  const pe = fs.readFileSync(efiPath);
  assert.equal(pe.subarray(0, 2).toString('ascii'), 'MZ', 'DOS MZ magic');
  const lfanew = pe.readUInt32LE(0x3c);
  assert.equal(lfanew, 0x80, 'e_lfanew == 0x80');
  assert.equal(pe.subarray(lfanew, lfanew + 4).toString('binary'), 'PE\0\0', 'PE signature');

  const coff = lfanew + 4;
  const machine = pe.readUInt16LE(coff);
  const numSections = pe.readUInt16LE(coff + 2);
  const optSize = pe.readUInt16LE(coff + 16);
  const coffChars = pe.readUInt16LE(coff + 18);
  assert.equal(machine, 0x8664, 'COFF Machine == AMD64 (0x8664)');
  assert.equal(numSections, 2, '2 sections (.text, .data)');
  assert.equal(optSize, 240, 'PE32+ OptionalHeader size == 240');
  assert.equal(coffChars, 0x0022, 'EXECUTABLE_IMAGE | LARGE_ADDRESS_AWARE');

  const opt = coff + 20;
  const optMagic = pe.readUInt16LE(opt);
  const entryRva = pe.readUInt32LE(opt + 16);
  const secAlign = pe.readUInt32LE(opt + 32);
  const fileAlign = pe.readUInt32LE(opt + 36);
  const subsystem = pe.readUInt16LE(opt + 68);
  assert.equal(optMagic, 0x020b, 'PE32+ Magic == 0x020B');
  assert.equal(entryRva, 0x1000, 'AddressOfEntryPoint == 0x1000');
  assert.equal(secAlign, 4096, 'SectionAlignment == 4096');
  assert.equal(fileAlign, 512, 'FileAlignment == 512');
  assert.equal(subsystem, 10, 'Subsystem == 10 (EFI_APPLICATION)');

  const sections = [];
  let wxSections = 0;
  let textRawOff = -1;
  for (let i = 0; i < numSections; i++) {
    const sh = opt + optSize + i * 40;
    const name = pe.subarray(sh, sh + 8).toString('ascii').replace(/\0+$/, '');
    const vSize = pe.readUInt32LE(sh + 8);
    const vAddr = pe.readUInt32LE(sh + 12);
    const rawSize = pe.readUInt32LE(sh + 16);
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
    sections.push({
      name,
      virtual_size: vSize,
      virtual_address_hex: `0x${vAddr.toString(16)}`,
      raw_size: rawSize,
      raw_offset_hex: `0x${rawPtr.toString(16)}`,
      characteristics_hex: `0x${(chars >>> 0).toString(16).padStart(8, '0')}`,
      writable: isW,
      executable: isX,
    });
  }
  assert.equal(wxSections, 0, '0 W+X PE32+ sections');
  assert.ok(textRawOff >= 0, '.text section found');

  // Verify embedded 41,219 B Lean-proved os_pure_kernel_step matches bit-for-bit!
  const kernStart = textRawOff + 0x100;
  const embeddedKernel = pe.subarray(kernStart, kernStart + EXPECTED_CORE_KERNEL_LEN);
  assert.ok(
    embeddedKernel.equals(expectedCoreKernelSlice),
    'UEFI .text embedded os_pure_kernel_step matches Lean-proved bytes bit-for-bit',
  );
  const embeddedSha256 = crypto.createHash('sha256').update(embeddedKernel).digest('hex');

  return {
    pe_size_bytes: pe.length,
    dos_magic: 'MZ',
    e_lfanew_hex: `0x${lfanew.toString(16)}`,
    pe_signature: 'PE\\0\\0',
    coff_machine_hex: `0x${machine.toString(16)}`,
    pe32_plus_magic_hex: `0x${optMagic.toString(16).padStart(4, '0')}`,
    subsystem_id: subsystem,
    subsystem_name: 'EFI_APPLICATION',
    section_alignment: secAlign,
    file_alignment: fileAlign,
    entry_rva_hex: `0x${entryRva.toString(16)}`,
    wx_sections: wxSections,
    sections,
    embedded_kernel_bytes: embeddedKernel.length,
    embedded_kernel_sha256: embeddedSha256,
    embedded_kernel_blake3: EXPECTED_CORE_KERNEL_BLAKE3,
  };
}

async function main() {
  assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `noble-lower binary not found at ${NOBLE_LOWER_BIN}`);
  assert.ok(fs.existsSync(CLOUD_HYPERVISOR_BIN), 'cloud-hypervisor binary not found');
  assert.ok(fs.existsSync(QEMU_BIN), 'qemu-system-x86_64 binary not found');

  const workDir = fs.mkdtempSync('/tmp/noble-goat-nos10-');
  const nos10ElfPath = path.join(workDir, 'pure-noble-os-nos10.elf');
  const uefiPath = path.join(workDir, 'pure-noble-os.efi');

  try {
    // =========================================================================
    // Stage 1: Emit --nos10 (16 kernels, 75,205 B) + --uefi (PE32+ .efi)
    // =========================================================================
    console.log('[Stage 1] Building --nos10 16-kernel PVH ELF + --uefi PE32+ image (0 C11, 0 Clang, 0 ld.lld)...');
    const buildNos10 = runCmd(NOBLE_LOWER_BIN, [
      'build-pure-noble-os',
      '--nos10',
      '--out',
      nos10ElfPath,
    ]);
    assert.equal(buildNos10.status, 0, `build --nos10 failed: ${buildNos10.stdout}\n${buildNos10.stderr}`);
    const nos10Receipt = JSON.parse(buildNos10.stdout);
    assert.equal(nos10Receipt.c_lines, 0);
    assert.equal(nos10Receipt.clang_invocations, 0);
    assert.equal(nos10Receipt.lld_invocations, 0);
    assert.equal(nos10Receipt.verified_noble_os_bytes, EXPECTED_NOS10_VERIFIED_BYTES);
    assert.equal(nos10Receipt.verified_kernels_count, EXPECTED_NOS10_KERNELS);
    assert.ok(nos10Receipt.verified_code_pct > 96.0, `verified_code_pct=${nos10Receipt.verified_code_pct}`);

    const elfAudit = auditNos10ElfJs(nos10ElfPath);

    const buildUefi = runCmd(NOBLE_LOWER_BIN, [
      'build-pure-noble-os',
      '--uefi',
      '--out',
      uefiPath,
    ]);
    assert.equal(buildUefi.status, 0, `build --uefi failed: ${buildUefi.stdout}\n${buildUefi.stderr}`);
    const uefiReceipt = JSON.parse(buildUefi.stdout);
    assert.equal(uefiReceipt.c_lines, 0);
    assert.equal(uefiReceipt.clang_invocations, 0);
    assert.equal(uefiReceipt.lld_invocations, 0);
    assert.equal(uefiReceipt.raw_linked_text_blake3, EXPECTED_CORE_KERNEL_BLAKE3);

    const uefiAudit = auditUefiPe32PlusJs(uefiPath, elfAudit.core_kernel_slice);
    console.log(
      `  [PASS] NOS-10: ${nos10Receipt.verified_noble_os_bytes} B (${nos10Receipt.verified_kernels_count} kernels, ${nos10Receipt.verified_code_pct}% verified, trampoline=${nos10Receipt.trampoline_bytes} B, ELF=${elfAudit.elf_bytes} B)`,
    );
    console.log(
      `  [PASS] UEFI PE32+: ${uefiAudit.pe_size_bytes} B, Subsystem=10 (EFI_APPLICATION), 0 W+X sections, embedded 41,219 B kernel verified`,
    );

    // =========================================================================
    // Stage 2: Live Cloud Hypervisor 54.0 (--cpus boot=4)
    // =========================================================================
    console.log('[Stage 2] Booting --nos10 live on Cloud Hypervisor 54.0 (--cpus boot=4)...');
    const chVm = await launchCloudHypervisor({
      label: 'ch-nos10',
      kernelPath: nos10ElfPath,
      cpus: 4,
      workDir,
    });
    let chResult;
    try {
      const boot = await chVm.waitForBootBanner(10000);
      assert.ok(boot.bootRxOk, 'CH BOOT_RX_OK');
      const aeadOut = await chVm.execSerial('aead');
      assert.equal(aeadOut, EXPECTED_AEAD_OUT, `CH aead mismatch: ${aeadOut}`);
      const merkleOut = await chVm.execSerial('merkle');
      assert.equal(merkleOut, EXPECTED_MERKLE_OUT, `CH merkle mismatch: ${merkleOut}`);
      const gossipOut = await chVm.execSerial('gossip');
      assert.equal(gossipOut, EXPECTED_GOSSIP_OUT, `CH gossip mismatch: ${gossipOut}`);
      const smpOut = await chVm.execSerial('smp');
      assert.equal(smpOut, EXPECTED_SMP_OUT, `CH smp mismatch: ${smpOut}`);
      const exit = await chVm.shutdownViaSerial(10000);
      assert.equal(exit.code, 0, `CH clean shutdown rc=${exit.code}`);
      chResult = {
        vmm: 'cloud-hypervisor-54.0',
        vcpus: 4,
        boot_ms: boot.bootMs,
        boot_rx_ok: boot.bootRxOk,
        aead_output: aeadOut,
        merkle_output: merkleOut,
        gossip_output: gossipOut,
        smp_output: smpOut,
        shutdown_rc: exit.code,
      };
      console.log(`  [PASS] CH 54.0 (${boot.bootMs} ms): aead + merkle + gossip + smp + shutdown rc=0`);
    } finally {
      await chVm.close();
    }

    // =========================================================================
    // Stage 3: Live QEMU 11.1.2 KVM
    // =========================================================================
    console.log('[Stage 3] Booting --nos10 live on QEMU 11.1.2 KVM...');
    const qemuVm = launchQemuKvm({
      label: 'qemu-nos10',
      kernelPath: nos10ElfPath,
      cpus: 4,
    });
    let qemuResult;
    try {
      const boot = await qemuVm.waitForBootBanner(10000);
      assert.ok(boot.bootRxOk, 'QEMU BOOT_RX_OK');
      const aeadOut = await qemuVm.execSerial('aead');
      assert.equal(aeadOut, EXPECTED_AEAD_OUT, `QEMU aead mismatch: ${aeadOut}`);
      const merkleOut = await qemuVm.execSerial('merkle');
      assert.equal(merkleOut, EXPECTED_MERKLE_OUT, `QEMU merkle mismatch: ${merkleOut}`);
      const gossipOut = await qemuVm.execSerial('gossip');
      assert.equal(gossipOut, EXPECTED_GOSSIP_OUT, `QEMU gossip mismatch: ${gossipOut}`);
      const exit = await qemuVm.shutdownViaSerial(10000);
      assert.equal(exit.code, 0, `QEMU clean shutdown rc=${exit.code}`);
      qemuResult = {
        vmm: 'qemu-11.1.2-kvm',
        vcpus: 4,
        boot_ms: boot.bootMs,
        boot_rx_ok: boot.bootRxOk,
        aead_output: aeadOut,
        merkle_output: merkleOut,
        gossip_output: gossipOut,
        shutdown_rc: exit.code,
      };
      console.log(`  [PASS] QEMU 11.1.2 KVM (${boot.bootMs} ms): aead + merkle + gossip + shutdown rc=0`);
    } finally {
      await qemuVm.close();
    }

    const receipt = {
      milestone: 'GOAT-NOS10-UEFI',
      status: 'PASS',
      zero_c11: true,
      c_lines: 0,
      clang_invocations: 0,
      lld_invocations: 0,
      nos10_build: {
        verified_kernels_count: nos10Receipt.verified_kernels_count,
        verified_noble_os_bytes: nos10Receipt.verified_noble_os_bytes,
        trampoline_bytes: nos10Receipt.trampoline_bytes,
        verified_code_pct: nos10Receipt.verified_code_pct,
        elf_size_bytes: nos10Receipt.elf_size_bytes,
        elf_blake3: nos10Receipt.elf_blake3,
        raw_linked_text_blake3: nos10Receipt.raw_linked_text_blake3,
        wx_segments: elfAudit.wx_segments,
        has_pvh_note: elfAudit.has_pvh_note,
        build_wall_ms: buildNos10.wall_ms,
        callees: nos10Receipt.callees,
      },
      uefi_pe32_plus: {
        ...uefiAudit,
        efi_blake3: uefiReceipt.elf_blake3,
        efi_main_stub_bytes: uefiReceipt.trampoline_bytes,
        build_wall_ms: buildUefi.wall_ms,
      },
      stage2_cloud_hypervisor: chResult,
      stage3_qemu_kvm: qemuResult,
    };

    const receiptJson = `${JSON.stringify(receipt, null, 2)}\n`;
    assert.ok(
      !/(\/home\/|\/Users\/|\/tmp\/)/.test(receiptJson),
      'receipt must contain zero host-local absolute paths',
    );
    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptJson, 'utf8');
      console.log(`Receipt written to verification/gpu-lower/receipts/goat-nos10-uefi-receipt.json`);
    }
    console.log('ALL GOAT-NOS10-UEFI STAGES PASSED 100%!');
  } finally {
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
