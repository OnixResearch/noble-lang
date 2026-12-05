#!/usr/bin/env bun
/**
 * Milestone NOS-7 (Round 2 Track 1+3):
 * Live Crypto Mesh Auth + Noble Core Policy Firewall + True Code-Over-Wire W^X Execution
 * + 4-vCPU Cloud Hypervisor SMP inside the 0-C11 Pure Noble PVH OS!
 *
 * Stages:
 *   - Stage 1: Emit 13-kernel 0-C11 Pure Noble PVH ELF64 via `noble-lower build-pure-noble-os --nos7`
 *              and verify: c_lines=0, clang=0, lld=0, verified_noble_os_bytes=62988 (13 kernels,
 *              > 94% verified code), 0 W+X PT_LOADs, 32 IDT gates, P=0 stack guard, Code-Over-Wire
 *              staging page initially RW+NX, unseen capsule bytes absent from PT_LOAD[0].
 *   - Stage 2: Live 4-vCPU Cloud Hypervisor 54.0 (`--cpus boot=4`):
 *              (a) Verify in-guest `BOOT_RX_OK` self-hash -> `smp` 4-core Lean-proved scheduler
 *                  (`SMP_OK cores=4 preempts=8 msgs=2 mig=1 neg_run=-54 neg_cap=-30`) -> `shutdown` (`rc=0`).
 *              (b) Negative control: 1-bit tamper in `PT_LOAD[0]` `os_pure_kernel_step` fails closed
 *                  at boot with `BOOT_RX_TAMPER` before shell/VirtIO opens (`rc=0`).
 *   - Stage 3: Live 2-Node QEMU 11.1.2 KVM 0-C11 Pure Noble Mesh (`node-a` <-> `node-b` over `-netdev socket`):
 *              - Signed `mesh-tx auth-ping` -> `AUTH_PONG`
 *              - 1-bit forged MAC `mesh-tx auth-forged` -> `ERR_MESH_BAD_MAC -33`
 *              - Replayed seq `mesh-tx auth-replay` -> `ERR_MESH_REPLAY -34`
 *              - Signed `mesh-tx auth-set netk1 crypto_ok` -> `KV_OK` verified locally on `node-b`
 *              - Noble Core `os_cap_policy` firewall: cap escalation `mesh-tx auth-deny` -> `ERR_CAP_DENIED -30`,
 *                strict quota `mesh-tx auth-quota` x3 -> ALLOW, ALLOW, `ERR_RATE_LIMIT -36`
 *              - True Code-Over-Wire Mobile Compute: 1-bit tampered capsule `mesh-tx deploy-tamper` ->
 *                `ERR_CAPSULE_TAMPER -35` (staging page never marked executable); valid capsule
 *                `mesh-tx deploy` -> verified by `os_blake3_auth_exec(op=3)`, `PT[62]` flipped
 *                `RW+NX -> R+X` (`invlpg`), executed live returning `DEPLOY_EXEC_OK val=55`!
 *   - Stage 4: Verify `milestone-nos3-pure-noble-os.mjs` AND `milestone-nos4-pure-virtio-mesh.mjs`
 *              STILL PASS 100% (strict backwards compatibility).
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/nos7-crypto-cow-smp-receipt.json
 */
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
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
  process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-lower') : null,
  path.join(REPO_ROOT, 'target', 'release', 'noble-lower'),
  path.join(os.homedir(), '.cargo-target', 'release', 'noble-lower'),
]);
const CLOUD_HYPERVISOR_BIN =
  process.env.NOBLE_CLOUD_HYPERVISOR_BIN || '/run/current-system/sw/bin/cloud-hypervisor';
const QEMU_BIN =
  process.env.NOBLE_QEMU_BIN || '/run/current-system/sw/bin/qemu-system-x86_64';
const BUN_BIN = process.execPath;

const EXPECTED_NOS7_VERIFIED_BYTES = 62988;
const EXPECTED_NOS7_KERNELS = 13;
const EXPECTED_BOOT_BANNER = 'NOBLE_PURE_OS_READY c_lines=0 clang=0 verified_kernels=8';
const UNSEEN_CAPSULE_PREFIX = Buffer.from([0x48, 0x6b, 0xc7, 0x07, 0x48, 0x83, 0xc0, 0x0d, 0xc3]);
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'nos7-crypto-cow-smp-receipt.json',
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

function allocateFreeTcpPort() {
  return new Promise((resolve, reject) => {
    const srv = net.createServer();
    srv.unref();
    srv.on('error', reject);
    srv.listen(0, '127.0.0.1', () => {
      const addr = srv.address();
      const port = typeof addr === 'object' && addr ? addr.port : 0;
      srv.close(() => resolve(port));
    });
  });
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
    const startPos = this.readPos;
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
    await new Promise((r) => setTimeout(r, 25));
    const shutdownOut = this.serialBuf.slice(startPos).replace(/\r\n/g, '\n').trim();
    this.cleanupTransport();
    return { exitCode: exit.code, signal: exit.signal, shutdownOut };
  }

  cleanupTransport() {
    try {
      this.closeTransportFn();
    } catch {}
    if (this.sockPath) {
      try {
        fs.unlinkSync(this.sockPath);
      } catch {}
    }
  }

  async kill() {
    this.cleanupTransport();
    if (!this.exited && this.proc.exitCode === null) {
      this.proc.kill('SIGKILL');
      await this.exitPromise;
    }
  }
}

async function spawnCloudHypervisorSmp(elfPath, sockPath, label, cpus = 4) {
  try {
    fs.unlinkSync(sockPath);
  } catch {}
  const args = [
    '--kernel',
    elfPath,
    '--cpus',
    `boot=${cpus}`,
    '--memory',
    'size=128M',
    '--console',
    'off',
    '--serial',
    `socket=${sockPath}`,
  ];
  const tBootStart = process.hrtime.bigint();
  const proc = spawn(CLOUD_HYPERVISOR_BIN, args, { stdio: ['ignore', 'pipe', 'pipe'] });
  let sock = null;
  try {
    sock = await connectUnixSocketRetry(sockPath, 8000);
  } catch (err) {
    proc.kill('SIGKILL');
    throw err;
  }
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

function spawnQemuMeshNode({ label, elfPath, netdevArg, mac }) {
  const args = [
    '-accel',
    'kvm',
    '-cpu',
    'host',
    '-m',
    '128M',
    '-nographic',
    '-no-reboot',
    '-kernel',
    elfPath,
    '-netdev',
    netdevArg,
    '-device',
    `virtio-net-pci,disable-legacy=on,netdev=n0,mac=${mac}`,
  ];
  const tBootStart = process.hrtime.bigint();
  const proc = spawn(QEMU_BIN, args, { stdio: ['pipe', 'pipe', 'pipe'] });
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

function auditNos7ElfInJs(elfPath) {
  const buf = fs.readFileSync(elfPath);
  assert.ok(buf.length >= 64, 'ELF smaller than 64 B');
  assert.deepEqual(Array.from(buf.subarray(0, 4)), [0x7f, 0x45, 0x4c, 0x46], 'bad ELF magic');
  assert.equal(buf[4], 2, 'expected ELFCLASS64');
  assert.equal(buf[5], 1, 'expected ELFDATA2LSB');
  assert.equal(buf.readUInt16LE(16), 2, 'expected ET_EXEC');
  assert.equal(buf.readUInt16LE(18), 62, 'expected EM_X86_64');
  const phoff = Number(buf.readBigUInt64LE(32));
  const phentsize = buf.readUInt16LE(54);
  const phnum = buf.readUInt16LE(56);
  assert.equal(phentsize, 56);
  assert.equal(phnum, 3);

  let wxSegments = 0;
  let ptLoadCount = 0;
  let rxOffset = null;
  let rxFilesz = 0;
  let rwOffset = null;
  let pvhPhys32Entry = null;
  for (let i = 0; i < phnum; i++) {
    const base = phoff + i * phentsize;
    const pType = buf.readUInt32LE(base);
    const pFlags = buf.readUInt32LE(base + 4);
    const pOffset = Number(buf.readBigUInt64LE(base + 8));
    const pFilesz = Number(buf.readBigUInt64LE(base + 32));
    if (pType === 1) {
      ptLoadCount++;
      if ((pFlags & 0x3) === 0x3) wxSegments++;
      if ((pFlags & 0x1) !== 0) {
        rxOffset = pOffset;
        rxFilesz = pFilesz;
      }
      if ((pFlags & 0x2) !== 0) rwOffset = pOffset;
    } else if (pType === 4) {
      const namesz = buf.readUInt32LE(pOffset);
      const descsz = buf.readUInt32LE(pOffset + 4);
      const ntype = buf.readUInt32LE(pOffset + 8);
      const owner = buf.subarray(pOffset + 12, pOffset + 16).toString('utf8');
      if (namesz === 4 && descsz === 4 && ntype === 18 && owner === 'Xen\0') {
        pvhPhys32Entry = `0x${buf.readUInt32LE(pOffset + 16).toString(16).padStart(8, '0')}`;
      }
      assert.ok(pFilesz >= 20);
    }
  }
  assert.equal(ptLoadCount, 2, 'expected 2 PT_LOAD segments');
  assert.equal(wxSegments, 0, 'ZERO W+X PT_LOAD segments required');
  assert.equal(pvhPhys32Entry, '0x00200000', 'expected PVH phys32 entry 0x00200000');
  assert.ok(rxOffset !== null && rwOffset !== null, 'missing RX or RW PT_LOAD segment');

  // Verify unseen Code-Over-Wire kernel bytes are NOT in PT_LOAD[0]
  const rxSlice = buf.subarray(rxOffset, rxOffset + rxFilesz);
  assert.equal(
    rxSlice.indexOf(UNSEEN_CAPSULE_PREFIX),
    -1,
    'unseen Code-Over-Wire machine code MUST NOT appear in PT_LOAD[0]',
  );

  // Verify PT[62] (Code-Over-Wire staging page) starts strictly RW+NX (P=1, RW=1, NX=1)
  const ptOff = rwOffset + 3 * 4096;
  const stagePte = buf.readBigUInt64LE(ptOff + 62 * 8);
  assert.equal(stagePte & 1n, 1n, 'staging page 0x0023E000 must be Present');
  assert.equal((stagePte >> 1n) & 1n, 1n, 'staging page 0x0023E000 must start Writable');
  assert.equal((stagePte >> 63n) & 1n, 1n, 'staging page 0x0023E000 must start NX=1 (never W+X)');

  // Verify unmapped P=0 stack guard PTE (page index 63)
  const guardPte = buf.readBigUInt64LE(ptOff + 63 * 8);
  assert.equal(guardPte & 1n, 0n, 'stack guard page 0x0023F000 must have P=0');

  // Verify all 32 64-bit IDT gates
  const idtOff = rwOffset + 4 * 4096 + 0x100;
  for (let vec = 0; vec < 32; vec++) {
    const g = idtOff + vec * 16;
    assert.equal(buf.readUInt16LE(g + 2), 0x0008, `IDT[${vec}] selector must be 0x0008`);
    assert.equal(buf[g + 5], 0x8e, `IDT[${vec}] attr must be 0x8e`);
  }

  return {
    elf_size_bytes: buf.length,
    pt_load_count: ptLoadCount,
    wx_segments: wxSegments,
    pvh_phys32_entry_hex: pvhPhys32Entry,
    unseen_capsule_absent_from_rx: true,
    staging_page_starts_rw_nx: true,
    stack_guard_unmapped: true,
    idt_gates_verified: 32,
  };
}

async function main() {
  const tAll = performance.now();
  const runId = `${process.pid}-${Date.now()}`;
  const elfPath = `/tmp/noble-nos7-pure-${runId}.elf`;
  const tamperedElfPath = `/tmp/noble-nos7-tamper-${runId}.elf`;
  const chvSock1 = `/tmp/noble-nos7-chv-smp-${runId}.sock`;
  const chvTamperLog = `/tmp/noble-nos7-chv-tamper-${runId}.log`;

  let activeVms = [];

  try {
    // =========================================================================
    // Stage 1: Emit 13-Kernel 0-C11 Pure Noble NOS-7 PVH ELF64 (--nos7) + Audit
    // =========================================================================
    console.log('=== Stage 1: Emit NOS-7 13-Kernel 0-C11 Pure Noble PVH ELF64 ===');
    assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `noble-lower not found: ${NOBLE_LOWER_BIN}`);
    const buildRes = runCmd(NOBLE_LOWER_BIN, [
      'build-pure-noble-os',
      '--nos7',
      '--out',
      elfPath,
    ]);
    assert.equal(
      buildRes.status,
      0,
      `noble-lower build-pure-noble-os --nos7 failed: ${buildRes.stderr}\n${buildRes.stdout}`,
    );
    const buildReceipt = JSON.parse(buildRes.stdout);
    assert.equal(buildReceipt.status, 'ok');
    assert.equal(buildReceipt.c_lines, 0);
    assert.equal(buildReceipt.clang_invocations, 0);
    assert.equal(buildReceipt.lld_invocations, 0);
    assert.equal(buildReceipt.verified_noble_os_bytes, EXPECTED_NOS7_VERIFIED_BYTES);
    assert.equal(buildReceipt.verified_kernels_count, EXPECTED_NOS7_KERNELS);
    assert.ok(
      buildReceipt.verified_code_pct > 94.0,
      `verified_code_pct ${buildReceipt.verified_code_pct}% <= 94%`,
    );
    assert.equal(buildReceipt.wx_enforced, true);
    assert.equal(buildReceipt.zero_wx_segments, true);
    assert.equal(buildReceipt.stack_guard_unmapped, true);
    assert.equal(buildReceipt.boot_rx_self_verify_enabled, true);
    assert.equal(buildReceipt.crypto_mesh_auth_enabled, true);
    assert.equal(buildReceipt.noble_core_policy_enabled, true);
    assert.equal(buildReceipt.code_over_wire_wx_enabled, true);
    assert.equal(buildReceipt.smp_sched_enabled, true);

    const elfAudit = auditNos7ElfInJs(elfPath);
    console.log(
      `Stage 1 PASS: ${buildReceipt.verified_noble_os_bytes} B Lean-proved (${buildReceipt.verified_kernels_count} kernels) + ${buildReceipt.trampoline_bytes} B trampoline (${buildReceipt.verified_code_pct}% verified), 0 C11/Clang/lld, 0 W+X (${buildRes.wall_ms} ms)`,
    );

    // =========================================================================
    // Stage 2: Live 4-vCPU Cloud Hypervisor 54.0 (--cpus boot=4)
    //          Boot RX Self-Hash + 4-Core SMP Scheduler + 1-Bit Tamper Control
    // =========================================================================
    console.log('=== Stage 2: Live 4-vCPU Cloud Hypervisor 54.0 (Boot RX Hash + SMP + Tamper NC) ===');
    const chvSmp = await spawnCloudHypervisorSmp(
      elfPath,
      chvSock1,
      'CHV 54.0 NOS-7 4-vCPU SMP',
      4,
    );
    activeVms.push(chvSmp);
    const chvBoot = await chvSmp.waitForBootBanner();
    assert.equal(chvBoot.bootRxOk, true, 'BOOT_RX_OK missing on 4-vCPU CHV boot');

    const smpOut = await chvSmp.execSerial('smp');
    assert.ok(
      smpOut.includes('SMP_OK cores=4 preempts=8 msgs=2 mig=1 neg_run=-54 neg_cap=-30'),
      `Live 4-vCPU SMP command failed: ${smpOut}`,
    );

    const chvShut = await chvSmp.shutdownViaSerial();
    assert.equal(chvShut.exitCode, 0, `CHV 4-vCPU shutdown rc=${chvShut.exitCode}`);
    assert.ok(chvShut.shutdownOut.includes('NOBLE_PURE_OS_SHUTDOWN'));
    activeVms = activeVms.filter((v) => v !== chvSmp);

    // Stage 2 Negative Control: 1-bit tamper in PT_LOAD[0] `os_pure_kernel_step[0..960)`
    // Uses `--serial file=` so zero early boot bytes are lost before immediate ACPI S5 poweroff!
    const tamperedBytes = Buffer.from(fs.readFileSync(elfPath));
    const tamperFileOff = 0x2000 + 100; // inside os_pure_kernel_step[0..960)
    tamperedBytes[tamperFileOff] ^= 0x01;
    fs.writeFileSync(tamperedElfPath, tamperedBytes);

    const tamperRes = runCmd(
      CLOUD_HYPERVISOR_BIN,
      [
        '--kernel',
        tamperedElfPath,
        '--cpus',
        'boot=4',
        '--memory',
        'size=128M',
        '--console',
        'off',
        '--serial',
        `file=${chvTamperLog}`,
      ],
      { timeout: 8000 },
    );
    const tamperSerial = fs.existsSync(chvTamperLog)
      ? fs.readFileSync(chvTamperLog, 'utf8').replace(/\r\n/g, '\n').trim()
      : '';
    assert.equal(tamperRes.status, 0, `Tampered boot poweroff rc=${tamperRes.status}: ${tamperRes.stderr}`);
    assert.ok(
      tamperSerial.includes('BOOT_RX_TAMPER'),
      `1-bit boot RX tamper must print BOOT_RX_TAMPER, got: ${tamperSerial}`,
    );
    assert.ok(
      !tamperSerial.includes('NOBLE_PURE_OS_READY'),
      `1-bit boot RX tamper must halt before opening shell/VirtIO, got: ${tamperSerial}`,
    );

    console.log(
      `Stage 2 PASS: CHV 54.0 --cpus boot=4 (${chvBoot.bootMs} ms, rc=0): BOOT_RX_OK + "${smpOut}" + 1-bit RX tamper -> "${tamperSerial}" (rc=0)!`,
    );

    // =========================================================================
    // Stage 3: Live 2-Node QEMU 11.1.2 KVM 0-C11 Pure Noble Crypto + Policy + CoW Mesh
    // =========================================================================
    console.log('=== Stage 3: Live 2-Node QEMU 11.1.2 KVM Crypto Mesh + Noble Core Firewall + CoW W^X ===');
    const meshPort = await allocateFreeTcpPort();

    const nodeA = spawnQemuMeshNode({
      label: 'QEMU 11.1.2 KVM NOS-7 node-a',
      elfPath,
      netdevArg: `socket,id=n0,listen=127.0.0.1:${meshPort}`,
      mac: '52:54:00:12:34:01',
    });
    activeVms.push(nodeA);
    const nodeABoot = await nodeA.waitForBootBanner();

    const nodeB = spawnQemuMeshNode({
      label: 'QEMU 11.1.2 KVM NOS-7 node-b',
      elfPath,
      netdevArg: `socket,id=n0,connect=127.0.0.1:${meshPort}`,
      mac: '52:54:00:12:34:02',
    });
    activeVms.push(nodeB);
    const nodeBBoot = await nodeB.waitForBootBanner();

    // 1. Authenticated PING -> AUTH_PONG
    const authPingOut = await nodeA.execSerial('mesh-tx auth-ping');
    assert.ok(
      authPingOut.includes('MESH_NET_RX op=0x91 AUTH_PONG'),
      `Signed auth-ping failed: ${authPingOut}`,
    );

    // 2. 1-bit Forged MAC -> rejected -33 (ERR_MESH_BAD_MAC)
    const authForgedOut = await nodeA.execSerial('mesh-tx auth-forged');
    assert.ok(
      authForgedOut.includes('ERR_MESH_BAD_MAC -33'),
      `Forged MAC must fail closed with -33: ${authForgedOut}`,
    );

    // 3. Replayed seq -> rejected -34 (ERR_MESH_REPLAY)
    const authReplayOut = await nodeA.execSerial('mesh-tx auth-replay');
    assert.ok(
      authReplayOut.includes('ERR_MESH_REPLAY -34'),
      `Replayed seq must fail closed with -34: ${authReplayOut}`,
    );

    // 4. Signed remote KV_SET -> KV_OK + verified directly on node-b
    const authSetOut = await nodeA.execSerial('mesh-tx auth-set netk1 crypto_ok');
    assert.ok(
      authSetOut.includes('MESH_NET_RX op=0x93 KV_OK'),
      `Signed auth-set failed: ${authSetOut}`,
    );
    const nodeBLocalGet = await nodeB.execSerial('get netk1');
    assert.ok(
      nodeBLocalGet.includes('KV_OK crypto_ok'),
      `node-b local get netk1 failed: ${nodeBLocalGet}`,
    );

    // 5. Noble Core Firewall Policy Gate: cap ceiling denial (-30)
    const policyDenyOut = await nodeA.execSerial('mesh-tx auth-deny');
    assert.ok(
      policyDenyOut.includes('ERR_CAP_DENIED -30'),
      `Noble Core cap ceiling deny must return -30: ${policyDenyOut}`,
    );

    // 6. Noble Core Firewall Policy Gate: strict rate-limit quota (2 ALLOW -> 3rd -36)
    const quota1 = await nodeA.execSerial('mesh-tx auth-quota');
    const quota2 = await nodeA.execSerial('mesh-tx auth-quota');
    const quota3 = await nodeA.execSerial('mesh-tx auth-quota');
    assert.ok(quota1.includes('AUTH_PONG'), `quota #1 must ALLOW: ${quota1}`);
    assert.ok(quota2.includes('AUTH_PONG'), `quota #2 must ALLOW: ${quota2}`);
    assert.ok(
      quota3.includes('ERR_RATE_LIMIT -36'),
      `quota #3 must reject with -36 RATE_LIMIT: ${quota3}`,
    );

    // 7. True Code-Over-Wire Mobile Compute: 1-bit tampered capsule rejected -35 (never marked X!)
    const deployTamperOut = await nodeA.execSerial('mesh-tx deploy-tamper');
    assert.ok(
      deployTamperOut.includes('ERR_CAPSULE_TAMPER -35'),
      `Tampered capsule must fail closed with -35: ${deployTamperOut}`,
    );

    // 8. True Code-Over-Wire Mobile Compute: valid unseen x86-64 machine code verified,
    //    PT[62] flipped RW+NX -> R+X (invlpg), invoked with input=6 -> 6*7+13 = 55!
    const deployValidOut = await nodeA.execSerial('mesh-tx deploy');
    assert.ok(
      deployValidOut.includes('MESH_NET_RX op=0x88 DEPLOY_EXEC_OK val=55'),
      `Valid Code-Over-Wire deploy failed: ${deployValidOut}`,
    );

    // 9. Clean ACPI S5 shutdown on both nodes
    const shutA = await nodeA.shutdownViaSerial();
    const shutB = await nodeB.shutdownViaSerial();
    assert.equal(shutA.exitCode, 0, `node-a shutdown rc=${shutA.exitCode}`);
    assert.equal(shutB.exitCode, 0, `node-b shutdown rc=${shutB.exitCode}`);
    assert.ok(shutA.shutdownOut.includes('NOBLE_PURE_OS_SHUTDOWN'));
    assert.ok(shutB.shutdownOut.includes('NOBLE_PURE_OS_SHUTDOWN'));
    activeVms = [];

    console.log(
      `Stage 3 PASS: 2-node QEMU KVM (node-a ${nodeABoot.bootMs} ms, node-b ${nodeBBoot.bootMs} ms): auth-ping->AUTH_PONG, forged->-33, replay->-34, auth-set->KV_OK, policy deny->-30, quota->-36, tamper capsule->-35, valid CoW W^X deploy->"${deployValidOut}"!`,
    );

    // =========================================================================
    // Stage 4: NOS-3 & NOS-4 Backwards Compatibility Regression Checks (100% PASS)
    // =========================================================================
    console.log('=== Stage 4: Verify NOS-3 & NOS-4 Backwards Compatibility (100% PASS) ===');
    const nos3Res = runCmd(
      BUN_BIN,
      [
        path.join(REPO_ROOT, 'verification', 'gpu-lower', 'milestone-nos3-pure-noble-os.mjs'),
        '--no-write-receipt',
      ],
      { env: { ...process.env, NOBLE_LOWER_BIN } },
    );
    assert.equal(
      nos3Res.status,
      0,
      `milestone-nos3-pure-noble-os.mjs failed:\n${nos3Res.stdout}\n${nos3Res.stderr}`,
    );

    const nos4Res = runCmd(
      BUN_BIN,
      [
        path.join(REPO_ROOT, 'verification', 'gpu-lower', 'milestone-nos4-pure-virtio-mesh.mjs'),
        '--no-write-receipt',
      ],
      { env: { ...process.env, NOBLE_LOWER_BIN } },
    );
    assert.equal(
      nos4Res.status,
      0,
      `milestone-nos4-pure-virtio-mesh.mjs failed:\n${nos4Res.stdout}\n${nos4Res.stderr}`,
    );

    console.log(
      `Stage 4 PASS: NOS-3 (${nos3Res.wall_ms} ms) & NOS-4 (${nos4Res.wall_ms} ms) both passed 100%!`,
    );

    // =========================================================================
    // Emit Zero-Host-Path Committed Receipt
    // =========================================================================
    const receipt = {
      milestone: 'NOS-7',
      status: 'pass',
      architecture: 'zero_c11_13kernel_pure_noble_os_crypto_policy_cow_wx_smp',
      build: {
        c_lines: buildReceipt.c_lines,
        clang_invocations: buildReceipt.clang_invocations,
        lld_invocations: buildReceipt.lld_invocations,
        verified_noble_os_bytes: buildReceipt.verified_noble_os_bytes,
        verified_kernels_count: buildReceipt.verified_kernels_count,
        trampoline_bytes: buildReceipt.trampoline_bytes,
        verified_code_pct: buildReceipt.verified_code_pct,
        boot_rx_self_verify_enabled: buildReceipt.boot_rx_self_verify_enabled,
        crypto_mesh_auth_enabled: buildReceipt.crypto_mesh_auth_enabled,
        noble_core_policy_enabled: buildReceipt.noble_core_policy_enabled,
        code_over_wire_wx_enabled: buildReceipt.code_over_wire_wx_enabled,
        smp_sched_enabled: buildReceipt.smp_sched_enabled,
        idt_vectors: buildReceipt.idt_vectors,
        raw_linked_text_blake3: buildReceipt.raw_linked_text_blake3,
        linked_text_blake3: buildReceipt.linked_text_blake3,
        elf_blake3: buildReceipt.elf_blake3,
        wx_enforced: buildReceipt.wx_enforced,
        zero_wx_segments: buildReceipt.zero_wx_segments,
        stack_guard_unmapped: buildReceipt.stack_guard_unmapped,
        callees: buildReceipt.callees,
        js_elf_audit: elfAudit,
      },
      stage2_cloud_hypervisor_4vcpu_smp_and_boot_hash: {
        vmm: 'cloud-hypervisor-54.0',
        vcpus: 4,
        boot_ms: chvBoot.bootMs,
        boot_rx_self_hash_ok: chvBoot.bootRxOk,
        smp_command_output: smpOut,
        shutdown_exit_code: chvShut.exitCode,
        boot_rx_1bit_tamper_nc: {
          tampered_elf_file_offset: tamperFileOff,
          serial_output: tamperSerial,
          halted_before_shell: !tamperSerial.includes('NOBLE_PURE_OS_READY'),
          exit_code: tamperRes.status,
        },
      },
      stage3_qemu_kvm_2node_crypto_policy_cow_mesh: {
        vmm: 'qemu-11.1.2-kvm',
        transport: 'virtio-net-pci-modern-udp-4242-nmsh-v1-signed',
        node_a_boot_ms: nodeABoot.bootMs,
        node_b_boot_ms: nodeBBoot.bootMs,
        auth_ping_reply: authPingOut,
        auth_forged_mac_reply: authForgedOut,
        auth_replay_reply: authReplayOut,
        auth_set_reply: authSetOut,
        node_b_local_kv_get: nodeBLocalGet,
        noble_core_policy_deny_reply: policyDenyOut,
        noble_core_policy_quota_1: quota1,
        noble_core_policy_quota_2: quota2,
        noble_core_policy_quota_3_rate_limited: quota3,
        cow_tampered_capsule_reply: deployTamperOut,
        cow_valid_capsule_wx_exec_reply: deployValidOut,
        node_a_exit_code: shutA.exitCode,
        node_b_exit_code: shutB.exitCode,
      },
      stage4_backwards_compatibility: {
        nos3_passed: true,
        nos3_wall_ms: nos3Res.wall_ms,
        nos4_passed: true,
        nos4_wall_ms: nos4Res.wall_ms,
      },
      total_wall_ms: Number((performance.now() - tAll).toFixed(3)),
    };

    const jsonText = `${JSON.stringify(receipt, null, 2)}\n`;
    assert.ok(!jsonText.includes('/home/'), 'receipt MUST NOT contain /home/ path');
    assert.ok(!jsonText.includes('/Users/'), 'receipt MUST NOT contain /Users/ path');
    assert.ok(!jsonText.includes('/tmp/'), 'receipt MUST NOT contain /tmp/ path');

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, jsonText, 'utf8');
      console.log(
        'Receipt written to verification/gpu-lower/receipts/nos7-crypto-cow-smp-receipt.json',
      );
    }
    console.log(`ALL NOS-7 STAGES PASSED in ${receipt.total_wall_ms} ms!`);
  } finally {
    for (const vm of activeVms) {
      try {
        await vm.kill();
      } catch {}
    }
    for (const f of [elfPath, tamperedElfPath, chvSock1, chvTamperLog]) {
      try {
        fs.unlinkSync(f);
      } catch {}
    }
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
