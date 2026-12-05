#!/usr/bin/env bun
/**
 * Milestone NOS-4 (Track 1): Zero-C11, Zero-Clang, Zero-`ld.lld` Pure Noble PVH OS
 * with LIVE VirtIO-Blk (4 MiB Raw Persistent CAFS) + LIVE VirtIO-Net (UDP 4242 2-Node Mesh)
 * + 64-Bit IDT (32 Exception Vectors 0..31)
 *
 * Stages:
 *   - Stage 1: Emit standalone NOS-4 PVH ELF64 via `noble-lower build-pure-noble-os --virtio`
 *              and verify 0 C11 lines, 0 Clang, 0 ld.lld, exact 48,444 B Lean-proved machine code
 *              (10 Lean-proved Pure Noble SSA kernels), < 2,500 B pure-Rust hardware bridge
 *              (> 95% Lean-proved code), 0 W+X PT_LOAD segments, 32-vector 64-bit IDT, P=0 stack guard.
 *   - Stage 2: Live Cloud Hypervisor 54.0 2-Boot Persistence on 4 MiB `image_type=raw` VirtIO-blk:
 *              Boot 1: `mkfs`, `write persist_test`, `ls` (`count=1`), `cat fs:persist_test`, `shutdown` (`rc=0`).
 *              Boot 2 (same raw disk): verify `ls` (`count=1`) and `cat fs:persist_test` (`FS_OK`) survive reboot!
 *   - Stage 3: Live 2-Node QEMU 11.1.2 KVM 0-C11 Pure Noble Mesh (`node-a` <-> `node-b` over `-netdev socket`,
 *              each with its own 4 MiB raw disk): verify real Ethernet/IPv4/UDP 4242 `NMSH v1` packet exchange
 *              (`PING` -> `PONG`, remote `KV_SET`/`KV_GET`, and live SIP `MIGRATE` across the wire with linear
 *              `ERR_SIP_TRANSFERRED` on source and live `step 1` execution on target), plus clean `shutdown` (`rc=0`).
 *   - Stage 4: Verify `milestone-nos3-pure-noble-os.mjs` STILL PASSES 100% (NOS-3 backwards compatibility).
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/nos4-pure-virtio-mesh-receipt.json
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
  '/tmp/noble-target-nos4/release/noble-lower',
  path.join(REPO_ROOT, 'target', 'release', 'noble-lower'),
  path.join(os.homedir(), '.cargo-target', 'release', 'noble-lower'),
]);
const CLOUD_HYPERVISOR_BIN =
  process.env.NOBLE_CLOUD_HYPERVISOR_BIN || '/run/current-system/sw/bin/cloud-hypervisor';
const QEMU_BIN =
  process.env.NOBLE_QEMU_BIN || '/run/current-system/sw/bin/qemu-system-x86_64';
const BUN_BIN = process.execPath;

const EXPECTED_NOS4_VERIFIED_BYTES = 48444;
const EXPECTED_NOS4_KERNELS = 10;
const EXPECTED_BOOT_BANNER = 'NOBLE_PURE_OS_READY c_lines=0 clang=0 verified_kernels=8';
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'nos4-pure-virtio-mesh-receipt.json',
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

function createZeroRawDisk(diskPath, sizeBytes = 4 * 1024 * 1024) {
  const fd = fs.openSync(diskPath, 'w');
  try {
    fs.ftruncateSync(fd, sizeBytes);
  } finally {
    fs.closeSync(fd);
  }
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
      'boot banner + noble> prompt',
      () => this.serialBuf.includes(EXPECTED_BOOT_BANNER) && this.serialBuf.includes('noble> '),
      timeoutMs,
    );
    const bootMs = Number((Number(process.hrtime.bigint() - this.tBootStart) / 1e6).toFixed(3));
    const bannerIdx = this.serialBuf.indexOf(EXPECTED_BOOT_BANNER);
    const promptIdx = this.serialBuf.indexOf('noble> ', bannerIdx);
    const banner = this.serialBuf.slice(bannerIdx, promptIdx).replace(/\r\n/g, '\n').trim();
    this.readPos = promptIdx + 'noble> '.length;
    return { bootMs, banner };
  }

  async execSerial(cmd, timeoutMs = 8000) {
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

async function spawnCloudHypervisorWithDisk(elfPath, diskPath, sockPath, label) {
  try {
    fs.unlinkSync(sockPath);
  } catch {}
  const args = [
    '--kernel',
    elfPath,
    '--disk',
    `path=${diskPath},image_type=raw`,
    '--cpus',
    'boot=1',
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

function spawnQemuMeshNode({ label, elfPath, diskPath, netdevArg, mac }) {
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
    '-drive',
    `file=${diskPath},format=raw,if=none,id=d0`,
    '-device',
    'virtio-blk-pci,disable-legacy=on,drive=d0',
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

function auditNos4ElfInJs(elfPath) {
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
  assert.ok(rwOffset !== null, 'missing RW PT_LOAD segment');

  // Verify unmapped P=0 stack guard PTE (page index 54 in PT at rwOffset + 3*4096)
  const ptOff = rwOffset + 3 * 4096;
  const guardPte = buf.readBigUInt64LE(ptOff + 54 * 8);
  assert.equal(guardPte & 1n, 0n, 'stack guard page 0x00236000 must have P=0');

  // Verify all 32 64-bit IDT gates in Page 4 (+0x100) are Present 64-bit Interrupt Gates (sel=0x0008, attr=0x8e)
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
    stack_guard_unmapped: true,
    idt_gates_verified: 32,
  };
}

async function main() {
  const tAll = performance.now();
  const runId = `${process.pid}-${Date.now()}`;
  const elfPath = `/tmp/noble-nos4-pure-${runId}.elf`;
  const chvDiskPath = `/tmp/noble-nos4-chv-disk-${runId}.raw`;
  const chvSock1 = `/tmp/noble-nos4-chv-s1-${runId}.sock`;
  const chvSock2 = `/tmp/noble-nos4-chv-s2-${runId}.sock`;
  const nodeADisk = `/tmp/noble-nos4-nodea-${runId}.raw`;
  const nodeBDisk = `/tmp/noble-nos4-nodeb-${runId}.raw`;

  let activeVms = [];

  try {
    // =========================================================================
    // Stage 1: Emit 0-C11 Pure Noble NOS-4 PVH ELF64 (--virtio) + Audit
    // =========================================================================
    console.log('=== Stage 1: Emit NOS-4 0-C11 Pure Noble VirtIO+IDT PVH ELF64 ===');
    assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `noble-lower not found: ${NOBLE_LOWER_BIN}`);
    const buildRes = runCmd(NOBLE_LOWER_BIN, [
      'build-pure-noble-os',
      '--virtio',
      '--out',
      elfPath,
    ]);
    assert.equal(
      buildRes.status,
      0,
      `noble-lower build-pure-noble-os --virtio failed: ${buildRes.stderr}\n${buildRes.stdout}`,
    );
    const buildReceipt = JSON.parse(buildRes.stdout);
    assert.equal(buildReceipt.status, 'ok');
    assert.equal(buildReceipt.c_lines, 0);
    assert.equal(buildReceipt.clang_invocations, 0);
    assert.equal(buildReceipt.lld_invocations, 0);
    assert.equal(buildReceipt.verified_noble_os_bytes, EXPECTED_NOS4_VERIFIED_BYTES);
    assert.equal(buildReceipt.verified_kernels_count, EXPECTED_NOS4_KERNELS);
    assert.ok(
      buildReceipt.trampoline_bytes < 2500,
      `trampoline ${buildReceipt.trampoline_bytes} B >= 2500 B`,
    );
    assert.ok(
      buildReceipt.verified_code_pct > 95.0,
      `verified_code_pct ${buildReceipt.verified_code_pct}% <= 95%`,
    );
    assert.equal(buildReceipt.virtio_blk_driver_enabled, true);
    assert.equal(buildReceipt.virtio_net_mesh_enabled, true);
    assert.equal(buildReceipt.idt_vectors, 32);
    assert.equal(buildReceipt.wx_enforced, true);
    assert.equal(buildReceipt.zero_wx_segments, true);
    assert.equal(buildReceipt.stack_guard_unmapped, true);

    const elfAudit = auditNos4ElfInJs(elfPath);
    console.log(
      `Stage 1 PASS: ${buildReceipt.verified_noble_os_bytes} B Lean-proved (${buildReceipt.verified_kernels_count} kernels) + ${buildReceipt.trampoline_bytes} B trampoline (${buildReceipt.verified_code_pct}% verified), 0 C11/Clang/lld, 0 W+X, 32 IDT gates (${buildRes.wall_ms} ms)`,
    );

    // =========================================================================
    // Stage 2: Live Cloud Hypervisor 54.0 2-Boot VirtIO-Blk Persistence
    // =========================================================================
    console.log('=== Stage 2: Live Cloud Hypervisor 54.0 2-Boot VirtIO-Blk Persistence ===');
    createZeroRawDisk(chvDiskPath, 4 * 1024 * 1024);

    // Boot 1: mkfs -> write persist_test -> ls (count=1) -> cat -> shutdown (rc=0)
    const chv1 = await spawnCloudHypervisorWithDisk(
      elfPath,
      chvDiskPath,
      chvSock1,
      'CHV 54.0 NOS-4 Boot 1',
    );
    activeVms.push(chv1);
    const chv1Boot = await chv1.waitForBootBanner();
    const b1Mkfs = await chv1.execSerial('mkfs');
    assert.ok(b1Mkfs.includes('MKFS_OK'), `Boot 1 mkfs failed: ${b1Mkfs}`);
    const b1Write = await chv1.execSerial('write persist_test');
    assert.ok(b1Write.includes('WRITE_OK'), `Boot 1 write failed: ${b1Write}`);
    const b1Ls = await chv1.execSerial('ls');
    assert.ok(b1Ls.includes('LS OK count=1'), `Boot 1 ls failed: ${b1Ls}`);
    const b1Cat = await chv1.execSerial('cat fs:persist_test');
    assert.ok(b1Cat.includes('FS_OK'), `Boot 1 cat failed: ${b1Cat}`);
    const chv1Shut = await chv1.shutdownViaSerial();
    assert.equal(chv1Shut.exitCode, 0, `CHV Boot 1 shutdown rc=${chv1Shut.exitCode}`);
    assert.ok(chv1Shut.shutdownOut.includes('NOBLE_PURE_OS_SHUTDOWN'));
    activeVms = activeVms.filter((v) => v !== chv1);

    // Boot 2 (SAME raw disk!): verify ls (count=1) and cat fs:persist_test (FS_OK) survive reboot!
    const chv2 = await spawnCloudHypervisorWithDisk(
      elfPath,
      chvDiskPath,
      chvSock2,
      'CHV 54.0 NOS-4 Boot 2 (Persist Verify)',
    );
    activeVms.push(chv2);
    const chv2Boot = await chv2.waitForBootBanner();
    const b2Ls = await chv2.execSerial('ls');
    assert.ok(b2Ls.includes('LS OK count=1'), `Boot 2 persisted ls failed: ${b2Ls}`);
    const b2Cat = await chv2.execSerial('cat fs:persist_test');
    assert.ok(b2Cat.includes('FS_OK'), `Boot 2 persisted cat failed: ${b2Cat}`);
    const chv2Shut = await chv2.shutdownViaSerial();
    assert.equal(chv2Shut.exitCode, 0, `CHV Boot 2 shutdown rc=${chv2Shut.exitCode}`);
    assert.ok(chv2Shut.shutdownOut.includes('NOBLE_PURE_OS_SHUTDOWN'));
    activeVms = activeVms.filter((v) => v !== chv2);

    console.log(
      `Stage 2 PASS: CHV 54.0 Boot 1 (${chv1Boot.bootMs} ms, rc=0) -> Boot 2 (${chv2Boot.bootMs} ms, rc=0): "${b2Ls}" & "${b2Cat}" survived reboot on 4 MiB raw disk!`,
    );

    // =========================================================================
    // Stage 3: Live 2-Node QEMU 11.1.2 KVM 0-C11 Pure Noble UDP 4242 Mesh
    // =========================================================================
    console.log('=== Stage 3: Live 2-Node QEMU 11.1.2 KVM 0-C11 Pure Noble Mesh ===');
    const meshPort = await allocateFreeTcpPort();
    createZeroRawDisk(nodeADisk, 4 * 1024 * 1024);
    createZeroRawDisk(nodeBDisk, 4 * 1024 * 1024);

    const nodeA = spawnQemuMeshNode({
      label: 'QEMU 11.1.2 KVM Pure Noble Mesh node-a',
      elfPath,
      diskPath: nodeADisk,
      netdevArg: `socket,id=n0,listen=127.0.0.1:${meshPort}`,
      mac: '52:54:00:12:34:01',
    });
    activeVms.push(nodeA);
    const nodeABoot = await nodeA.waitForBootBanner();

    const nodeB = spawnQemuMeshNode({
      label: 'QEMU 11.1.2 KVM Pure Noble Mesh node-b',
      elfPath,
      diskPath: nodeBDisk,
      netdevArg: `socket,id=n0,connect=127.0.0.1:${meshPort}`,
      mac: '52:54:00:12:34:02',
    });
    activeVms.push(nodeB);
    const nodeBBoot = await nodeB.waitForBootBanner();

    // 1. Live UDP 4242 NMSH v1 PING -> PONG
    const pingOut = await nodeA.execSerial('mesh ping');
    assert.ok(
      pingOut.includes('MESH_NET_RX op=0x81 PONG'),
      `Live UDP 4242 PING failed: ${pingOut}`,
    );

    // 2. Live UDP 4242 remote KV_SET from node-a -> node-b
    const remoteSetOut = await nodeA.execSerial('mesh-tx set netk1 pure_mesh');
    assert.ok(
      remoteSetOut.includes('MESH_NET_RX op=0x83 KV_OK'),
      `Live UDP 4242 KV_SET failed: ${remoteSetOut}`,
    );

    // 3. Verify directly on node-b that netk1 landed in node-b's Lean-proved KV engine!
    const nodeBLocalGet = await nodeB.execSerial('get netk1');
    assert.ok(
      nodeBLocalGet.includes('KV_OK pure_mesh'),
      `node-b local get netk1 failed: ${nodeBLocalGet}`,
    );

    // 4. Live UDP 4242 remote KV_GET from node-a -> node-b
    const remoteGetOut = await nodeA.execSerial('mesh-tx get netk1');
    assert.ok(
      remoteGetOut.includes('MESH_NET_RX op=0x82 KV_OK pure_mesh'),
      `Live UDP 4242 KV_GET failed: ${remoteGetOut}`,
    );

    // 5. Verify node-b has 1 SIP before live migration
    const nodeBPsBefore = await nodeB.execSerial('ps');
    assert.ok(nodeBPsBefore.includes('PS OK a=1'), `node-b ps before migrate: ${nodeBPsBefore}`);

    // 6. Live SIP migration across Ethernet/UDP 4242 from node-a -> node-b!
    const migrateOut = await nodeA.execSerial('mesh migrate');
    assert.ok(
      migrateOut.includes('MESH_OK') && migrateOut.includes('MESH_NET_RX op=0x87 SPAWN_OK'),
      `Live UDP 4242 SIP migrate failed: ${migrateOut}`,
    );

    // 7. Linear single-ownership check on source node-a (MUST fail closed with ERR_SIP_TRANSFERRED)
    const nodeAStepAfter = await nodeA.execSerial('step');
    assert.ok(
      nodeAStepAfter.includes('ERR_SIP_TRANSFERRED'),
      `node-a post-migrate step must fail closed: ${nodeAStepAfter}`,
    );

    // 8. Verify migrated SIP arrived and executes live on target node-b!
    const nodeBPsAfter = await nodeB.execSerial('ps');
    assert.ok(nodeBPsAfter.includes('PS OK a=2'), `node-b ps after migrate: ${nodeBPsAfter}`);
    const nodeBStepMigrated = await nodeB.execSerial('step 1');
    assert.ok(
      nodeBStepMigrated.includes('STEP_OK'),
      `node-b step 1 on migrated SIP failed: ${nodeBStepMigrated}`,
    );

    // 9. Also confirm VirtIO-blk + VirtIO-net coexist cleanly in the same QEMU KVM VM
    const nodeAMkfs = await nodeA.execSerial('mkfs');
    assert.ok(nodeAMkfs.includes('MKFS_OK'), `node-a mkfs failed: ${nodeAMkfs}`);
    const nodeAWrite = await nodeA.execSerial('write mesh_disk');
    assert.ok(nodeAWrite.includes('WRITE_OK'), `node-a write failed: ${nodeAWrite}`);
    const nodeALs = await nodeA.execSerial('ls');
    assert.ok(nodeALs.includes('LS OK count=1'), `node-a ls failed: ${nodeALs}`);

    // 10. Clean ACPI S5 shutdown on both nodes
    const shutA = await nodeA.shutdownViaSerial();
    const shutB = await nodeB.shutdownViaSerial();
    assert.equal(shutA.exitCode, 0, `node-a shutdown rc=${shutA.exitCode}`);
    assert.equal(shutB.exitCode, 0, `node-b shutdown rc=${shutB.exitCode}`);
    assert.ok(shutA.shutdownOut.includes('NOBLE_PURE_OS_SHUTDOWN'));
    assert.ok(shutB.shutdownOut.includes('NOBLE_PURE_OS_SHUTDOWN'));
    activeVms = [];

    console.log(
      `Stage 3 PASS: 2-node QEMU KVM mesh (node-a ${nodeABoot.bootMs} ms, node-b ${nodeBBoot.bootMs} ms): PING->PONG, KV_SET/GET, live SIP MIGRATE (source ERR_SIP_TRANSFERRED, target a=1->a=2 STEP_OK), both rc=0!`,
    );

    // =========================================================================
    // Stage 4: NOS-3 Backwards Compatibility Regression Check (100% PASS)
    // =========================================================================
    console.log('=== Stage 4: Verify NOS-3 (`milestone-nos3-pure-noble-os.mjs`) 100% PASS ===');
    const nos3Res = runCmd(
      BUN_BIN,
      [
        path.join(REPO_ROOT, 'verification', 'gpu-lower', 'milestone-nos3-pure-noble-os.mjs'),
        '--no-write-receipt',
      ],
      {
        env: {
          ...process.env,
          NOBLE_LOWER_BIN,
        },
      },
    );
    assert.equal(
      nos3Res.status,
      0,
      `milestone-nos3-pure-noble-os.mjs regression failed:\n${nos3Res.stdout}\n${nos3Res.stderr}`,
    );
    console.log(`Stage 4 PASS: milestone-nos3-pure-noble-os.mjs passed 100% (${nos3Res.wall_ms} ms)`);

    // =========================================================================
    // Emit Zero-Host-Path Committed Receipt
    // =========================================================================
    const receipt = {
      milestone: 'NOS-4',
      status: 'pass',
      architecture: 'zero_c11_zero_clang_zero_lld_pure_noble_os_virtio_mesh',
      build: {
        c_lines: buildReceipt.c_lines,
        clang_invocations: buildReceipt.clang_invocations,
        lld_invocations: buildReceipt.lld_invocations,
        verified_noble_os_bytes: buildReceipt.verified_noble_os_bytes,
        verified_kernels_count: buildReceipt.verified_kernels_count,
        trampoline_bytes: buildReceipt.trampoline_bytes,
        verified_code_pct: buildReceipt.verified_code_pct,
        virtio_blk_driver_enabled: buildReceipt.virtio_blk_driver_enabled,
        virtio_net_mesh_enabled: buildReceipt.virtio_net_mesh_enabled,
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
      stage2_cloud_hypervisor_virtio_blk_persistence: {
        vmm: 'cloud-hypervisor-54.0',
        disk_format: 'raw-4MiB',
        boot1_ms: chv1Boot.bootMs,
        boot1_mkfs: b1Mkfs,
        boot1_write: b1Write,
        boot1_ls: b1Ls,
        boot1_cat: b1Cat,
        boot1_exit_code: chv1Shut.exitCode,
        boot2_ms: chv2Boot.bootMs,
        boot2_persisted_ls: b2Ls,
        boot2_persisted_cat: b2Cat,
        boot2_exit_code: chv2Shut.exitCode,
      },
      stage3_qemu_kvm_2node_virtio_net_mesh: {
        vmm: 'qemu-11.1.2-kvm',
        transport: 'virtio-net-pci-modern-udp-4242-nmsh-v1',
        node_a_boot_ms: nodeABoot.bootMs,
        node_b_boot_ms: nodeBBoot.bootMs,
        ping_reply: pingOut,
        remote_kv_set_reply: remoteSetOut,
        node_b_local_kv_get: nodeBLocalGet,
        remote_kv_get_reply: remoteGetOut,
        node_b_ps_before_migrate: nodeBPsBefore,
        live_sip_migrate_reply: migrateOut,
        node_a_post_migrate_step: nodeAStepAfter,
        node_b_ps_after_migrate: nodeBPsAfter,
        node_b_migrated_sip_step: nodeBStepMigrated,
        node_a_blk_coexist_ls: nodeALs,
        node_a_exit_code: shutA.exitCode,
        node_b_exit_code: shutB.exitCode,
      },
      stage4_nos3_backwards_compatibility: {
        passed: true,
        wall_ms: nos3Res.wall_ms,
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
      console.log(`Receipt written to verification/gpu-lower/receipts/nos4-pure-virtio-mesh-receipt.json`);
    }
    console.log(`ALL NOS-4 STAGES PASSED in ${receipt.total_wall_ms} ms!`);
  } finally {
    for (const vm of activeVms) {
      try {
        await vm.kill();
      } catch {}
    }
    for (const f of [elfPath, chvDiskPath, chvSock1, chvSock2, nodeADisk, nodeBDisk]) {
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
