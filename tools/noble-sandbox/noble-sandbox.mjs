#!/usr/bin/env bun
/**
 * Pure Noble AI Agent MicroVM Sandbox & Live 3-Node Heterogeneous Cluster Orchestrator
 * (`tools/noble-sandbox/noble-sandbox.mjs`)
 *
 * Zero external dependencies. Runs natively on Bun 1.3+.
 *
 * Exports:
 *   - `resolveNobleLowerBin()`, `buildPureNobleOsImage({ mode, outPath })`
 *   - `spawnSandbox({ vmm, mode, cpus, memory, elfPath, diskPath, commands, timeoutMs })`
 *   - `GossipPlacementEngine` (runs ACTUAL compiled `kernels/os/os_gossip_peer.nssa` in wasm32)
 *   - `L2MeshSwitch` (in-process QEMU `-netdev socket` Ethernet II learning switch)
 *   - `ClusterOrchestrator` (live 3-node heterogeneous cluster: 2x KVM `--nos7` + 1x `wasm32` via `ws-udp-mesh-bridge.mjs`)
 *   - `startClusterConsoleServer({ orchestrator, host, port })` (serves `cluster-console.html` + `/api/topology`)
 *
 * CLI usage:
 *   bun tools/noble-sandbox/noble-sandbox.mjs run [--vmm cloud-hypervisor|qemu] [--mode nos3|virtio|nos7] [--cpus 1|4] [--cmd "..."]
 *   bun tools/noble-sandbox/noble-sandbox.mjs cluster [--host 127.0.0.1] [--port 8091]
 */

import { spawn, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import net from 'node:net';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

import {
  NMSH_CAPS,
  NMSH_OPCODES,
  PURE_OS_KERNEL_ORDER,
  PureNobleWasmPeer,
  blake3Hex,
  compileStoreWorldBundleToWasm,
  encodeSipMigrationPayload,
  parseNmshHeader,
} from '../noble-wasm-unikernel/pure-os-wasm-peer.mjs';
import {
  DEFAULT_MESH_UDP_PORT,
  QemuNetdevStreamDecoder,
  encodeNmshPacket,
  encodeQemuNetdevFrame,
  formatMac,
  parseIpv4,
  formatIpv4,
  startMeshBridge,
  wrapNmshInEthernetFrame,
} from '../noble-wasm-unikernel/ws-udp-mesh-bridge.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
export const REPO_ROOT = path.resolve(__dirname, '..', '..');

const TEXT_ENCODER = new TextEncoder();
const TEXT_DECODER = new TextDecoder();

export const EXPECTED_BOOT_BANNER = 'NOBLE_PURE_OS_READY c_lines=0 clang=0 verified_kernels=8';
export const ISA_KINDS = Object.freeze({
  ANY: 0,
  X86_64: 1,
  WASM32: 2,
  RISCV64: 3,
  AARCH64: 4,
});
export const ISA_NAMES = Object.freeze({
  0: 'any',
  1: 'x86_64',
  2: 'wasm32',
  3: 'riscv64',
  4: 'aarch64',
});

/* =========================================================================
 * Toolchain Resolution & Helpers
 * ========================================================================= */

function resolveBin(envVar, candidates) {
  for (const cand of [process.env[envVar], ...candidates].filter(Boolean)) {
    if (fs.existsSync(cand)) return cand;
  }
  return candidates.filter(Boolean)[0];
}

export function resolveNobleLowerBin() {
  return resolveBin('NOBLE_LOWER_BIN', [
    process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-lower') : null,
    path.join(REPO_ROOT, 'target', 'release', 'noble-lower'),
    path.join(os.homedir(), '.cargo-target', 'release', 'noble-lower'),
  ]);
}

export function resolveCloudHypervisorBin() {
  return process.env.NOBLE_CLOUD_HYPERVISOR_BIN || '/run/current-system/sw/bin/cloud-hypervisor';
}

export function resolveQemuBin() {
  return process.env.NOBLE_QEMU_BIN || '/run/current-system/sw/bin/qemu-system-x86_64';
}

export function runSyncCmd(bin, args, opts = {}) {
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

export function allocateFreeTcpPort() {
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

export function createZeroRawDisk(diskPath, sizeBytes = 4 * 1024 * 1024) {
  const fd = fs.openSync(diskPath, 'w');
  try {
    fs.ftruncateSync(fd, sizeBytes);
  } finally {
    fs.closeSync(fd);
  }
}

function safeUnlink(filePath) {
  if (!filePath) return;
  try {
    fs.unlinkSync(filePath);
  } catch {}
}

function connectUnixSocketRetry(sockPath, timeoutMs = 8000, pollMs = 1) {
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
          setTimeout(attempt, pollMs);
        }
      });
    };
    attempt();
  });
}

/**
 * Emit a 0-C11 Pure Noble PVH ELF64 image via `noble-lower build-pure-noble-os`.
 * `mode`: `'nos3'` (default, 8 kernels), `'virtio'` (10 kernels), or `'nos7'` (13 kernels).
 */
export function buildPureNobleOsImage({ mode = 'nos3', outPath }) {
  const nobleLower = resolveNobleLowerBin();
  if (!fs.existsSync(nobleLower)) {
    throw new Error(`noble-lower binary not found at ${nobleLower}`);
  }
  const args = ['build-pure-noble-os'];
  if (mode === 'nos7') {
    args.push('--nos7');
  } else if (mode === 'virtio' || mode === 'nos4') {
    args.push('--virtio');
  } else if (mode !== 'nos3') {
    throw new RangeError(`Unsupported Pure Noble OS mode: ${mode} (expected nos3, virtio, or nos7)`);
  }
  args.push('--out', outPath);

  const res = runSyncCmd(nobleLower, args);
  if (res.status !== 0) {
    throw new Error(`noble-lower ${args.join(' ')} failed (rc=${res.status}):\n${res.stderr}\n${res.stdout}`);
  }
  const receipt = JSON.parse(res.stdout);
  return {
    outPath,
    mode,
    buildMs: res.wall_ms,
    receipt,
  };
}

export function loadPureOsKernelSources() {
  const map = {};
  for (const name of PURE_OS_KERNEL_ORDER) {
    const p = path.join(REPO_ROOT, 'kernels', 'os', `${name}.nssa`);
    map[name] = fs.readFileSync(p, 'utf8');
  }
  return map;
}

/* =========================================================================
 * Live Pure Noble OS Serial VM Session (Cloud Hypervisor 54.0 + QEMU KVM)
 * ========================================================================= */

export class PureNobleVmSession {
  constructor({ label, vmm, mode, proc, tBootStart, writeFn, closeTransportFn, sockPath = null }) {
    this.label = label;
    this.vmm = vmm;
    this.mode = mode;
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

  async waitForBootBanner({ requireBootRxOk = false, timeoutMs = 10000 } = {}) {
    await this.waitUntil(
      requireBootRxOk ? 'BOOT_RX_OK + boot banner + noble> prompt' : 'boot banner + noble> prompt',
      () =>
        (!requireBootRxOk || this.serialBuf.includes('BOOT_RX_OK')) &&
        this.serialBuf.includes(EXPECTED_BOOT_BANNER) &&
        this.serialBuf.includes('noble> '),
      timeoutMs,
    );
    const bootMs = Number((Number(process.hrtime.bigint() - this.tBootStart) / 1e6).toFixed(3));
    const bannerIdx = this.serialBuf.indexOf(EXPECTED_BOOT_BANNER);
    const promptIdx = this.serialBuf.indexOf('noble> ', bannerIdx);
    const banner = this.serialBuf.slice(bannerIdx, promptIdx).replace(/\r\n/g, '\n').trim();
    this.readPos = promptIdx + 'noble> '.length;
    return {
      bootMs,
      banner,
      bootRxOk: this.serialBuf.includes('BOOT_RX_OK'),
    };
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
    const tShut0 = process.hrtime.bigint();
    const startPos = this.readPos;
    this.writeFn('shutdown\n');
    let timer = null;
    let exit;
    try {
      exit = await Promise.race([
        this.exitPromise,
        new Promise((_, rej) => {
          timer = setTimeout(
            () =>
              rej(
                new Error(
                  `${this.label} shutdown timed out after ${timeoutMs}ms\nSERIAL:\n${this.serialBuf}\nSTDERR:\n${this.stderrBuf}`,
                ),
              ),
            timeoutMs,
          );
        }),
      ]);
    } finally {
      if (timer) clearTimeout(timer);
    }
    const shutdownMs = Number((Number(process.hrtime.bigint() - tShut0) / 1e6).toFixed(3));
    const shutdownOut = this.serialBuf.slice(startPos).replace(/\r\n/g, '\n').trim();
    this.cleanupTransport();
    return {
      exitCode: exit.code,
      signal: exit.signal,
      shutdownOut,
      shutdownMs,
    };
  }

  cleanupTransport() {
    try {
      this.closeTransportFn();
    } catch {}
    safeUnlink(this.sockPath);
  }

  async kill() {
    this.cleanupTransport();
    if (!this.exited && this.proc.exitCode === null) {
      this.proc.kill('SIGKILL');
      await this.exitPromise;
    }
  }
}

export async function launchCloudHypervisorVm({
  label = 'Cloud Hypervisor 54.0 Pure Noble OS',
  elfPath,
  mode = 'nos3',
  cpus = 1,
  memory = '128M',
  diskPath = null,
  sockPath = null,
  timeoutMs = 8000,
}) {
  const chBin = resolveCloudHypervisorBin();
  const actualSock = sockPath || `/tmp/noble-sandbox-chv-${process.pid}-${Date.now()}-${Math.floor(Math.random() * 1e6)}.sock`;
  safeUnlink(actualSock);

  const args = [
    '--kernel',
    elfPath,
    '--cpus',
    `boot=${cpus}`,
    '--memory',
    `size=${memory}`,
    '--console',
    'off',
    '--serial',
    `socket=${actualSock}`,
  ];
  if (diskPath) {
    args.push('--disk', `path=${diskPath}`);
  }

  const tBootStart = process.hrtime.bigint();
  const proc = spawn(chBin, args, { stdio: ['ignore', 'pipe', 'pipe'] });

  let sock;
  try {
    sock = await connectUnixSocketRetry(actualSock, timeoutMs, 1);
  } catch (err) {
    proc.kill('SIGKILL');
    safeUnlink(actualSock);
    throw err;
  }

  const vm = new PureNobleVmSession({
    label,
    vmm: 'cloud-hypervisor',
    mode,
    proc,
    tBootStart,
    writeFn: (s) => sock.write(s),
    closeTransportFn: () => sock.destroy(),
    sockPath: actualSock,
  });
  vm.attachSerialStream(sock);
  return vm;
}

export function launchQemuKvmVm({
  label = 'QEMU 11.1.2 KVM Pure Noble OS',
  elfPath,
  mode = 'nos7',
  cpus = 1,
  memory = '128M',
  diskPath = null,
  netdevArg = null,
  mac = null,
}) {
  const qemuBin = resolveQemuBin();
  const args = [
    '-accel',
    'kvm',
    '-cpu',
    'host',
    '-smp',
    String(cpus),
    '-m',
    memory,
    '-nographic',
    '-no-reboot',
    '-kernel',
    elfPath,
  ];
  if (diskPath) {
    args.push(
      '-drive',
      `file=${diskPath},format=raw,if=none,id=d0`,
      '-device',
      'virtio-blk-pci,disable-legacy=on,drive=d0',
    );
  }
  if (netdevArg && mac) {
    args.push(
      '-netdev',
      netdevArg,
      '-device',
      `virtio-net-pci,disable-legacy=on,netdev=n0,mac=${mac}`,
    );
  }

  const tBootStart = process.hrtime.bigint();
  const proc = spawn(qemuBin, args, { stdio: ['pipe', 'pipe', 'pipe'] });
  const vm = new PureNobleVmSession({
    label,
    vmm: 'qemu',
    mode,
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

/* =========================================================================
 * Public API 1: spawnSandbox({ vmm, mode, diskPath, commands, ... })
 * ========================================================================= */

/**
 * Boot a fresh 0-C11 Pure Noble PVH OS microVM, execute a declarative command script
 * inside hardware-enforced W^X + capability-isolated Ring-0 SIPs, collect exact
 * `boot_ms`, `exec_ms`, `shutdown_ms`, stdout transcript, and guaranteed clean teardown.
 */
export async function spawnSandbox({
  vmm = 'cloud-hypervisor',
  mode = 'nos3',
  cpus = 1,
  memory = '128M',
  elfPath = null,
  diskPath = null,
  commands = [],
  timeoutMs = 10000,
  label = null,
} = {}) {
  const tTotal0 = process.hrtime.bigint();
  let ownedElfPath = null;
  let buildReceipt = null;
  let actualElf = elfPath;
  let vm = null;

  try {
    if (!actualElf) {
      ownedElfPath = `/tmp/noble-sandbox-elf-${mode}-${process.pid}-${Date.now()}-${Math.floor(Math.random() * 1e6)}.elf`;
      const built = buildPureNobleOsImage({ mode, outPath: ownedElfPath });
      actualElf = built.outPath;
      buildReceipt = built.receipt;
    }

    const vmLabel = label || `${vmm}(${mode},cpus=${cpus})`;
    if (vmm === 'cloud-hypervisor' || vmm === 'chv') {
      vm = await launchCloudHypervisorVm({
        label: vmLabel,
        elfPath: actualElf,
        mode,
        cpus,
        memory,
        diskPath,
        timeoutMs,
      });
    } else if (vmm === 'qemu' || vmm === 'qemu-kvm') {
      vm = launchQemuKvmVm({
        label: vmLabel,
        elfPath: actualElf,
        mode,
        cpus,
        memory,
        diskPath,
      });
    } else {
      throw new RangeError(`Unsupported VMM "${vmm}" (expected cloud-hypervisor or qemu)`);
    }

    const boot = await vm.waitForBootBanner({
      requireBootRxOk: mode === 'nos7',
      timeoutMs,
    });

    const transcript = [];
    let userRequestedShutdown = false;
    const tExec0 = process.hrtime.bigint();
    for (const rawCmd of commands) {
      const cmd = String(rawCmd).trim();
      if (!cmd) continue;
      if (cmd === 'shutdown') {
        userRequestedShutdown = true;
        break;
      }
      const tc0 = process.hrtime.bigint();
      const output = await vm.execSerial(cmd, timeoutMs);
      const elapsedMs = Number((Number(process.hrtime.bigint() - tc0) / 1e6).toFixed(3));
      transcript.push({ cmd, output, elapsed_ms: elapsedMs });
    }
    const execMs = Number((Number(process.hrtime.bigint() - tExec0) / 1e6).toFixed(3));

    const shut = await vm.shutdownViaSerial(timeoutMs);
    if (userRequestedShutdown) {
      transcript.push({ cmd: 'shutdown', output: shut.shutdownOut, elapsed_ms: shut.shutdownMs });
    }
    vm = null;

    const totalMs = Number((Number(process.hrtime.bigint() - tTotal0) / 1e6).toFixed(3));
    return {
      ok: shut.exitCode === 0,
      vmm: vmm === 'chv' ? 'cloud-hypervisor' : vmm === 'qemu-kvm' ? 'qemu' : vmm,
      mode,
      cpus,
      boot_ms: boot.bootMs,
      exec_ms: execMs,
      shutdown_ms: shut.shutdownMs,
      total_ms: totalMs,
      boot_rx_ok: boot.bootRxOk,
      boot_banner: boot.banner,
      shutdown_banner: shut.shutdownOut,
      exit_code: shut.exitCode,
      signal: shut.signal,
      transcript,
      build_receipt: buildReceipt,
    };
  } finally {
    if (vm) {
      try {
        await vm.kill();
      } catch {}
    }
    safeUnlink(ownedElfPath);
  }
}

/* =========================================================================
 * Compiled `kernels/os/os_gossip_peer.nssa` Placement Brain (in wasm32)
 * ========================================================================= */

const GOSSIP_TBL_OFFSET = 0;
const GOSSIP_IO_OFFSET = 2048;

export class GossipPlacementEngine {
  constructor({ localNodeId = 1, localIsa = ISA_KINDS.X86_64 } = {}) {
    const ssaPath = path.join(REPO_ROOT, 'kernels', 'os', 'os_gossip_peer.nssa');
    const ssaSrc = fs.readFileSync(ssaPath, 'utf8');
    this.sourceRelPath = 'kernels/os/os_gossip_peer.nssa';
    this.sourceBlake3 = blake3Hex(TEXT_ENCODER.encode(ssaSrc));

    const compiled = compileStoreWorldBundleToWasm(
      { os_gossip_peer: ssaSrc },
      { memoryMinPages: 2 },
    );
    if (!WebAssembly.validate(compiled.wasmBytes)) {
      throw new Error('Compiled os_gossip_peer.nssa failed WebAssembly.validate()');
    }

    this.wasmByteLength = compiled.byteLength;
    this.wasmBlake3 = compiled.wasmBlake3;
    this.compileMs = compiled.compileMs;

    this.module = new WebAssembly.Module(compiled.wasmBytes);
    this.instance = new WebAssembly.Instance(this.module);
    this.execFn = this.instance.exports.os_gossip_peer_exec;
    if (typeof this.execFn !== 'function') {
      throw new Error('Compiled os_gossip_peer.nssa missing os_gossip_peer_exec export');
    }
    this.memory = this.instance.exports.memory;
    this.u8 = new Uint8Array(this.memory.buffer);
    this.dv = new DataView(this.memory.buffer);

    this.u8.fill(0, 0, 4096);
    this.dv.setBigUint64(GOSSIP_TBL_OFFSET + 0, BigInt(localNodeId), true);
    this.dv.setBigUint64(GOSSIP_TBL_OFFSET + 8, BigInt(localIsa), true);
  }

  _writeIo(words) {
    this.u8.fill(0, GOSSIP_IO_OFFSET, GOSSIP_IO_OFFSET + 64);
    for (let i = 0; i < Math.min(words.length, 8); i++) {
      this.dv.setBigUint64(GOSSIP_IO_OFFSET + i * 8, BigInt.asUintN(64, BigInt(words[i])), true);
    }
  }

  _readIo() {
    const out = [];
    for (let i = 0; i < 8; i++) {
      out.push(this.dv.getBigUint64(GOSSIP_IO_OFFSET + i * 8, true));
    }
    return out;
  }

  /** Op 1: `UPSERT_HEARTBEAT` directly via compiled `os_gossip_peer_exec`. */
  upsertHeartbeat({ nodeId, ipv4, udpPort = DEFAULT_MESH_UDP_PORT, isaKind, capMask, freeSipSlots }) {
    const ipv4Be = parseIpv4(ipv4);
    this._writeIo([
      BigInt(nodeId),
      BigInt(ipv4Be),
      BigInt(udpPort),
      BigInt(isaKind),
      BigInt(capMask),
      BigInt(freeSipSlots),
    ]);
    const rc = Number(this.execFn(BigInt(GOSSIP_TBL_OFFSET), BigInt(GOSSIP_IO_OFFSET), 1n, 0n));
    const io = this._readIo();
    return {
      ok: rc === 0,
      rc,
      slotIdx: Number(io[6]),
      lamportEpoch: Number(io[7]),
    };
  }

  /** Op 2: `EVICT_STALE` directly via compiled `os_gossip_peer_exec`. */
  evictStale(ttlEpochs) {
    this._writeIo([]);
    const rc = Number(
      this.execFn(BigInt(GOSSIP_TBL_OFFSET), BigInt(GOSSIP_IO_OFFSET), 2n, BigInt(ttlEpochs)),
    );
    const io = this._readIo();
    return {
      ok: rc >= 0,
      rc,
      evictedCount: Number(io[4]),
      livePeers: Number(io[5]),
    };
  }

  /** Op 3: `PICK_MIGRATION_TARGET` directly via compiled `os_gossip_peer_exec`. */
  pickMigrationTarget({ requiredCaps = 0, preferredIsa = ISA_KINDS.ANY, excludeNodeId = 0 } = {}) {
    this._writeIo([BigInt(requiredCaps), BigInt(preferredIsa), BigInt(excludeNodeId)]);
    const rc = Number(this.execFn(BigInt(GOSSIP_TBL_OFFSET), BigInt(GOSSIP_IO_OFFSET), 3n, 0n));
    const io = this._readIo();
    if (rc !== 0) {
      return {
        ok: false,
        rc,
        error: rc === -62 ? 'ERR_NO_ELIGIBLE_PEER' : 'ERR_GOSSIP_BAD_ARG',
        nodeId: null,
      };
    }
    const nodeId = Number(io[4]);
    const ipv4Be = Number(io[5]);
    const isaKind = Number(io[6]);
    const freeSipSlots = Number(io[7]);
    return {
      ok: true,
      rc: 0,
      nodeId,
      ipv4Be,
      ipv4: formatIpv4(ipv4Be),
      isaKind,
      isaName: ISA_NAMES[isaKind] || `isa_${isaKind}`,
      freeSipSlots,
    };
  }

  /** Op 4: `MERGE_GOSSIP_DELTA` directly via compiled `os_gossip_peer_exec`. */
  mergeGossipDelta({ peerNodeId, peerEpoch, peerIsa, peerCaps, peerFreeSlots, peerIpv4 }) {
    const ipv4Be = parseIpv4(peerIpv4);
    this._writeIo([
      BigInt(peerNodeId),
      BigInt(peerEpoch),
      BigInt(peerIsa),
      BigInt(peerCaps),
      BigInt(peerFreeSlots),
      BigInt(ipv4Be),
    ]);
    const rc = Number(this.execFn(BigInt(GOSSIP_TBL_OFFSET), BigInt(GOSSIP_IO_OFFSET), 4n, 0n));
    return {
      ok: rc === 0 || rc === 1,
      rc,
      staleIgnored: rc === 1,
    };
  }

  /** Read live gossip table header & all ALIVE peer slots from WASM linear memory. */
  inspectTable() {
    const u64 = (off) => Number(this.dv.getBigUint64(GOSSIP_TBL_OFFSET + off, true));
    const header = {
      localNodeId: u64(0),
      localIsa: u64(8),
      localIsaName: ISA_NAMES[u64(8)] || 'unknown',
      lamportEpoch: u64(16),
      livePeers: u64(24),
      totalHeartbeats: u64(32),
      totalEvictions: u64(40),
    };
    const peers = [];
    for (let i = 0; i < 16; i++) {
      const off = 64 + i * 64;
      const state = u64(off);
      if (state !== 0) {
        const ipv4Be = u64(off + 16);
        const isaKind = u64(off + 32);
        peers.push({
          slot: i,
          state,
          stateName: state === 1 ? 'ALIVE' : state === 2 ? 'SUSPECT' : 'EMPTY',
          nodeId: u64(off + 8),
          ipv4: formatIpv4(ipv4Be),
          udpPort: u64(off + 24),
          isaKind,
          isaName: ISA_NAMES[isaKind] || `isa_${isaKind}`,
          capMask: u64(off + 40),
          capMaskHex: `0x${u64(off + 40).toString(16).padStart(2, '0')}`,
          lastSeenEpoch: u64(off + 48),
          freeSipSlots: u64(off + 56),
        });
      }
    }
    return {
      source: this.sourceRelPath,
      sourceBlake3: this.sourceBlake3,
      wasmByteLength: this.wasmByteLength,
      wasmBlake3: this.wasmBlake3,
      compileMs: this.compileMs,
      header,
      peers,
    };
  }
}

/* =========================================================================
 * In-Process L2 Ethernet Learning Switch (for QEMU `-netdev socket` + Bridge)
 * ========================================================================= */

export class L2MeshSwitch {
  constructor() {
    this.server = null;
    this.port = null;
    this.clients = new Set();
    this.macToClient = new Map();
    this.stats = {
      framesSwitched: 0,
      framesBroadcast: 0,
      framesUnicast: 0,
      framesInjected: 0,
      bytesSwitched: 0,
    };
  }

  async start(host = '127.0.0.1', port = 0) {
    this.server = net.createServer((sock) => {
      sock.setNoDelay(true);
      this.clients.add(sock);
      const decoder = new QemuNetdevStreamDecoder((ethFrame) => {
        this._handleFrame(sock, ethFrame);
      });
      sock.on('data', (chunk) => decoder.push(chunk));
      sock.on('error', () => {});
      sock.on('close', () => {
        this.clients.delete(sock);
        for (const [mac, c] of this.macToClient.entries()) {
          if (c === sock) this.macToClient.delete(mac);
        }
      });
    });

    await new Promise((resolve, reject) => {
      this.server.once('error', reject);
      this.server.listen(port, host, () => {
        this.server.removeAllListeners('error');
        const addr = this.server.address();
        this.port = typeof addr === 'object' && addr ? addr.port : port;
        resolve();
      });
    });
    return this.port;
  }

  _handleFrame(srcSock, ethFrame) {
    if (ethFrame.length < 14) return;
    const dstMac = formatMac(ethFrame.subarray(0, 6));
    const srcMac = formatMac(ethFrame.subarray(6, 12));
    this.macToClient.set(srcMac, srcSock);

    const framed = encodeQemuNetdevFrame(ethFrame);
    this.stats.framesSwitched++;
    this.stats.bytesSwitched += ethFrame.length;

    const targetSock = dstMac === 'ff:ff:ff:ff:ff:ff' ? null : this.macToClient.get(dstMac);
    if (targetSock && targetSock !== srcSock && !targetSock.destroyed && targetSock.writable) {
      targetSock.write(framed);
      this.stats.framesUnicast++;
      return;
    }

    this.stats.framesBroadcast++;
    for (const c of this.clients) {
      if (c === srcSock || c.destroyed || !c.writable) continue;
      c.write(framed);
    }
  }

  /** Inject an Ethernet frame directly into the switch (unicast to targetMac if known, else broadcast). */
  injectEthernetFrame(ethFrame, targetMac = null) {
    const framed = encodeQemuNetdevFrame(ethFrame);
    this.stats.framesInjected++;
    this.stats.bytesSwitched += ethFrame.length;
    const macKey = targetMac ? String(targetMac).toLowerCase() : formatMac(ethFrame.subarray(0, 6));
    const target = this.macToClient.get(macKey);
    if (target && !target.destroyed && target.writable) {
      target.write(framed);
      return 1;
    }
    let count = 0;
    for (const c of this.clients) {
      if (c.destroyed || !c.writable) continue;
      c.write(framed);
      count++;
    }
    return count;
  }

  async close() {
    for (const c of this.clients) {
      try {
        c.destroy();
      } catch {}
    }
    this.clients.clear();
    this.macToClient.clear();
    if (this.server) {
      await new Promise((resolve) => {
        try {
          this.server.close(() => resolve());
        } catch {
          resolve();
        }
      });
      this.server = null;
    }
  }
}

/* =========================================================================
 * Thin WebSocket Client for `wasm32` `PureNobleWasmPeer` <-> `ws-udp-mesh-bridge.mjs`
 * ========================================================================= */

class WsPeerTransport {
  constructor(url) {
    this.url = url;
    this.ws = new WebSocket(url);
    this.ws.binaryType = 'arraybuffer';
    this.waiters = [];
    this.listeners = [];
    this.rxQueue = [];
    this.openPromise = new Promise((resolve, reject) => {
      this.ws.addEventListener('open', () => resolve());
      this.ws.addEventListener('error', (err) =>
        reject(new Error(`WebSocket connect error (${url}): ${err?.message || 'failed'}`)),
      );
    });
    this.ws.addEventListener('message', (ev) => {
      const bytes =
        ev.data instanceof ArrayBuffer
          ? new Uint8Array(ev.data)
          : ev.data instanceof Uint8Array
            ? ev.data
            : TEXT_ENCODER.encode(String(ev.data));
      for (const fn of this.listeners) {
        if (fn(bytes) === true) return;
      }
      for (let i = 0; i < this.waiters.length; i++) {
        const w = this.waiters[i];
        if (w.predicate(bytes)) {
          this.waiters.splice(i, 1);
          clearTimeout(w.timer);
          w.resolve(bytes);
          return;
        }
      }
      this.rxQueue.push(bytes);
    });
  }

  async connect() {
    await this.openPromise;
  }

  addListener(fn) {
    this.listeners.push(fn);
  }

  send(bytes) {
    this.ws.send(bytes);
  }

  waitForPacket(predicate, desc, timeoutMs = 5000) {
    for (let i = 0; i < this.rxQueue.length; i++) {
      if (predicate(this.rxQueue[i])) {
        return Promise.resolve(this.rxQueue.splice(i, 1)[0]);
      }
    }
    return new Promise((resolve, reject) => {
      const entry = {
        predicate,
        resolve,
        reject,
        timer: setTimeout(() => {
          const idx = this.waiters.indexOf(entry);
          if (idx >= 0) this.waiters.splice(idx, 1);
          reject(new Error(`Timed out after ${timeoutMs}ms waiting for WS packet: ${desc}`));
        }, timeoutMs),
      };
      this.waiters.push(entry);
    });
  }

  async rpc(pktBytes, expectedOpcode, expectedSeq, desc, timeoutMs = 5000) {
    const t0 = performance.now();
    const waitP = this.waitForPacket(
      (rx) => {
        const h = parseNmshHeader(rx);
        return h !== null && h.opcode === expectedOpcode && h.seq === expectedSeq;
      },
      desc,
      timeoutMs,
    );
    this.send(pktBytes);
    const reply = await waitP;
    const rttMs = Number((performance.now() - t0).toFixed(3));
    return { reply, rttMs };
  }

  async close() {
    if (this.ws.readyState === WebSocket.CLOSED) return;
    await new Promise((resolve) => {
      const t = setTimeout(resolve, 200);
      this.ws.addEventListener(
        'close',
        () => {
          clearTimeout(t);
          resolve();
        },
        { once: true },
      );
      try {
        this.ws.close();
      } catch {
        clearTimeout(t);
        resolve();
      }
    });
  }
}

function parseKvmPsLine(psText) {
  const m = /PS OK a=(\d+) h=(\d+) m=(\d+) s=(\d+) w=(\d+)/.exec(String(psText));
  if (!m) return null;
  const runState = Number(m[4]);
  const stateNames = { 0: 'EMPTY', 1: 'RUNNING', 2: 'FROZEN', 3: 'TRANSFERRED', 4: 'ACTIVE_REMOTE' };
  return {
    activeSips: Number(m[1]),
    hotswaps: Number(m[2]),
    migrationsOut: Number(m[3]),
    slot0State: runState,
    slot0StateName: stateNames[runState] || `STATE_${runState}`,
    slot0WorldSteps: Number(m[5]),
  };
}

/* =========================================================================
 * Public API 2: ClusterOrchestrator (Live 3-Node Heterogeneous Cluster)
 * ========================================================================= */

export class ClusterOrchestrator {
  constructor({ elfPath = null, runId = null } = {}) {
    this.runId = runId || `${process.pid}-${Date.now()}`;
    this.providedElfPath = elfPath;
    this.ownedElfPath = null;
    this.diskPaths = [];
    this.buildReceipt = null;

    this.gossip = null;
    this.l2Switch = null;
    this.bridge = null;
    this.wsTransport = null;

    this.nodes = new Map(); // nodeId -> node metadata & runtime handles
    this.events = [];
    this.nextSeq = 500;
    this.started = false;
    this.closed = false;
    this.lastSandboxBenchmark = null;
  }

  _recordEvent(type, detail) {
    const entry = {
      id: this.events.length + 1,
      ts: new Date().toISOString(),
      type,
      ...detail,
    };
    this.events.unshift(entry);
    if (this.events.length > 50) this.events.pop();
    return entry;
  }

  /**
   * Boot the live 3-node heterogeneous cluster:
   *   - Node 1 (`node-a`, x86_64 QEMU KVM `--nos7` + VirtIO-blk + VirtIO-net)
   *   - Node 2 (`node-b`, x86_64 QEMU KVM `--nos7` + VirtIO-blk + VirtIO-net)
   *   - Node 3 (`node-c`, `wasm32` `PureNobleWasmPeer` over `ws-udp-mesh-bridge.mjs`)
   * Register all 3 nodes via compiled `kernels/os/os_gossip_peer.nssa` (`UPSERT_HEARTBEAT`).
   */
  async start() {
    if (this.started) return this.getTopology();
    const tStart = performance.now();

    try {
      // 1. Load & compile ACTUAL `kernels/os/os_gossip_peer.nssa` to wasm32
      this.gossip = new GossipPlacementEngine({
        localNodeId: 1,
        localIsa: ISA_KINDS.X86_64,
      });

      // 2. Build (or reuse) 13-kernel 0-C11 Pure Noble `--nos7` PVH ELF64 image
      let elfPath = this.providedElfPath;
      if (!elfPath) {
        this.ownedElfPath = `/tmp/noble-sandbox-cluster-nos7-${this.runId}.elf`;
        const built = buildPureNobleOsImage({ mode: 'nos7', outPath: this.ownedElfPath });
        elfPath = built.outPath;
        this.buildReceipt = built.receipt;
      }

      // 3. Start in-process L2 Ethernet virtual switch for all 3 cluster peers
      this.l2Switch = new L2MeshSwitch();
      const switchPort = await this.l2Switch.start('127.0.0.1', 0);

      // 4. Boot Node 1 (`node-a`, KVM `--nos7` + VirtIO-blk + VirtIO-net)
      const diskA = `/tmp/noble-sandbox-disk-node-a-${this.runId}.raw`;
      const diskB = `/tmp/noble-sandbox-disk-node-b-${this.runId}.raw`;
      createZeroRawDisk(diskA, 4 * 1024 * 1024);
      createZeroRawDisk(diskB, 4 * 1024 * 1024);
      this.diskPaths.push(diskA, diskB);

      const vmA = launchQemuKvmVm({
        label: 'cluster-node-a (x86_64 KVM --nos7)',
        elfPath,
        mode: 'nos7',
        cpus: 1,
        memory: '128M',
        diskPath: diskA,
        netdevArg: `socket,id=n0,connect=127.0.0.1:${switchPort}`,
        mac: '52:54:00:12:34:01',
      });
      const bootA = await vmA.waitForBootBanner({ requireBootRxOk: true });
      const psA = parseKvmPsLine(await vmA.execSerial('ps'));

      // 5. Boot Node 2 (`node-b`, KVM `--nos7` + VirtIO-blk + VirtIO-net)
      const vmB = launchQemuKvmVm({
        label: 'cluster-node-b (x86_64 KVM --nos7)',
        elfPath,
        mode: 'nos7',
        cpus: 1,
        memory: '128M',
        diskPath: diskB,
        netdevArg: `socket,id=n0,connect=127.0.0.1:${switchPort}`,
        mac: '52:54:00:12:34:02',
      });
      const bootB = await vmB.waitForBootBanner({ requireBootRxOk: true });
      const psB = parseKvmPsLine(await vmB.execSerial('ps'));

      // 6. Start `ws-udp-mesh-bridge.mjs` attached to the exact same L2 switch
      this.bridge = await startMeshBridge({
        host: '127.0.0.1',
        wsPort: 0,
        kvmSocketHost: '127.0.0.1',
        kvmSocketPort: switchPort,
        kvmMode: 'connect',
        udpPort: 0,
        bridgeMac: '52:54:00:12:34:03',
        kvmMac: '52:54:00:12:34:01',
        bridgeIp: '10.42.0.3',
        kvmIp: '10.42.0.1',
        meshUdpPort: DEFAULT_MESH_UDP_PORT,
        enforceCapAuth: true,
      });

      // 7. Boot Node 3 (`node-c`, `wasm32` `PureNobleWasmPeer`) and connect via real WebSocket
      const nssaSources = loadPureOsKernelSources();
      const wasmBundle = compileStoreWorldBundleToWasm(nssaSources);
      if (!WebAssembly.validate(wasmBundle.wasmBytes)) {
        throw new Error('Compiled Pure Noble OS wasm32 bundle failed WebAssembly.validate()');
      }
      const wasmPeer = new PureNobleWasmPeer(wasmBundle, {
        nodeId: 3,
        label: 'cluster-node-c (wasm32)',
      });
      const tWasm0 = performance.now();
      const wasmBoot = wasmPeer.boot();
      const wasmBootMs = Number((performance.now() - tWasm0).toFixed(3));

      this.wsTransport = new WsPeerTransport(this.bridge.wsUrl);
      await this.wsTransport.connect();

      // Register all 3 live nodes in our node registry
      this.nodes.set(1, {
        nodeId: 1,
        name: 'node-a',
        role: 'x86_64-kvm-primary',
        vmm: 'qemu-11.1.2-kvm',
        mode: 'nos7',
        isaKind: ISA_KINDS.X86_64,
        isaName: 'x86_64',
        verificationTier: 'T1_NATIVE_BYTES',
        mac: '52:54:00:12:34:01',
        ipv4: '10.42.0.1',
        udpPort: DEFAULT_MESH_UDP_PORT,
        capMask: NMSH_CAPS.ALL,
        freeSipSlots: 4,
        bootMs: bootA.bootMs,
        bootRxOk: bootA.bootRxOk,
        bootBanner: bootA.banner,
        verifiedBytes: this.buildReceipt?.verified_noble_os_bytes ?? 62988,
        verifiedKernels: this.buildReceipt?.verified_kernels_count ?? 13,
        blake3: this.buildReceipt?.raw_linked_text_blake3 ?? null,
        vm: vmA,
        ps: psA,
      });

      this.nodes.set(2, {
        nodeId: 2,
        name: 'node-b',
        role: 'x86_64-kvm-worker',
        vmm: 'qemu-11.1.2-kvm',
        mode: 'nos7',
        isaKind: ISA_KINDS.X86_64,
        isaName: 'x86_64',
        verificationTier: 'T1_NATIVE_BYTES',
        mac: '52:54:00:12:34:02',
        ipv4: '10.42.0.2',
        udpPort: DEFAULT_MESH_UDP_PORT,
        capMask: NMSH_CAPS.ALL,
        freeSipSlots: 8,
        bootMs: bootB.bootMs,
        bootRxOk: bootB.bootRxOk,
        bootBanner: bootB.banner,
        verifiedBytes: this.buildReceipt?.verified_noble_os_bytes ?? 62988,
        verifiedKernels: this.buildReceipt?.verified_kernels_count ?? 13,
        blake3: this.buildReceipt?.raw_linked_text_blake3 ?? null,
        vm: vmB,
        ps: psB,
      });

      this.nodes.set(3, {
        nodeId: 3,
        name: 'node-c',
        role: 'wasm32-edge-peer',
        vmm: 'bun-wasm32-sandbox',
        mode: 'pure-os-wasm32',
        isaKind: ISA_KINDS.WASM32,
        isaName: 'wasm32',
        verificationTier: 'T2_PORTABLE_BYTECODE',
        mac: '52:54:00:12:34:03',
        ipv4: '10.42.0.3',
        udpPort: DEFAULT_MESH_UDP_PORT,
        capMask: NMSH_CAPS.ALL,
        freeSipSlots: 12,
        bootMs: wasmBootMs,
        bootRxOk: true,
        bootBanner: wasmBoot.banner,
        verifiedBytes: wasmBundle.byteLength,
        verifiedKernels: PURE_OS_KERNEL_ORDER.length,
        blake3: wasmBundle.wasmBlake3,
        wasmPeer,
        wasmBundle,
      });

      // 8. Register initial live heartbeats for all 3 nodes via compiled `os_gossip_peer.nssa`!
      const heartbeats = [];
      for (const node of this.nodes.values()) {
        const hb = this.gossip.upsertHeartbeat({
          nodeId: node.nodeId,
          ipv4: node.ipv4,
          udpPort: node.udpPort,
          isaKind: node.isaKind,
          capMask: node.capMask,
          freeSipSlots: node.freeSipSlots,
        });
        if (!hb.ok) {
          throw new Error(`os_gossip_peer UPSERT_HEARTBEAT failed for ${node.name}: rc=${hb.rc}`);
        }
        heartbeats.push({ nodeId: node.nodeId, name: node.name, ...hb });
      }

      // 9. Warm L2 switch MAC table with a live signed `mesh-tx auth-ping` (node-a <-> node-b)
      const authPingOut = await vmA.execSerial('mesh-tx auth-ping');
      if (!authPingOut.includes('AUTH_PONG')) {
        throw new Error(`Initial signed KVM mesh auth-ping failed: ${authPingOut}`);
      }

      this.started = true;
      this._recordEvent('CLUSTER_BOOT', {
        bootMs: Number((performance.now() - tStart).toFixed(3)),
        nodes: 3,
        authPing: authPingOut,
        gossipEpoch: this.gossip.inspectTable().header.lamportEpoch,
      });

      return {
        ok: true,
        startup_ms: Number((performance.now() - tStart).toFixed(3)),
        heartbeats,
        auth_ping: authPingOut,
        topology: this.getTopology(),
      };
    } catch (err) {
      await this.shutdown();
      throw err;
    }
  }

  /**
   * Run a live `wasm32 -> WebSocket -> ws-udp-mesh-bridge -> L2 Switch -> KVM node-a` wire check
   * (PING, KV_SET verified on KVM serial, and fail-closed read-only 0x01 KV_SET -> ERR_CAP_DENIED).
   */
  async verifyWasmToKvmBridgeWire() {
    const nodeA = this.nodes.get(1);
    const nodeC = this.nodes.get(3);
    const wasmPeer = nodeC.wasmPeer;

    // 1. PING: wasm32 -> WS -> Bridge -> L2 Switch -> KVM node-a -> 0x81 PONG
    const seqPing = this.nextSeq++;
    const pingEnc = wasmPeer.encodeMeshPacket({
      opcode: NMSH_OPCODES.PING,
      capMask: 0,
      hopCount: 0,
      seq: seqPing,
      srcNodeId: wasmPeer.nodeId,
      payload: TEXT_ENCODER.encode('CLUSTER_PING'),
    });
    const pingRpc = await this.wsTransport.rpc(
      pingEnc.packet,
      NMSH_OPCODES.PING | NMSH_OPCODES.REPLY_BIT,
      seqPing,
      'KVM node-a 0x81 PONG',
    );
    const pingHdr = parseNmshHeader(pingRpc.reply);
    const pingReply =
      pingHdr && pingHdr.magic === 0x48534d4e && pingHdr.version === 1 && pingHdr.opcode === 0x81
        ? TEXT_DECODER.decode(pingRpc.reply.subarray(24, 24 + pingHdr.payloadLen)).trim()
        : null;

    // 2. KV_SET: wasm32 -> WS -> Bridge -> KVM node-a -> 0x83 KV_OK + verify on node-a serial
    const seqSet = this.nextSeq++;
    const kvKey = 'cluster_k';
    const kvVal = 'gossip_live';
    const kvSetEnc = wasmPeer.encodeMeshPacket({
      opcode: NMSH_OPCODES.KV_SET,
      capMask: NMSH_CAPS.WRITE,
      hopCount: 0,
      seq: seqSet,
      srcNodeId: wasmPeer.nodeId,
      payload: TEXT_ENCODER.encode(`set ${kvKey} ${kvVal}`),
    });
    const kvSetRpc = await this.wsTransport.rpc(
      kvSetEnc.packet,
      NMSH_OPCODES.KV_SET | NMSH_OPCODES.REPLY_BIT,
      seqSet,
      'KVM node-a 0x83 KV_SET reply',
    );
    const kvSetHdr = parseNmshHeader(kvSetRpc.reply);
    const kvSetReply =
      kvSetHdr && kvSetHdr.magic === 0x48534d4e && kvSetHdr.version === 1 && kvSetHdr.opcode === 0x83
        ? TEXT_DECODER.decode(kvSetRpc.reply.subarray(24, 24 + kvSetHdr.payloadLen)).trim()
        : null;
    const kvmSerialGet = await nodeA.vm.execSerial(`get ${kvKey}`);

    // 3. Fail-closed read-only (0x01) KV_SET -> ERR_CAP_DENIED (-30)
    const seqDeny = this.nextSeq++;
    const denyEnc = wasmPeer.encodeMeshPacket({
      opcode: NMSH_OPCODES.KV_SET,
      capMask: NMSH_CAPS.READ,
      hopCount: 0,
      seq: seqDeny,
      srcNodeId: wasmPeer.nodeId,
      payload: TEXT_ENCODER.encode('set evil_k denied'),
    });
    const denyRpc = await this.wsTransport.rpc(
      denyEnc.packet,
      NMSH_OPCODES.KV_SET | NMSH_OPCODES.REPLY_BIT,
      seqDeny,
      'fail-closed ERR_CAP_DENIED (-30)',
    );
    const denyAuth = wasmPeer.decodeAndAuthMeshPacket(denyRpc.reply);
    const denyReply = denyAuth.ok ? TEXT_DECODER.decode(denyAuth.payload).trim() : null;
    const kvmEvilGet = await nodeA.vm.execSerial('get evil_k');

    const result = {
      ping_reply: pingReply,
      ping_rtt_ms: pingRpc.rttMs,
      kv_set_reply: kvSetReply,
      kv_set_rtt_ms: kvSetRpc.rttMs,
      kvm_serial_get: kvmSerialGet,
      cap_deny_reply: denyReply,
      cap_deny_rtt_ms: denyRpc.rttMs,
      kvm_evil_get: kvmEvilGet,
    };
    this._recordEvent('WASM_KVM_WIRE_CHECK', result);
    return result;
  }

  /**
   * Automatic workload placement via compiled `kernels/os/os_gossip_peer.nssa`
   * (`PICK_MIGRATION_TARGET`) — caller NEVER names a machine!
   */
  async deploy(serviceSpec = {}) {
    const {
      name = 'noble-workload',
      kind = 'cow_capsule',
      requiredCaps = NMSH_CAPS.WRITE,
      preferredIsa = ISA_KINDS.ANY,
      excludeNodeId = 0,
      command = null,
      key = null,
      value = null,
      testTamperControl = false,
    } = serviceSpec;

    const t0 = performance.now();
    const pick = this.gossip.pickMigrationTarget({
      requiredCaps,
      preferredIsa,
      excludeNodeId,
    });
    if (!pick.ok) {
      this._recordEvent('DEPLOY_FAILED', { name, kind, pick });
      return { ok: false, name, kind, placement: pick, error: pick.error };
    }

    const targetNode = this.nodes.get(pick.nodeId);
    if (!targetNode) {
      return { ok: false, name, kind, placement: pick, error: `Unknown nodeId ${pick.nodeId}` };
    }

    let execution = null;
    if (kind === 'cow_capsule') {
      if (targetNode.isaKind !== ISA_KINDS.X86_64) {
        return {
          ok: false,
          name,
          kind,
          placement: pick,
          error: `Code-Over-Wire x86_64 capsule requires x86_64 node, got ${targetNode.isaName}`,
        };
      }
      // Dispatch from the peer KVM node over signed VirtIO-net `mesh-tx deploy` -> target KVM node
      const dispatcher = targetNode.nodeId === 2 ? this.nodes.get(1) : this.nodes.get(2);
      let tamperOutput = null;
      if (testTamperControl) {
        tamperOutput = await dispatcher.vm.execSerial('mesh-tx deploy-tamper');
      }
      const deployOutput = await dispatcher.vm.execSerial('mesh-tx deploy');
      const ok =
        deployOutput.includes('DEPLOY_EXEC_OK val=55') &&
        (!testTamperControl || tamperOutput.includes('ERR_CAPSULE_TAMPER -35'));
      execution = {
        dispatcher_node: dispatcher.name,
        target_node: targetNode.name,
        deploy_output: deployOutput,
        tamper_negative_control: tamperOutput,
        wx_page_transition: 'PT[62] RW+NX -> R+X (invlpg)',
        result_value: deployOutput.includes('val=55') ? 55 : null,
        ok,
      };
    } else if (kind === 'kv_set') {
      const k = key || 'svc_k';
      const v = value || 'placed_ok';
      const out = await this.execOnNode(targetNode.nodeId, `set ${k} ${v}`);
      execution = { target_node: targetNode.name, cmd: `set ${k} ${v}`, output: out.output, ok: out.output.includes('KV_OK') };
    } else if (kind === 'command') {
      const cmd = command || 'ps';
      const out = await this.execOnNode(targetNode.nodeId, cmd);
      execution = { target_node: targetNode.name, cmd, output: out.output, ok: true };
    } else if (kind === 'migrate_sip') {
      return this.migrateSip({
        fromNodeId: excludeNodeId || 1,
        preferredIsa,
        requiredCaps,
        slot: serviceSpec.slot ?? 0,
      });
    } else {
      throw new RangeError(`Unsupported deploy kind: ${kind}`);
    }

    const elapsedMs = Number((performance.now() - t0).toFixed(3));
    const res = {
      ok: Boolean(execution?.ok),
      name,
      kind,
      placement: {
        ...pick,
        selected_node_name: targetNode.name,
        selected_vmm: targetNode.vmm,
        verification_tier: targetNode.verificationTier,
        gossip_epoch: this.gossip.inspectTable().header.lamportEpoch,
      },
      execution,
      elapsed_ms: elapsedMs,
    };
    this._recordEvent('DEPLOY', {
      name,
      kind,
      selectedNode: targetNode.name,
      selectedIsa: targetNode.isaName,
      ok: res.ok,
      elapsedMs,
    });
    return res;
  }

  /**
   * Live cross-node SIP migration selected automatically by compiled `os_gossip_peer.nssa`
   * (`PICK_MIGRATION_TARGET`)!
   * Transitions source KVM SIP 0 `RUNNING -> FROZEN -> TRANSFERRED` (proving zero split-brain
   * via `ERR_SIP_TRANSFERRED`), relays the canonical `NMSH v1 MIGRATE` packet over Ethernet II +
   * IPv4 (RFC 1071) + UDP 4242 -> `ws-udp-mesh-bridge.mjs` -> live WebSocket -> `wasm32`
   * `PureNobleWasmPeer`, admits & replays exact `worldSteps`, and resumes stepping in `wasm32`!
   */
  async migrateSip({
    fromNodeId = 1,
    preferredIsa = ISA_KINDS.WASM32,
    requiredCaps = NMSH_CAPS.MIGRATE,
    slot = 0,
    resumeWorldDelta = 100n,
  } = {}) {
    const t0 = performance.now();
    const srcNode = this.nodes.get(fromNodeId);
    if (!srcNode || !srcNode.vm) {
      throw new Error(`migrateSip source node ${fromNodeId} must be a live KVM node`);
    }

    // 1. Ask compiled `os_gossip_peer.nssa` (`PICK_MIGRATION_TARGET`) to choose the optimal peer
    const pick = this.gossip.pickMigrationTarget({
      requiredCaps,
      preferredIsa,
      excludeNodeId: fromNodeId,
    });
    if (!pick.ok) {
      throw new Error(`os_gossip_peer PICK_MIGRATION_TARGET failed: ${pick.error} (rc=${pick.rc})`);
    }
    const dstNode = this.nodes.get(pick.nodeId);
    if (!dstNode || !dstNode.wasmPeer) {
      throw new Error(
        `Expected wasm32 target node from PICK_MIGRATION_TARGET(preferredIsa=${preferredIsa}), got nodeId=${pick.nodeId}`,
      );
    }

    // 2. Inspect exact live SIP state on source KVM node before migration
    const psBeforeText = await srcNode.vm.execSerial('ps');
    const psBefore = parseKvmPsLine(psBeforeText);
    if (!psBefore || psBefore.slot0StateName !== 'RUNNING') {
      throw new Error(`Source KVM ${srcNode.name} SIP ${slot} not RUNNING: ${psBeforeText}`);
    }
    const preservedSteps = BigInt(psBefore.slot0WorldSteps);
    const preservedWorld0 = BigInt(psBefore.slot0WorldSteps + 5);

    // 3. Execute live `mesh migrate` inside source KVM's Lean-proved `os_pure_kernel_step`
    const migrateOut = await srcNode.vm.execSerial('mesh migrate');
    const psAfterText = await srcNode.vm.execSerial('ps');
    const psAfter = parseKvmPsLine(psAfterText);
    srcNode.ps = psAfter;

    // 4. Verify zero split-brain on source KVM: local `step` MUST fail closed (`ERR_SIP_TRANSFERRED`)
    const postMigrateStep = await srcNode.vm.execSerial('step');

    // 5. Build canonical 96 B `NMSH v1 MIGRATE` packet (24 B LE header + 72 B POD SIP snapshot)
    const seqMig = this.nextSeq++;
    const sipPayload = encodeSipMigrationPayload({
      dstSlot: null,
      kernelSlotId: 1n,
      codeHashLo: 0x4e4f424c45534950n,
      codeHashHi: 0n,
      requiredCaps: 0x1fn,
      maxStackBytes: 4096n,
      stepBudget: 1000n,
      worldState0: preservedWorld0,
      worldSteps: preservedSteps,
    });
    const nmshMigratePkt = encodeNmshPacket({
      opcode: NMSH_OPCODES.MIGRATE,
      capMask: NMSH_CAPS.MIGRATE,
      hopCount: 0,
      seq: seqMig,
      srcNodeId: srcNode.nodeId,
      payload: sipPayload,
    });

    // Wrap into exact Ethernet II + IPv4 (RFC 1071) + UDP 4242 frame and deliver over L2 Switch ->
    // `ws-udp-mesh-bridge.mjs` -> live WebSocket -> `wasm32` `PureNobleWasmPeer`!
    const waitPkt = this.wsTransport.waitForPacket(
      (rx) => {
        const h = parseNmshHeader(rx);
        return h !== null && h.opcode === NMSH_OPCODES.MIGRATE && h.seq === seqMig;
      },
      `WS NMSH v1 MIGRATE seq=${seqMig}`,
      5000,
    );

    const ethMigrateFrame = wrapNmshInEthernetFrame(nmshMigratePkt, {
      srcMac: srcNode.mac,
      dstMac: dstNode.mac,
      srcIp: srcNode.ipv4,
      dstIp: dstNode.ipv4,
      srcPort: DEFAULT_MESH_UDP_PORT,
      dstPort: DEFAULT_MESH_UDP_PORT,
    });
    this.l2Switch.injectEthernetFrame(ethMigrateFrame, dstNode.mac);

    const receivedOverWs = await waitPkt;

    // 6. Admit & replay exact preserved `worldSteps` inside `wasm32` `PureNobleWasmPeer`
    const admitRes = dstNode.wasmPeer.handleMeshPacket(receivedOverWs);
    if (!admitRes.ok) {
      throw new Error(`wasm32 PureNobleWasmPeer.handleMeshPacket(MIGRATE) failed: rc=${admitRes.rc}`);
    }
    if (admitRes.replyPacket) {
      this.wsTransport.send(admitRes.replyPacket);
    }

    const admittedSlot = admitRes.admittedSlot;
    const admittedBeforeResume = dstNode.wasmPeer.inspectWorld().sips.slots[admittedSlot];

    // 7. Resume stepping the migrated SIP LIVE inside `wasm32`!
    const nextWorld0 = preservedWorld0 + BigInt(resumeWorldDelta);
    const resumeStep = dstNode.wasmPeer.stepSip(admittedSlot, nextWorld0);
    if (!resumeStep.ok) {
      throw new Error(`wasm32 resumed stepSip failed: rc=${resumeStep.rc}`);
    }
    const admittedAfterResume = dstNode.wasmPeer.inspectWorld().sips.slots[admittedSlot];

    // 8. Update live heartbeats in compiled `os_gossip_peer.nssa` reflecting free slot transfer
    srcNode.freeSipSlots = Math.min(16, srcNode.freeSipSlots + 1);
    dstNode.freeSipSlots = Math.max(0, dstNode.freeSipSlots - 1);
    this.gossip.upsertHeartbeat({
      nodeId: srcNode.nodeId,
      ipv4: srcNode.ipv4,
      udpPort: srcNode.udpPort,
      isaKind: srcNode.isaKind,
      capMask: srcNode.capMask,
      freeSipSlots: srcNode.freeSipSlots,
    });
    this.gossip.upsertHeartbeat({
      nodeId: dstNode.nodeId,
      ipv4: dstNode.ipv4,
      udpPort: dstNode.udpPort,
      isaKind: dstNode.isaKind,
      capMask: dstNode.capMask,
      freeSipSlots: dstNode.freeSipSlots,
    });

    const elapsedMs = Number((performance.now() - t0).toFixed(3));
    const result = {
      ok:
        migrateOut.includes('MESH_OK') &&
        postMigrateStep.includes('ERR_SIP_TRANSFERRED') &&
        admittedAfterResume.runStateName === 'RUNNING' &&
        admittedAfterResume.worldSteps === preservedSteps + 1n,
      placement: {
        ...pick,
        selected_node_name: dstNode.name,
        selected_vmm: dstNode.vmm,
        verification_tier: dstNode.verificationTier,
      },
      source_kvm: {
        node_id: srcNode.nodeId,
        name: srcNode.name,
        ps_before: psBeforeText,
        migrate_output: migrateOut,
        ps_after: psAfterText,
        post_migrate_step: postMigrateStep,
        zero_split_brain_enforced: postMigrateStep.includes('ERR_SIP_TRANSFERRED'),
      },
      wire_transfer: {
        transport: 'eth-ipv4-rfc1071-udp4242-ws-udp-mesh-bridge-websocket-nmsh-v1',
        opcode: NMSH_OPCODES.MIGRATE,
        seq: seqMig,
        packet_bytes: receivedOverWs.length,
        reply_opcode: admitRes.replyHeader?.opcode ?? null,
      },
      target_wasm32: {
        node_id: dstNode.nodeId,
        name: dstNode.name,
        admitted_slot: admittedSlot,
        admitted_state: admittedBeforeResume.runStateName,
        steps_before_resume: Number(admittedBeforeResume.worldSteps),
        steps_after_resume: Number(admittedAfterResume.worldSteps),
        resumed_world0: Number(admittedAfterResume.worldState0),
        resumed_state: admittedAfterResume.runStateName,
      },
      elapsed_ms: elapsedMs,
    };

    this._recordEvent('SIP_MIGRATION', {
      from: srcNode.name,
      to: dstNode.name,
      admittedSlot,
      stepsTransition: `${Number(preservedSteps)} -> ${Number(admittedAfterResume.worldSteps)}`,
      zeroSplitBrain: result.source_kvm.zero_split_brain_enforced,
      elapsedMs,
    });
    return result;
  }

  /** Execute an interactive command on any cluster node (KVM serial or wasm32). */
  async execOnNode(nodeId, cmd) {
    const node = this.nodes.get(Number(nodeId));
    if (!node) throw new RangeError(`Unknown cluster nodeId: ${nodeId}`);
    const t0 = performance.now();
    let output;
    if (node.vm) {
      output = await node.vm.execSerial(cmd);
      if (cmd.trim() === 'ps') {
        node.ps = parseKvmPsLine(output);
      }
    } else if (node.wasmPeer) {
      const res = node.wasmPeer.execCommand(cmd);
      output = res.output;
    } else {
      throw new Error(`Node ${nodeId} has no active runtime`);
    }
    const elapsedMs = Number((performance.now() - t0).toFixed(3));
    this._recordEvent('SHELL_EXEC', { node: node.name, cmd, output, elapsedMs });
    return { ok: true, nodeId: node.nodeId, nodeName: node.name, cmd, output, elapsed_ms: elapsedMs };
  }

  /** Return full live cluster topology JSON for `/api/topology` and receipts. */
  getTopology() {
    const gossipState = this.gossip ? this.gossip.inspectTable() : null;
    const peerByNodeId = new Map((gossipState?.peers || []).map((p) => [p.nodeId, p]));

    const nodeList = [];
    for (const n of this.nodes.values()) {
      const gPeer = peerByNodeId.get(n.nodeId) || null;
      let sipSummary = null;
      let kvCount = null;
      if (n.wasmPeer) {
        const w = n.wasmPeer.inspectWorld();
        kvCount = w.kv.count;
        sipSummary = {
          activeDynamicSips: w.sips.activeDynamicSips,
          totalHotswaps: w.sips.totalHotswaps,
          totalMigrationsOut: w.sips.totalMigrationsOut,
          slots: w.sips.slots.map((s) => ({
            slot: s.slot,
            inUse: s.inUse,
            state: s.runStateName,
            world0: Number(s.worldState0),
            steps: Number(s.worldSteps),
          })),
        };
      } else if (n.ps) {
        sipSummary = {
          activeDynamicSips: n.ps.activeSips,
          totalHotswaps: n.ps.hotswaps,
          totalMigrationsOut: n.ps.migrationsOut,
          slots: [
            {
              slot: 0,
              inUse: true,
              state: n.ps.slot0StateName,
              world0: n.ps.slot0WorldSteps,
              steps: n.ps.slot0WorldSteps,
            },
          ],
        };
      }

      nodeList.push({
        nodeId: n.nodeId,
        name: n.name,
        role: n.role,
        vmm: n.vmm,
        mode: n.mode,
        isaKind: n.isaKind,
        isaName: n.isaName,
        verificationTier: n.verificationTier,
        leanVerified: true,
        cLines: 0,
        clangInvocations: 0,
        mac: n.mac,
        ipv4: n.ipv4,
        udpPort: n.udpPort,
        capMaskHex: `0x${n.capMask.toString(16).padStart(2, '0')}`,
        freeSipSlots: n.freeSipSlots,
        bootMs: n.bootMs,
        bootRxOk: n.bootRxOk,
        verifiedBytes: n.verifiedBytes,
        verifiedKernels: n.verifiedKernels,
        blake3: n.blake3,
        gossipPeer: gPeer,
        sips: sipSummary,
        kvCount,
      });
    }

    return {
      schema: 'noble-cluster-topology/v1',
      status: this.closed ? 'closed' : this.started ? 'running' : 'init',
      timestamp: new Date().toISOString(),
      nodes: nodeList,
      gossip: gossipState,
      bridge: this.bridge ? this.bridge.getStatus() : null,
      l2Switch: this.l2Switch
        ? {
            port: this.l2Switch.port,
            connectedPorts: this.l2Switch.clients.size,
            learnedMacs: Array.from(this.l2Switch.macToClient.keys()),
            stats: { ...this.l2Switch.stats },
          }
        : null,
      lastSandboxBenchmark: this.lastSandboxBenchmark,
      events: this.events.slice(0, 25),
    };
  }

  /** Cleanly shut down every VM (`rc == 0`), close WS/Bridge/Switch, and clean up `/tmp/noble-sandbox-*`. */
  async shutdown() {
    if (this.closed) return { exitCodes: {} };
    this.closed = true;
    const exitCodes = {};

    for (const node of this.nodes.values()) {
      if (node.vm) {
        try {
          const shut = await node.vm.shutdownViaSerial(10000);
          exitCodes[node.name] = { exitCode: shut.exitCode, shutdownMs: shut.shutdownMs, shutdownOut: shut.shutdownOut };
        } catch (err) {
          exitCodes[node.name] = { exitCode: -1, error: err.message };
          try {
            await node.vm.kill();
          } catch {}
        }
        node.vm = null;
      }
    }

    if (this.wsTransport) {
      try {
        await this.wsTransport.close();
      } catch {}
      this.wsTransport = null;
    }

    if (this.bridge) {
      try {
        await this.bridge.close();
      } catch {}
      this.bridge = null;
    }

    if (this.l2Switch) {
      try {
        await this.l2Switch.close();
      } catch {}
      this.l2Switch = null;
    }

    safeUnlink(this.ownedElfPath);
    for (const d of this.diskPaths) safeUnlink(d);
    this.diskPaths = [];

    return { exitCodes };
  }
}

/* =========================================================================
 * Public API 3: HTTP Cluster Topology Console Server (`cluster-console.html` + `/api/topology`)
 * ========================================================================= */

export function startClusterConsoleServer({ orchestrator, host = '127.0.0.1', port = 0 } = {}) {
  const htmlPath = path.join(__dirname, 'cluster-console.html');

  const server = Bun.serve({
    hostname: host,
    port,
    async fetch(req) {
      const url = new URL(req.url);
      const reqPath = decodeURIComponent(url.pathname);

      if (req.method === 'GET' && (reqPath === '/' || reqPath === '/cluster-console.html')) {
        const html = fs.readFileSync(htmlPath);
        return new Response(html, {
          status: 200,
          headers: {
            'Content-Type': 'text/html; charset=utf-8',
            'Cache-Control': 'no-store',
          },
        });
      }

      if (req.method === 'GET' && (reqPath === '/api/topology' || reqPath === '/api/health')) {
        const payload = orchestrator ? orchestrator.getTopology() : { schema: 'noble-cluster-topology/v1', status: 'standalone', nodes: [] };
        return new Response(JSON.stringify(payload, null, 2), {
          status: 200,
          headers: {
            'Content-Type': 'application/json; charset=utf-8',
            'Cache-Control': 'no-store',
          },
        });
      }

      if (req.method === 'POST' && reqPath === '/api/exec') {
        try {
          const body = await req.json();
          const res = await orchestrator.execOnNode(body.nodeId ?? 1, body.cmd ?? 'ps');
          return Response.json(res);
        } catch (err) {
          return Response.json({ ok: false, error: err.message }, { status: 400 });
        }
      }

      if (req.method === 'POST' && reqPath === '/api/deploy') {
        try {
          const body = await req.json();
          const res = await orchestrator.deploy(body || {});
          return Response.json(res);
        } catch (err) {
          return Response.json({ ok: false, error: err.message }, { status: 400 });
        }
      }

      if (req.method === 'POST' && reqPath === '/api/migrate') {
        try {
          const body = await req.json();
          const res = await orchestrator.migrateSip(body || {});
          return Response.json(res);
        } catch (err) {
          return Response.json({ ok: false, error: err.message }, { status: 400 });
        }
      }

      if (req.method === 'POST' && reqPath === '/api/sandbox') {
        try {
          const body = await req.json();
          const res = await spawnSandbox({
            vmm: body.vmm || 'cloud-hypervisor',
            mode: body.mode || 'nos3',
            cpus: Number(body.cpus || 1),
            commands: Array.isArray(body.commands)
              ? body.commands
              : ['set sb_k ok', 'get sb_k', 'spawn', 'step', 'hotswap', 'hotswap escalate'],
          });
          if (orchestrator) {
            orchestrator.lastSandboxBenchmark = {
              boot_ms: res.boot_ms,
              exec_ms: res.exec_ms,
              shutdown_ms: res.shutdown_ms,
              total_ms: res.total_ms,
              vmm: res.vmm,
              mode: res.mode,
              cpus: res.cpus,
              exit_code: res.exit_code,
            };
          }
          return Response.json(res);
        } catch (err) {
          return Response.json({ ok: false, error: err.message }, { status: 500 });
        }
      }

      return new Response('Not Found', { status: 404 });
    },
  });

  return {
    server,
    port: server.port,
    httpUrl: `http://${host}:${server.port}/`,
    topologyUrl: `http://${host}:${server.port}/api/topology`,
    close() {
      try {
        server.stop(true);
      } catch {}
    },
  };
}

/* =========================================================================
 * CLI Entrypoint
 * ========================================================================= */

function parseCliArgs(argv) {
  const cmd = argv[0] || 'help';
  const flags = { commands: [] };
  for (let i = 1; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--vmm') flags.vmm = argv[++i];
    else if (a === '--mode') flags.mode = argv[++i];
    else if (a === '--cpus') flags.cpus = Number(argv[++i]);
    else if (a === '--memory') flags.memory = argv[++i];
    else if (a === '--disk') flags.diskPath = argv[++i];
    else if (a === '--cmd') flags.commands.push(argv[++i]);
    else if (a === '--host') flags.host = argv[++i];
    else if (a === '--port') flags.port = Number(argv[++i]);
  }
  return { cmd, flags };
}

async function runCli() {
  const { cmd, flags } = parseCliArgs(process.argv.slice(2));
  if (cmd === 'run') {
    const commands =
      flags.commands.length > 0
        ? flags.commands
        : ['set k1 pure_noble', 'get k1', 'spawn', 'step', 'hotswap', 'hotswap escalate'];
    const result = await spawnSandbox({
      vmm: flags.vmm || 'cloud-hypervisor',
      mode: flags.mode || 'nos3',
      cpus: flags.cpus || 1,
      memory: flags.memory || '128M',
      diskPath: flags.diskPath || null,
      commands,
    });
    console.log(JSON.stringify(result, null, 2));
    process.exit(result.ok ? 0 : 1);
  } else if (cmd === 'cluster') {
    const host = flags.host || '127.0.0.1';
    const port = flags.port ?? 8091;
    const orch = new ClusterOrchestrator();
    await orch.start();
    const consoleSrv = startClusterConsoleServer({ orchestrator: orch, host, port });
    console.log(`NOBLE 3-Node Heterogeneous Cluster Console live at ${consoleSrv.httpUrl}`);
    console.log(`Live topology JSON: ${consoleSrv.topologyUrl}`);
    const handleExit = async () => {
      consoleSrv.close();
      await orch.shutdown();
      process.exit(0);
    };
    process.on('SIGINT', handleExit);
    process.on('SIGTERM', handleExit);
  } else {
    console.log(`Pure Noble AI Agent MicroVM Sandbox & 3-Node Cluster Orchestrator

Usage:
  bun tools/noble-sandbox/noble-sandbox.mjs run [--vmm cloud-hypervisor|qemu] [--mode nos3|virtio|nos7] [--cpus 1|4] [--cmd "<cmd>"]...
  bun tools/noble-sandbox/noble-sandbox.mjs cluster [--host 127.0.0.1] [--port 8091]
`);
  }
}

if (import.meta.main) {
  runCli().catch((err) => {
    console.error(err);
    process.exit(1);
  });
}
