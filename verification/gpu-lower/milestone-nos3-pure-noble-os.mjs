#!/usr/bin/env bun
/**
 * Milestone NOS-3 Part B: Zero-C11, Zero-Clang, Zero-`ld.lld` Pure Noble PVH OS
 * End-to-End Live Verification Harness (Cloud Hypervisor 54.0 + QEMU 11.1.2 KVM)
 *
 * Stages:
 *   - Stage 1: Emit standalone PVH ELF64 via `noble-lower build-pure-noble-os`
 *              and verify 0 C11 lines, 0 Clang, 0 ld.lld, exact 41,219 B Lean-proved
 *              Pure Noble OS kernel (`c1163e6918242dc0a9d29fe628b78fdb4e9d90d790d2c3ce8c301c51a484b191`),
 *              < 512 B raw PVH/W^X/COM1/poweroff trampoline, 0 W+X PT_LOAD segments,
 *              and valid XEN_ELFNOTE_PHYS32_ENTRY.
 *   - Stage 2: Boot LIVE in Cloud Hypervisor 54.0 (`--kernel ... --cpus boot=1
 *              --memory size=128M --console off --serial ...`), verify boot banner +
 *              ALL 16 interactive OS commands + negative controls (`ERR_HOTSWAP_ESCALATION`,
 *              `ERR_CAP_DENIED`, `ERR_SIP_TRANSFERRED`) + clean `shutdown` (`rc == 0`).
 *   - Stage 3: Boot LIVE in QEMU 11.1.2 KVM (`-accel kvm -cpu host -m 128M -nographic
 *              -no-reboot -kernel ...`), run the exact same full interactive OS session +
 *              negative controls + clean `shutdown` (`rc == 0`).
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/nos3-pure-noble-os-receipt.json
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

const EXPECTED_KERNEL_BYTES = 41219;
const EXPECTED_RAW_LINKED_TEXT_BLAKE3 =
  'c1163e6918242dc0a9d29fe628b78fdb4e9d90d790d2c3ce8c301c51a484b191';
const EXPECTED_BOOT_BANNER =
  'NOBLE_PURE_OS_READY c_lines=0 clang=0 verified_kernels=8';
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'nos3-pure-noble-os-receipt.json',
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

  waitUntil(desc, check, timeoutMs = 8000, allowExit = false) {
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

  async execSerial(cmd, timeoutMs = 6000) {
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

async function spawnCloudHypervisorPureOs(elfPath, sockPath) {
  try {
    fs.unlinkSync(sockPath);
  } catch {}
  const args = [
    '--kernel',
    elfPath,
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
    label: 'Cloud Hypervisor 54.0 Pure Noble OS',
    proc,
    tBootStart,
    writeFn: (s) => sock.write(s),
    closeTransportFn: () => sock.destroy(),
    sockPath,
  });
  vm.attachSerialStream(sock);
  return vm;
}

async function spawnQemuPureOs(elfPath) {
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
  ];
  const tBootStart = process.hrtime.bigint();
  const proc = spawn(QEMU_BIN, args, { stdio: ['pipe', 'pipe', 'pipe'] });
  const vm = new PureNobleOsVmSession({
    label: 'QEMU 11.1.2 KVM Pure Noble OS',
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

function auditElfInJs(elfPath) {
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
  let pvhPhys32Entry = null;
  for (let i = 0; i < phnum; i++) {
    const base = phoff + i * phentsize;
    const pType = buf.readUInt32LE(base);
    const pFlags = buf.readUInt32LE(base + 4);
    const pOffset = Number(buf.readBigUInt64LE(base + 8));
    const pFilesz = Number(buf.readBigUInt64LE(base + 32));
    if (pType === 1) {
      ptLoadCount++;
      if ((pFlags & 0x3) === 0x3) {
        wxSegments++;
      }
    } else if (pType === 4) {
      const namesz = buf.readUInt32LE(pOffset);
      const descsz = buf.readUInt32LE(pOffset + 4);
      const nType = buf.readUInt32LE(pOffset + 8);
      const owner = buf.subarray(pOffset + 12, pOffset + 16).toString('binary');
      if (namesz === 4 && descsz === 4 && nType === 18 && owner === 'Xen\0') {
        pvhPhys32Entry = buf.readUInt32LE(pOffset + 16);
      }
    }
  }
  assert.equal(ptLoadCount, 2, 'expected exactly 2 PT_LOAD segments (RX + RW)');
  assert.equal(wxSegments, 0, 'W+X PT_LOAD segment forbidden');
  assert.equal(pvhPhys32Entry, 0x00200000, 'missing or invalid XEN_ELFNOTE_PHYS32_ENTRY');
  return {
    elf_size_bytes: buf.length,
    pt_load_count: ptLoadCount,
    wx_segments: wxSegments,
    pvh_phys32_entry_hex: `0x${pvhPhys32Entry.toString(16).padStart(8, '0')}`,
  };
}

const INTERACTIVE_COMMAND_SUITE = [
  {
    cmd: 'help',
    expected:
      'CMDS: help ps schemes mem ls cat write mkfs get set del spawn step hotswap mesh shutdown',
  },
  { cmd: 'ps', expected: 'PS OK a=1 h=0 m=0 s=1 w=0' },
  { cmd: 'schemes', expected: 'SCHEMES: tty: sys: net: kv: proc: blk: fs: exec: mesh:' },
  { cmd: 'mem', expected: 'MEM: PURE_NOBLE_WX c_lines=0 clang=0 world=16384B' },
  { cmd: 'mkfs', expected: 'MKFS_OK' },
  { cmd: 'write hello', expected: 'WRITE_OK' },
  { cmd: 'ls', expected: 'LS OK count=1' },
  { cmd: 'cat fs:hello', expected: 'FS_OK' },
  { cmd: 'cat sys:rings', expected: 'RINGS OK' },
  { cmd: 'set k1 pure_noble', expected: 'KV_OK' },
  { cmd: 'get k1', expected: 'KV_OK pure_noble' },
  { cmd: 'cat kv:k1', expected: 'KV_OK pure_noble' },
  { cmd: 'del k1', expected: 'KV_OK' },
  { cmd: 'get k1', expected: 'KV_MISS' },
  { cmd: 'spawn', expected: 'SPAWN_OK' },
  { cmd: 'ps', expected: 'PS OK a=2 h=0 m=0 s=1 w=0' },
  { cmd: 'step', expected: 'STEP_OK' },
  { cmd: 'hotswap', expected: 'HOTSWAP_OK' },
  { cmd: 'hotswap escalate', expected: 'ERR_HOTSWAP_ESCALATION' },
  { cmd: 'mesh', expected: 'MESH_OK' },
  { cmd: 'mesh deny', expected: 'ERR_CAP_DENIED' },
  { cmd: 'mesh migrate', expected: 'MESH_OK' },
  { cmd: 'step', expected: 'ERR_SIP_TRANSFERRED' },
  { cmd: 'ps', expected: 'PS OK a=2 h=1 m=1 s=3 w=1' },
];

async function runLiveInteractiveSession(vm, vmmName) {
  const { bootMs, banner } = await vm.waitForBootBanner(10000);
  assert.equal(banner, EXPECTED_BOOT_BANNER, `${vmmName}: unexpected boot banner: ${banner}`);

  const results = [];
  for (const { cmd, expected } of INTERACTIVE_COMMAND_SUITE) {
    const actual = await vm.execSerial(cmd, 6000);
    assert.equal(
      actual,
      expected,
      `${vmmName}: command "${cmd}" mismatch: expected ${JSON.stringify(expected)}, got ${JSON.stringify(actual)}`,
    );
    results.push({ cmd, output: actual, passed: true });
  }

  const { exitCode, signal, shutdownOut } = await vm.shutdownViaSerial(10000);
  assert.equal(
    exitCode,
    0,
    `${vmmName}: clean shutdown expected exit code 0, got code=${exitCode} signal=${signal}`,
  );
  assert.equal(
    shutdownOut,
    'NOBLE_PURE_OS_SHUTDOWN',
    `${vmmName}: unexpected shutdown banner: ${JSON.stringify(shutdownOut)}`,
  );

  return {
    vmm: vmmName,
    boot_to_banner_ms: bootMs,
    boot_banner: banner,
    commands_passed: results.length,
    commands_total: INTERACTIVE_COMMAND_SUITE.length,
    shutdown_banner: shutdownOut,
    shutdown_exit_code: exitCode,
    command_transcript: results,
  };
}

async function main() {
  const tStart = performance.now();

  assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `Missing noble-lower binary: ${NOBLE_LOWER_BIN}`);
  assert.ok(fs.existsSync(CLOUD_HYPERVISOR_BIN), `Missing cloud-hypervisor: ${CLOUD_HYPERVISOR_BIN}`);
  assert.ok(fs.existsSync(QEMU_BIN), `Missing qemu-system-x86_64: ${QEMU_BIN}`);
  assert.ok(fs.existsSync('/dev/kvm'), 'Missing /dev/kvm');

  const chVersion = runCmd(CLOUD_HYPERVISOR_BIN, ['--version']).stdout.trim();
  const qemuVersion = runCmd(QEMU_BIN, ['--version']).stdout.split('\n')[0].trim();

  const elfPath = '/tmp/noble-nos3-b-pure.elf';
  const chSockPath = path.join(os.tmpdir(), `noble-nos3-b-chv-${process.pid}.sock`);

  let activeVm = null;
  try {
    // ========================================================================
    // Stage 1: Pure Rust Zero-C11, Zero-Clang, Zero-ld.lld PVH ELF Emission
    // ========================================================================
    console.log('\n=== [Stage 1] Pure Rust Zero-C11 / Zero-Clang / Zero-ld.lld PVH ELF Emission ===');
    const buildRes = runCmd(NOBLE_LOWER_BIN, ['build-pure-noble-os', '--out', elfPath]);
    assert.equal(
      buildRes.status,
      0,
      `noble-lower build-pure-noble-os failed (rc=${buildRes.status}):\n${buildRes.stdout}\n${buildRes.stderr}`,
    );
    const buildReceipt = JSON.parse(buildRes.stdout);
    assert.equal(buildReceipt.status, 'ok');
    assert.equal(buildReceipt.built, true);
    assert.equal(buildReceipt.c_lines, 0, 'c_lines MUST be 0');
    assert.equal(buildReceipt.clang_invocations, 0, 'clang_invocations MUST be 0');
    assert.equal(buildReceipt.lld_invocations, 0, 'lld_invocations MUST be 0');
    assert.equal(buildReceipt.verified_noble_os_bytes, EXPECTED_KERNEL_BYTES);
    assert.equal(buildReceipt.raw_linked_text_blake3, EXPECTED_RAW_LINKED_TEXT_BLAKE3);
    assert.equal(buildReceipt.verified_kernels_count, 8);
    assert.equal(buildReceipt.wx_enforced, true);
    assert.equal(buildReceipt.zero_wx_segments, true);
    assert.equal(buildReceipt.stack_guard_unmapped, true);
    assert.ok(
      buildReceipt.trampoline_bytes > 0 && buildReceipt.trampoline_bytes < 512,
      `trampoline_bytes (${buildReceipt.trampoline_bytes}) must be in (0, 512)`,
    );

    const jsElfAudit = auditElfInJs(elfPath);
    console.log(
      `[Stage 1 PASS] elf=${buildReceipt.elf_size_bytes} B | trampoline=${buildReceipt.trampoline_bytes} B | verified=${buildReceipt.verified_noble_os_bytes} B (${buildReceipt.verified_code_pct}%) | c_lines=0 clang=0 lld=0 | wx_segments=0`,
    );

    // ========================================================================
    // Stage 2: Live Cloud Hypervisor 54.0 Interactive OS Verification
    // ========================================================================
    console.log('\n=== [Stage 2] Live Cloud Hypervisor 54.0 Boot + 16 Commands + Negative Controls ===');
    activeVm = await spawnCloudHypervisorPureOs(elfPath, chSockPath);
    const chResult = await runLiveInteractiveSession(activeVm, chVersion);
    activeVm = null;
    console.log(
      `[Stage 2 PASS] ${chVersion} booted in ${chResult.boot_to_banner_ms} ms | ${chResult.commands_passed}/${chResult.commands_total} checks passed | shutdown rc=${chResult.shutdown_exit_code}`,
    );

    // ========================================================================
    // Stage 3: Live QEMU 11.1.2 KVM Interactive OS Verification
    // ========================================================================
    console.log('\n=== [Stage 3] Live QEMU 11.1.2 KVM Boot + 16 Commands + Negative Controls ===');
    activeVm = await spawnQemuPureOs(elfPath);
    const qemuResult = await runLiveInteractiveSession(activeVm, qemuVersion);
    activeVm = null;
    console.log(
      `[Stage 3 PASS] ${qemuVersion} booted in ${qemuResult.boot_to_banner_ms} ms | ${qemuResult.commands_passed}/${qemuResult.commands_total} checks passed | shutdown rc=${qemuResult.shutdown_exit_code}`,
    );

    // ========================================================================
    // Write Clean Committed Receipt (ZERO host-local paths!)
    // ========================================================================
    const receipt = {
      schema: 'noble-nos3-pure-noble-os-receipt/v1',
      milestone: 'NOS-3-Part-B',
      status: 'passed',
      wall_ms: Number((performance.now() - tStart).toFixed(3)),
      build: {
        c_lines: buildReceipt.c_lines,
        clang_invocations: buildReceipt.clang_invocations,
        lld_invocations: buildReceipt.lld_invocations,
        trampoline_bytes: buildReceipt.trampoline_bytes,
        verified_noble_os_bytes: buildReceipt.verified_noble_os_bytes,
        verified_code_pct: buildReceipt.verified_code_pct,
        verified_kernels_count: buildReceipt.verified_kernels_count,
        raw_linked_text_blake3: buildReceipt.raw_linked_text_blake3,
        linked_text_blake3: buildReceipt.linked_text_blake3,
        elf_size_bytes: buildReceipt.elf_size_bytes,
        elf_blake3: buildReceipt.elf_blake3,
        pvh_phys32_entry_hex: buildReceipt.pvh_phys32_entry_hex,
        kernel_entry_vaddr_hex: buildReceipt.kernel_entry_vaddr_hex,
        wx_enforced: buildReceipt.wx_enforced,
        zero_wx_segments: buildReceipt.zero_wx_segments,
        stack_guard_unmapped: buildReceipt.stack_guard_unmapped,
        callees: buildReceipt.callees,
        independent_elf_audit: jsElfAudit,
      },
      live_cloud_hypervisor: chResult,
      live_qemu_kvm: qemuResult,
    };

    const receiptJson = `${JSON.stringify(receipt, null, 2)}\n`;
    assert.ok(
      !receiptJson.includes('/home/') &&
        !receiptJson.includes('/Users/') &&
        !receiptJson.includes('/tmp/'),
      'Receipt MUST NOT contain any host-local paths (/home/, /Users/, /tmp/)!',
    );

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptJson);
      console.log(`\n[RECEIPT] Wrote ${path.relative(REPO_ROOT, RECEIPT_PATH)}`);
    }

    console.log('\n=== ALL 3 STAGES PASSED LIVE (Zero-C11 Pure Noble PVH OS) ===');
  } finally {
    if (activeVm) {
      await activeVm.kill();
    }
    try {
      fs.unlinkSync(elfPath);
    } catch {}
    try {
      fs.unlinkSync(chSockPath);
    } catch {}
  }
}

main().catch((err) => {
  console.error('\n[NOS-3 Part B FAILED]', err);
  process.exit(1);
});
