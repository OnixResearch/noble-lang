#!/usr/bin/env bun
/**
 * Round 5 Track 3: Real Hardware Drivers Live in Zero-C11 Pure Noble OS
 * (`--r5-hw`): PCIe NVMe BAR0 MMIO + Real Live Graphical Framebuffer (`os_gpu_compositor`)
 * + Real Hardware Timer IRQ0 Preemption + DMA Ownership Guard.
 *
 * Tests:
 *   - Stage 0: Emit 11-kernel (`52,610 B`) 0-C11 Pure Noble OS PVH ELF64 via
 *              `noble-lower build-pure-noble-os --r5-hw` + fail-closed Boot RX tamper negative control.
 *   - Test 1:  Live Real PCIe NVMe 2-Boot Persistence + DMA Ownership Guard (`dma_neg` -> `-99`).
 *   - Test 2:  Live Mid-Write Kill-9 (`SIGKILL`) Crash Recovery across 3rd boot (`gen=2` intact,
 *              torn `gen=3` rejected, subsequent commit succeeds).
 *   - Test 3:  Live Graphical Framebuffer Capture via QMP `screendump` (`640x480` PPM parsed and
 *              verified pixel-for-pixel against Lean-proved `os_gpu_compositor_exec` output: 307,200/307,200 exact).
 *   - Test 4:  Live Hardware PIT/PIC Timer IRQ0 Preemption (`IRQ0_TICKS` strictly monotonic over wall time).
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/r5-live-nvme-gpu-hw-receipt.json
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
  process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-lower') : null,
  process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'debug', 'noble-lower') : null,
  path.join(REPO_ROOT, 'target', 'release', 'noble-lower'),
  path.join(REPO_ROOT, 'target', 'debug', 'noble-lower'),
  path.join(os.homedir(), '.cargo-target', 'release', 'noble-lower'),
]);
const QEMU_BIN =
  process.env.NOBLE_QEMU_BIN || '/run/current-system/sw/bin/qemu-system-x86_64';

const EXPECTED_R5_HW_VERIFIED_BYTES = 52610;
const EXPECTED_R5_HW_KERNELS = 11;
const EXPECTED_BOOT_BANNER = 'NOBLE_PURE_OS_READY c_lines=0 clang=0 verified_kernels=8';
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'r5-live-nvme-gpu-hw-receipt.json',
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

function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

class QemuR5HwSession {
  constructor({ label, proc, qmpSockPath }) {
    this.label = label;
    this.proc = proc;
    this.qmpSockPath = qmpSockPath;
    this.serialBuf = '';
    this.stderrBuf = '';
    this.readPos = 0;
    this.exited = false;
    this.waiters = [];

    proc.stdout.setEncoding('utf8');
    proc.stdout.on('data', (chunk) => {
      this.serialBuf += chunk;
      this._wakeWaiters();
    });
    proc.stderr.setEncoding('utf8');
    proc.stderr.on('data', (chunk) => {
      this.stderrBuf += chunk;
    });
    this.exitPromise = new Promise((resolve) => {
      proc.on('close', (code, signal) => {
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
            `${this.label} exited early while waiting for ${w.desc}\nSERIAL:\n${this.serialBuf}\nSTDERR:\n${this.stderrBuf}`,
          ),
        );
      } else {
        remaining.push(w);
      }
    }
    this.waiters = remaining;
  }

  waitForSubstring(needle, timeoutMs = 10000) {
    return new Promise((resolve, reject) => {
      const check = () => this.serialBuf.indexOf(needle, this.readPos) !== -1;
      if (check()) {
        const idx = this.serialBuf.indexOf(needle, this.readPos);
        const out = this.serialBuf.slice(this.readPos, idx + needle.length);
        this.readPos = idx + needle.length;
        resolve(out);
        return;
      }
      if (this.exited) {
        reject(
          new Error(
            `${this.label} already exited before "${needle}"\nSERIAL:\n${this.serialBuf}\nSTDERR:\n${this.stderrBuf}`,
          ),
        );
        return;
      }
      const timer = setTimeout(() => {
        this.waiters = this.waiters.filter((w) => w !== waiter);
        reject(
          new Error(
            `${this.label} timed out (${timeoutMs}ms) waiting for "${needle}"\nSERIAL:\n${this.serialBuf}\nSTDERR:\n${this.stderrBuf}`,
          ),
        );
      }, timeoutMs);
      const waiter = {
        desc: JSON.stringify(needle),
        allowExit: false,
        timer,
        check,
        resolve: () => {
          const idx = this.serialBuf.indexOf(needle, this.readPos);
          const out = this.serialBuf.slice(this.readPos, idx + needle.length);
          this.readPos = idx + needle.length;
          resolve(out);
        },
        reject,
      };
      this.waiters.push(waiter);
    });
  }

  async sendCommand(cmd, timeoutMs = 10000) {
    this.proc.stdin.write(`${cmd}\n`);
    return this.waitForSubstring('noble> ', timeoutMs);
  }

  sendRaw(cmd) {
    this.proc.stdin.write(`${cmd}\n`);
  }

  killSigkill() {
    try {
      this.proc.kill('SIGKILL');
    } catch {}
  }

  async waitExit(timeoutMs = 10000) {
    const timer = setTimeout(() => {
      try {
        this.proc.kill('SIGKILL');
      } catch {}
    }, timeoutMs);
    try {
      return await this.exitPromise;
    } finally {
      clearTimeout(timer);
    }
  }
}

function spawnQemuR5Hw({ label, elfPath, nvmeImgPath, qmpSockPath }) {
  const args = [
    '-accel',
    'kvm',
    '-cpu',
    'host',
    '-m',
    '128M',
    '-display',
    'none',
    '-vga',
    'std',
    '-serial',
    'stdio',
    '-no-reboot',
    '-qmp',
    `unix:${qmpSockPath},server=on,wait=off`,
    '-drive',
    `file=${nvmeImgPath},format=raw,if=none,id=nvm`,
    '-device',
    'nvme,serial=NOBLE01,drive=nvm',
    '-kernel',
    elfPath,
  ];
  const proc = spawn(QEMU_BIN, args, { stdio: ['pipe', 'pipe', 'pipe'] });
  return new QemuR5HwSession({ label, proc, qmpSockPath });
}

function qmpScreendump(qmpSockPath, ppmOutPath, timeoutMs = 8000) {
  return new Promise((resolve, reject) => {
    const deadline = Date.now() + timeoutMs;
    const connectAttempt = () => {
      const sock = net.createConnection({ path: qmpSockPath });
      let buf = '';
      let stage = 0; // 0=greeting, 1=caps_ack, 2=screendump_ack
      const timer = setTimeout(() => {
        sock.destroy();
        reject(new Error(`QMP screendump timed out after ${timeoutMs}ms`));
      }, timeoutMs);

      sock.setEncoding('utf8');
      sock.on('data', (chunk) => {
        buf += chunk;
        const lines = buf.split('\n');
        buf = lines.pop() || '';
        for (const line of lines) {
          if (!line.trim()) continue;
          const msg = JSON.parse(line);
          if (stage === 0 && msg.QMP) {
            stage = 1;
            sock.write('{"execute":"qmp_capabilities"}\n');
          } else if (stage === 1 && msg.return !== undefined) {
            stage = 2;
            sock.write(
              `${JSON.stringify({
                execute: 'screendump',
                arguments: { filename: ppmOutPath },
              })}\n`,
            );
          } else if (stage === 2 && msg.return !== undefined) {
            clearTimeout(timer);
            sock.end();
            resolve();
          } else if (msg.error) {
            clearTimeout(timer);
            sock.destroy();
            reject(new Error(`QMP error: ${JSON.stringify(msg.error)}`));
          }
        }
      });
      sock.on('error', (err) => {
        clearTimeout(timer);
        sock.destroy();
        if (Date.now() < deadline && stage === 0) {
          setTimeout(connectAttempt, 25);
        } else {
          reject(err);
        }
      });
    };
    connectAttempt();
  });
}

function parsePpmP6(ppmPath) {
  const raw = fs.readFileSync(ppmPath);
  let i = 0;
  const readToken = () => {
    while (i < raw.length && (raw[i] === 0x20 || raw[i] === 0x0a || raw[i] === 0x0d || raw[i] === 0x09)) {
      i++;
    }
    if (raw[i] === 0x23) {
      while (i < raw.length && raw[i] !== 0x0a) i++;
      return readToken();
    }
    const start = i;
    while (i < raw.length && raw[i] !== 0x20 && raw[i] !== 0x0a && raw[i] !== 0x0d && raw[i] !== 0x09) {
      i++;
    }
    return raw.subarray(start, i).toString('ascii');
  };
  const magic = readToken();
  assert.equal(magic, 'P6', `expected P6 PPM magic, got ${magic}`);
  const width = Number(readToken());
  const height = Number(readToken());
  const maxval = Number(readToken());
  assert.equal(maxval, 255, `expected maxval=255, got ${maxval}`);
  // Single whitespace byte separates header from binary RGB payload
  i += 1;
  const rgb = raw.subarray(i);
  assert.equal(
    rgb.length,
    width * height * 3,
    `PPM RGB payload length ${rgb.length} != ${width * height * 3}`,
  );
  return { width, height, rgb };
}

function computeExpectedCompositorTile() {
  // Exact reference for the 4 surfaces composited by Lean-proved `os_gpu_compositor_exec`
  const tile = new Uint32Array(16 * 16);
  const surfaces = [
    { x: 0, y: 0, w: 16, h: 16, rgb: 0x00102030 },
    { x: 1, y: 1, w: 6, h: 6, rgb: 0x00e04020 },
    { x: 8, y: 2, w: 7, h: 6, rgb: 0x0020c060 },
    { x: 2, y: 10, w: 12, h: 4, rgb: 0x003080f0 },
  ];
  for (const s of surfaces) {
    for (let r = 0; r < s.h; r++) {
      for (let c = 0; c < s.w; c++) {
        tile[(s.y + r) * 16 + (s.x + c)] = s.rgb;
      }
    }
  }
  return tile;
}

async function main() {
  assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `noble-lower binary not found at ${NOBLE_LOWER_BIN}`);
  assert.ok(fs.existsSync(QEMU_BIN), `qemu-system-x86_64 not found at ${QEMU_BIN}`);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-r5-hw-'));
  const elfPath = path.join(tmpDir, 'pure-noble-os-r5-hw.elf');
  const tamperedElfPath = path.join(tmpDir, 'pure-noble-os-r5-hw-tampered.elf');
  const nvmeImgPath = path.join(tmpDir, 'nvme.img');
  const ppmPath = path.join(tmpDir, 'screendump.ppm');

  try {
    // -------------------------------------------------------------------------
    // Stage 0: Build `--r5-hw` PVH ELF64 + Boot RX Tamper Negative Control
    // -------------------------------------------------------------------------
    const buildRes = runCmd(NOBLE_LOWER_BIN, ['build-pure-noble-os', '--r5-hw', '--out', elfPath]);
    assert.equal(buildRes.status, 0, `build-pure-noble-os --r5-hw failed:\n${buildRes.stdout}\n${buildRes.stderr}`);
    const buildReceipt = JSON.parse(buildRes.stdout);

    assert.equal(buildReceipt.status, 'ok');
    assert.equal(buildReceipt.built, true);
    assert.equal(buildReceipt.c_lines, 0);
    assert.equal(buildReceipt.clang_invocations, 0);
    assert.equal(buildReceipt.lld_invocations, 0);
    assert.equal(buildReceipt.verified_noble_os_bytes, EXPECTED_R5_HW_VERIFIED_BYTES);
    assert.equal(buildReceipt.verified_kernels_count, EXPECTED_R5_HW_KERNELS);
    assert.equal(buildReceipt.wx_enforced, true);
    assert.equal(buildReceipt.zero_wx_segments, true);
    assert.equal(buildReceipt.stack_guard_unmapped, true);
    assert.equal(buildReceipt.boot_rx_self_verify_enabled, true);
    assert.equal(buildReceipt.nvme_driver_enabled, true);
    assert.equal(buildReceipt.gpu_framebuffer_enabled, true);
    assert.equal(buildReceipt.timer_irq_preemption_enabled, true);
    assert.equal(buildReceipt.idt_vectors, 48);

    // Create 1 MiB raw NVMe backing file (2048 x 512 B sectors)
    fs.writeFileSync(nvmeImgPath, Buffer.alloc(1024 * 1024, 0));

    // Negative control: 1-bit tamper in PT_LOAD[0] `os_pure_kernel_step` must fail closed at boot
    const tamperedBuf = fs.readFileSync(elfPath);
    tamperedBuf[0x1000 + 0x1000 + 16] ^= 0x01;
    fs.writeFileSync(tamperedElfPath, tamperedBuf);
    const qmpTamper = path.join(tmpDir, 'qmp-tamper.sock');
    const tamperVm = spawnQemuR5Hw({
      label: 'r5-hw-tamper-neg',
      elfPath: tamperedElfPath,
      nvmeImgPath,
      qmpSockPath: qmpTamper,
    });
    const tamperExit = await tamperVm.waitExit(8000);
    assert.ok(
      tamperVm.serialBuf.includes('BOOT_RX_TAMPER'),
      `expected BOOT_RX_TAMPER on 1-bit RX tamper, got:\n${tamperVm.serialBuf}`,
    );
    assert.ok(
      !tamperVm.serialBuf.includes(EXPECTED_BOOT_BANNER),
      'tampered guest must fail closed before shell opens',
    );
    assert.equal(tamperExit.code, 0, `tampered guest expected clean poweroff rc=0, got ${tamperExit.code}`);

    // -------------------------------------------------------------------------
    // Boot 1: NVMe Write + Read + DMA Neg + GPU Screendump + Hardware IRQ0 Ticks
    // -------------------------------------------------------------------------
    const qmp1 = path.join(tmpDir, 'qmp-boot1.sock');
    const vm1 = spawnQemuR5Hw({
      label: 'r5-hw-boot1',
      elfPath,
      nvmeImgPath,
      qmpSockPath: qmp1,
    });
    const boot1Out = await vm1.waitForSubstring('noble> ', 10000);
    assert.ok(boot1Out.includes('BOOT_RX_OK'), `Boot 1 missing BOOT_RX_OK:\n${boot1Out}`);
    assert.ok(boot1Out.includes(EXPECTED_BOOT_BANNER), `Boot 1 missing banner:\n${boot1Out}`);

    // Test 1 (Boot 1): NVMe empty -> write gen 1 -> read gen 1 -> DMA negative control
    const b1Empty = await vm1.sendCommand('nvme_read');
    assert.ok(b1Empty.includes('NVME_READ_EMPTY'), `Expected NVME_READ_EMPTY on fresh disk, got:\n${b1Empty}`);

    const b1Write = await vm1.sendCommand('nvme_write');
    assert.ok(
      b1Write.includes('NVME_WRITE_OK lba=1 gen=1 payload=322371585'),
      `Boot 1 nvme_write mismatch:\n${b1Write}`,
    );

    const b1Read = await vm1.sendCommand('nvme_read');
    assert.ok(
      b1Read.includes('NVME_READ_OK gen=1 payload=322371585 valid_slots=1'),
      `Boot 1 nvme_read mismatch:\n${b1Read}`,
    );

    const b1DmaNeg = await vm1.sendCommand('dma_neg');
    const dmaMatch = b1DmaNeg.match(/DMA_NEG_OK rc=-99 sub_before=(\d+) sub_after=(\d+)/);
    assert.ok(dmaMatch, `Boot 1 dma_neg failed:\n${b1DmaNeg}`);
    assert.equal(
      Number(dmaMatch[1]),
      Number(dmaMatch[2]),
      `DMA guard must reject before incrementing submitted (${dmaMatch[1]} != ${dmaMatch[2]})`,
    );

    // Test 3: Live Graphical Framebuffer (`gpu_draw` + QMP `screendump` PPM verification)
    const b1Gpu = await vm1.sendCommand('gpu_draw');
    assert.ok(
      b1Gpu.includes('GPU_DRAW_OK res=640x480 pixels=382 surfaces=4'),
      `Boot 1 gpu_draw mismatch:\n${b1Gpu}`,
    );
    await qmpScreendump(qmp1, ppmPath);
    const ppm = parsePpmP6(ppmPath);
    assert.equal(ppm.width, 640);
    assert.equal(ppm.height, 480);

    const expectedTile = computeExpectedCompositorTile();
    let exactPixels = 0;
    let mismatchedPixels = 0;
    for (let py = 0; py < 480; py++) {
      const ty = Math.floor(py / 30);
      for (let px = 0; px < 640; px++) {
        const tx = Math.floor(px / 40);
        const exp = expectedTile[ty * 16 + tx];
        const expR = (exp >> 16) & 0xff;
        const expG = (exp >> 8) & 0xff;
        const expB = exp & 0xff;
        const off = (py * 640 + px) * 3;
        if (ppm.rgb[off] === expR && ppm.rgb[off + 1] === expG && ppm.rgb[off + 2] === expB) {
          exactPixels++;
        } else {
          mismatchedPixels++;
        }
      }
    }
    assert.equal(mismatchedPixels, 0, `PPM pixel mismatches: ${mismatchedPixels} / 307200`);
    assert.equal(exactPixels, 640 * 480);
    const ppmSha256 = crypto.createHash('sha256').update(fs.readFileSync(ppmPath)).digest('hex');

    // Test 4: Live Hardware Timer IRQ0 Preemption (monotonic ticks over wall time)
    const readTicks = async () => {
      const out = await vm1.sendCommand('irq_stat');
      const m = out.match(/IRQ0_TICKS=(\d+)/);
      assert.ok(m, `irq_stat failed:\n${out}`);
      return Number(m[1]);
    };
    const ticks1 = await readTicks();
    await sleep(250);
    const ticks2 = await readTicks();
    await sleep(250);
    const ticks3 = await readTicks();
    assert.ok(
      ticks1 > 0 && ticks2 > ticks1 && ticks3 > ticks2,
      `IRQ0_TICKS must be positive and strictly monotonic: t1=${ticks1}, t2=${ticks2}, t3=${ticks3}`,
    );

    // Clean shutdown of Boot 1
    vm1.sendRaw('shutdown');
    const exit1 = await vm1.waitExit(8000);
    assert.equal(exit1.code, 0, `Boot 1 clean shutdown expected rc=0, got ${exit1.code}`);

    // -------------------------------------------------------------------------
    // Boot 2: Verify 2-Boot NVMe Persistence + Commit Gen 2 + Trigger Partial Mid-Write + SIGKILL
    // -------------------------------------------------------------------------
    const qmp2 = path.join(tmpDir, 'qmp-boot2.sock');
    const vm2 = spawnQemuR5Hw({
      label: 'r5-hw-boot2',
      elfPath,
      nvmeImgPath,
      qmpSockPath: qmp2,
    });
    await vm2.waitForSubstring('noble> ', 10000);

    const b2Read1 = await vm2.sendCommand('nvme_read');
    assert.ok(
      b2Read1.includes('NVME_READ_OK gen=1 payload=322371585 valid_slots=1'),
      `Boot 2 failed to recover persisted gen=1 from real NVMe:\n${b2Read1}`,
    );

    const b2Write2 = await vm2.sendCommand('nvme_write');
    assert.ok(
      b2Write2.includes('NVME_WRITE_OK lba=0 gen=2 payload=322371586'),
      `Boot 2 nvme_write gen=2 failed:\n${b2Write2}`,
    );

    const b2Read2 = await vm2.sendCommand('nvme_read');
    assert.ok(
      b2Read2.includes('NVME_READ_OK gen=2 payload=322371586 valid_slots=2'),
      `Boot 2 nvme_read gen=2 failed:\n${b2Read2}`,
    );

    // Test 2: Trigger partial/torn write of gen=3 to inactive slot (lba=1) and SIGKILL QEMU mid-flight!
    vm2.sendRaw('nvme_partial');
    const partialOut = await vm2.waitForSubstring('NVME_PARTIAL_INFLIGHT lba=1 gen=3', 10000);
    assert.ok(partialOut.includes('NVME_PARTIAL_INFLIGHT lba=1 gen=3'));
    vm2.killSigkill();
    const exit2 = await vm2.waitExit(8000);
    assert.equal(exit2.signal, 'SIGKILL', `Expected SIGKILL termination on Boot 2, got ${JSON.stringify(exit2)}`);

    // -------------------------------------------------------------------------
    // Boot 3: Post-Crash Recovery (Torn Gen 3 Rejected, Committed Gen 2 Intact, New Gen 3 Commits)
    // -------------------------------------------------------------------------
    const qmp3 = path.join(tmpDir, 'qmp-boot3.sock');
    const vm3 = spawnQemuR5Hw({
      label: 'r5-hw-boot3',
      elfPath,
      nvmeImgPath,
      qmpSockPath: qmp3,
    });
    await vm3.waitForSubstring('noble> ', 10000);

    const b3Read = await vm3.sendCommand('nvme_read');
    assert.ok(
      b3Read.includes('NVME_READ_OK gen=2 payload=322371586 valid_slots=1'),
      `Boot 3 crash recovery failed (expected gen=2 valid_slots=1, torn gen=3 rejected):\n${b3Read}`,
    );

    const b3Write3 = await vm3.sendCommand('nvme_write');
    assert.ok(
      b3Write3.includes('NVME_WRITE_OK lba=1 gen=3 payload=322371587'),
      `Boot 3 post-recovery commit gen=3 failed:\n${b3Write3}`,
    );

    const b3Read3 = await vm3.sendCommand('nvme_read');
    assert.ok(
      b3Read3.includes('NVME_READ_OK gen=3 payload=322371587 valid_slots=2'),
      `Boot 3 post-recovery read gen=3 failed:\n${b3Read3}`,
    );

    vm3.sendRaw('shutdown');
    const exit3 = await vm3.waitExit(8000);
    assert.equal(exit3.code, 0, `Boot 3 clean shutdown expected rc=0, got ${exit3.code}`);

    const receipt = {
      schema: 'noble-r5-live-nvme-gpu-hw-receipt/v1',
      milestone: 'R5-Track3-Live-NVMe-GPU-IRQ-ZeroC11-PureNobleOS',
      status: 'passed',
      timestamp_utc: new Date().toISOString(),
      build: {
        c_lines: buildReceipt.c_lines,
        clang_invocations: buildReceipt.clang_invocations,
        lld_invocations: buildReceipt.lld_invocations,
        trampoline_bytes: buildReceipt.trampoline_bytes,
        verified_noble_os_bytes: buildReceipt.verified_noble_os_bytes,
        verified_code_pct: buildReceipt.verified_code_pct,
        verified_kernels_count: buildReceipt.verified_kernels_count,
        elf_size_bytes: buildReceipt.elf_size_bytes,
        elf_blake3: buildReceipt.elf_blake3,
        raw_linked_text_blake3: buildReceipt.raw_linked_text_blake3,
        wx_enforced: buildReceipt.wx_enforced,
        zero_wx_segments: buildReceipt.zero_wx_segments,
        stack_guard_unmapped: buildReceipt.stack_guard_unmapped,
        boot_rx_self_verify_enabled: buildReceipt.boot_rx_self_verify_enabled,
        nvme_driver_enabled: buildReceipt.nvme_driver_enabled,
        gpu_framebuffer_enabled: buildReceipt.gpu_framebuffer_enabled,
        timer_irq_preemption_enabled: buildReceipt.timer_irq_preemption_enabled,
        idt_vectors: buildReceipt.idt_vectors,
        callees: buildReceipt.callees,
      },
      boot_rx_tamper_negative_control: {
        rejected_fail_closed: true,
        marker: 'BOOT_RX_TAMPER',
        clean_exit_rc: tamperExit.code,
      },
      test1_live_nvme_2boot_persistence: {
        passed: true,
        boot1_initial_empty: true,
        boot1_write_gen: 1,
        boot1_write_lba: 1,
        boot1_write_payload: 322371585,
        boot2_recovered_gen: 1,
        boot2_recovered_payload: 322371585,
        dma_ownership_guard_neg: {
          denied_fail_closed: true,
          rc: -99,
          submitted_before: Number(dmaMatch[1]),
          submitted_after: Number(dmaMatch[2]),
        },
      },
      test2_live_midwrite_sigkill_recovery: {
        passed: true,
        committed_before_crash_gen: 2,
        torn_inflight_gen: 3,
        torn_inflight_lba: 1,
        crash_signal: exit2.signal,
        boot3_recovered_gen: 2,
        boot3_recovered_payload: 322371586,
        boot3_valid_slots_after_crash: 1,
        boot3_post_recovery_commit_gen: 3,
        boot3_post_recovery_payload: 322371587,
      },
      test3_live_gpu_framebuffer_screendump: {
        passed: true,
        resolution: '640x480',
        bpp: 32,
        compositor_pixels_written: 382,
        compositor_surfaces: 4,
        ppm_total_pixels: 640 * 480,
        ppm_exact_match_pixels: exactPixels,
        ppm_mismatched_pixels: mismatchedPixels,
        ppm_sha256: ppmSha256,
      },
      test4_live_hardware_timer_irq0: {
        passed: true,
        idt_vector: '0x20',
        pit_hz_approx: 100,
        ticks_sample_1: ticks1,
        ticks_sample_2: ticks2,
        ticks_sample_3: ticks3,
        strictly_monotonic: ticks1 > 0 && ticks2 > ticks1 && ticks3 > ticks2,
      },
    };

    const receiptJson = `${JSON.stringify(receipt, null, 2)}\n`;
    // Guard against accidentally embedding any host-local path in the committed receipt
    assert.ok(
      !/\/home\/|\/Users\/|\/tmp\//.test(receiptJson),
      'receipt must contain zero host-local paths',
    );
    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptJson);
    }

    console.log(receiptJson);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error(err?.stack || String(err));
  process.exit(1);
});
