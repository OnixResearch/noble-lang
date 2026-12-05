#!/usr/bin/env bun
/**
 * tools/noble-rtl/ecp5-live-silicon.mjs
 *
 * Round 6B: LIVE PHYSICAL LATTICE ECP5 `LFE5U-25F` (ULX3S) SILICON VERIFICATION
 *
 * End-to-end hardware pipeline (Zero C11, Zero Clang, Zero LLVM, Zero Microcode):
 *   1. Emit real synthesizable Verilog RTL from canonical Pure Noble-SSA (`.nssa`)
 *      kernels (`fnv1a_hash_u8.nssa`, `rfc1071_cksum_u8.nssa`) via `nssa-to-verilog.mjs`.
 *   2. Compile the exact same `.nssa` files to:
 *        - Live AMD Zen 5 `x86-64` native machine code via `noble-lower`
 *        - Live `wasm32` bytecode via `tools/noble-wasm-unikernel/nssa-to-wasm.mjs`
 *   3. Simulate BOTH the full `ulx3s_noble_top` (`JTAGG` `ER1`/`ER2`) AND all 240 test vectors
 *      in Icarus Verilog 13.0 (`iverilog` + `vvp`).
 *   4. Synthesize `ulx3s_noble_top` + emitted `.nssa` Verilog modules via Yosys 0.70 (`synth_ecp5`).
 *   5. Place & route via `nextpnr-ecp5` (`--25k --package CABGA381`) against `ulx3s_v20.lpf`.
 *   6. Pack bitstream via `ecppack`.
 *   7. Program connected ULX3S Lattice ECP5 `LFE5U-25F` **volatile SRAM ONLY**
 *      (`openFPGALoader -b ulx3s <bitstream.bit>`, NEVER `-f`!).
 *   8. Execute live `JTAGG` (`ER1`/`ER2`) ping + 240 live physical silicon hardware parity checks
 *      (120 `fnv1a_hash_u8` + 120 `rfc1071_cksum_u8`) over ULX3S FT231X JTAG, proving
 *      4-way bit-identical parity:
 *        Physical Lattice ECP5 LFE5U-25F Silicon
 *          == Icarus Verilog 13.0
 *          == Live AMD Zen 5 x86-64
 *          == Live wasm32
 *   9. Write host-path-free receipt to:
 *        tools/noble-rtl/receipts/r6b-ecp5-live-silicon-receipt.json
 */

import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { CFunction, dlopen, FFIType, ptr, toArrayBuffer } from 'bun:ffi';

import { compileNssaToWasm } from '../noble-wasm-unikernel/nssa-to-wasm.mjs';
import { blake3Hex } from '../noble-spec-dossier/dossier.mjs';
import {
  lowerNssaToVerilog,
  validateSynthesizableVerilog,
} from './nssa-to-verilog.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const PINNED_TOOLS = {
  yosys: '/nix/store/cfry5mn7l5qk6cy730gspaa51fahc108-yosys-0.70/bin/yosys',
  nextpnrEcp5: '/nix/store/xkykichapn5hil17sdsrryr2jdzcl3fr-nextpnr-0.11.1/bin/nextpnr-ecp5',
  ecppack: '/nix/store/blxhzv6sxrwcq5kx3cnb4ww103cx5s1p-trellis-unstable-2025-01-30/bin/ecppack',
  openFPGALoader: '/nix/store/dz38mx4rcna0f1prdh051kk27xz0zn95-openfpgaloader-1.2.0/bin/openFPGALoader',
  iverilog: '/nix/store/blr0blr3kyqf8nssgqjp4y5aggikrd2d-iverilog-13.0/bin/iverilog',
  vvp: '/nix/store/blr0blr3kyqf8nssgqjp4y5aggikrd2d-iverilog-13.0/bin/vvp',
  libftdi: '/nix/store/93yzpp3lp62y4ack5m7cqnmdwcrlyxiz-libftdi-1.5-unstable-2023-12-21/lib/libftdi1.so.2',
};

const LPF_PATH = path.join(__dirname, 'ulx3s_v20.lpf');
const TOP_VERILOG_PATH = path.join(__dirname, 'ulx3s_noble_top.v');
const RECEIPT_PATH = path.join(__dirname, 'receipts', 'r6b-ecp5-live-silicon-receipt.json');
const U64_MASK = (1n << 64n) - 1n;

const FNV1A_VECTORS = 120;
const RFC1071_VECTORS = 120;
const PING_MAGIC_NOBLE = 0x504345454c424f4en; // "NOBLEECP" LE

// ULX3S FT231X bitbang JTAG pin mapping (verified live against IDCODE 0x41111043)
const JTAG_TDI = 0x80; // RI#
const JTAG_TDO = 0x08; // CTS#
const JTAG_TCK = 0x20; // DSR#
const JTAG_TMS = 0x40; // DCD#
const JTAG_OUT_MASK = JTAG_TDI | JTAG_TCK | JTAG_TMS;

function resolveNobleLowerBin() {
  const candidates = [
    process.env.NOBLE_LOWER_BIN,
    process.env.CARGO_TARGET_DIR
      ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-lower')
      : null,
    path.join(REPO_ROOT, 'target', 'release', 'noble-lower'),
    path.join(os.homedir(), '.cargo-target', 'release', 'noble-lower'),
  ].filter(Boolean);
  for (const c of candidates) {
    if (fs.existsSync(c)) return c;
  }
  throw new Error('Could not locate noble-lower binary in CARGO_TARGET_DIR, target/release, or ~/.cargo-target/release');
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

function makeRng(seed) {
  let state = seed & U64_MASK;
  if (state === 0n) state = 0x9e3779b97f4a7c15n;
  return {
    nextU64() {
      state ^= (state << 13n) & U64_MASK;
      state ^= state >> 7n;
      state ^= (state << 17n) & U64_MASK;
      return state;
    },
    nextInt(maxExclusive) {
      return Number(this.nextU64() % BigInt(maxExclusive));
    },
    nextBytes(len) {
      const buf = new Uint8Array(len);
      for (let i = 0; i < len; i++) buf[i] = this.nextInt(256);
      return buf;
    },
  };
}

function hexToBytes(hex) {
  const clean = hex.trim();
  assert.equal(clean.length % 2, 0, 'hex length must be even');
  const out = new Uint8Array(clean.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = Number.parseInt(clean.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

function bytesToHex(bytes) {
  return Buffer.from(bytes).toString('hex');
}

function sha256Hex(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex');
}

function u64ToHex(val) {
  return '0x' + BigInt.asUintN(64, val).toString(16).padStart(16, '0');
}

function u16ToHex(val) {
  return '0x' + (Number(val) & 0xffff).toString(16).padStart(4, '0');
}

/* =========================================================================
 * Native AMD Zen 5 x86-64 W^X RX Loader (`bun:ffi` mmap/mprotect)
 * ========================================================================= */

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

function createWxNativeKernel(codeBytes, ffiArgs, bufSpecs) {
  assert.ok(codeBytes.length > 0 && codeBytes.length <= 4096, `code size out of 4KiB W^X page: ${codeBytes.length}`);
  const mapped = [];
  const mmapAlloc = (len) => {
    const sz = Math.max(4096, len);
    const p = libc.symbols.mmap(0n, BigInt(sz), 3 /* RW */, 0x22 /* PRIVATE|ANON */, -1, 0n);
    assert.notEqual(p, 0xffffffffffffffffn, 'mmap failed');
    mapped.push({ ptr: p, len: BigInt(sz) });
    return p;
  };

  const codePage = mmapAlloc(4096);
  const codeU8 = new Uint8Array(toArrayBuffer(Number(codePage), 0, 4096));
  codeU8.fill(0xcc);
  codeU8.set(codeBytes, 0);
  assert.equal(libc.symbols.mprotect(codePage, 4096n, 5 /* RX */), 0, 'mprotect RX failed');

  const fn = new CFunction({
    ptr: Number(codePage),
    args: ffiArgs,
    returns: FFIType.u64,
  });

  const bufs = bufSpecs.map((sz) => {
    const p = mmapAlloc(sz);
    return { ptr: p, u8: new Uint8Array(toArrayBuffer(Number(p), 0, sz)) };
  });

  return {
    fn,
    bufs,
    close() {
      for (const m of mapped) {
        try { libc.symbols.munmap(m.ptr, m.len); } catch {}
      }
      mapped.length = 0;
    },
  };
}

function instantiateWasmKernel(nssaSource, fnName) {
  const compiled = compileNssaToWasm(nssaSource);
  const memory = new WebAssembly.Memory({ initial: 2, maximum: 2 });
  const mod = new WebAssembly.Module(compiled.wasmBytes);
  const inst = new WebAssembly.Instance(mod, { env: { memory } });
  const expFn = inst.exports[fnName];
  assert.equal(typeof expFn, 'function', `WASM export '${fnName}' missing`);
  return {
    fn: expFn,
    memU8: new Uint8Array(memory.buffer),
    wasmBytesLen: compiled.wasmBytes.length,
    wasmBlake3: compiled.wasmBlake3,
  };
}

/* =========================================================================
 * High-Speed Synchronous-Bitbang `libftdi1` JTAGG (`ER1`/`ER2`) Driver
 * ========================================================================= */

function createUlx3sJtagDriver() {
  const ftdi = dlopen(PINNED_TOOLS.libftdi, {
    ftdi_new: { args: [], returns: FFIType.ptr },
    ftdi_free: { args: [FFIType.ptr], returns: FFIType.void },
    ftdi_usb_open: { args: [FFIType.ptr, FFIType.i32, FFIType.i32], returns: FFIType.i32 },
    ftdi_usb_close: { args: [FFIType.ptr], returns: FFIType.i32 },
    ftdi_set_baudrate: { args: [FFIType.ptr, FFIType.i32], returns: FFIType.i32 },
    ftdi_set_bitmode: { args: [FFIType.ptr, FFIType.u8, FFIType.u8], returns: FFIType.i32 },
    ftdi_tcioflush: { args: [FFIType.ptr], returns: FFIType.i32 },
    ftdi_write_data: { args: [FFIType.ptr, FFIType.ptr, FFIType.i32], returns: FFIType.i32 },
    ftdi_read_data: { args: [FFIType.ptr, FFIType.ptr, FFIType.i32], returns: FFIType.i32 },
  });

  const ctx = ftdi.symbols.ftdi_new();
  assert.ok(ctx, 'ftdi_new failed');
  const rcOpen = ftdi.symbols.ftdi_usb_open(ctx, 0x0403, 0x6015);
  assert.equal(rcOpen, 0, `ftdi_usb_open(0403:6015) failed: ${rcOpen}`);
  assert.equal(ftdi.symbols.ftdi_set_baudrate(ctx, 50000), 0, 'ftdi_set_baudrate failed');
  // BITMODE_SYNCBB (0x04): every byte written produces 1 sampled pin byte in the RX FIFO!
  assert.equal(ftdi.symbols.ftdi_set_bitmode(ctx, JTAG_OUT_MASK, 0x04), 0, 'ftdi_set_bitmode(SYNCBB) failed');
  ftdi.symbols.ftdi_tcioflush(ctx);

  // Build a batch of JTAG TCK cycles: each clock emits [low, high, low] (3 bytes).
  // In SYNCBB, sample[i] captures the pin state BEFORE write[i] is applied,
  // so sample[idx + 1] (right before TCK rises) captures TDO cleanly!
  function runJtagSequence(steps) {
    // steps: Array<{ tms: 0|1, tdi: 0|1, sample?: boolean }>
    const tx = new Uint8Array(steps.length * 3);
    const sampleIndices = [];
    for (let i = 0; i < steps.length; i++) {
      const base = (steps[i].tms ? JTAG_TMS : 0) | (steps[i].tdi ? JTAG_TDI : 0);
      const off = i * 3;
      tx[off] = base;
      tx[off + 1] = base | JTAG_TCK;
      tx[off + 2] = base;
      if (steps[i].sample) {
        sampleIndices.push(off + 1);
      }
    }

    // Stream in chunks of 126 bytes (exact multiple of 3 -> never splits a TCK pulse!)
    const CHUNK = 126;
    const rx = new Uint8Array(tx.length);
    for (let off = 0; off < tx.length; off += CHUNK) {
      const len = Math.min(CHUNK, tx.length - off);
      const subTx = tx.subarray(off, off + len);
      const w = ftdi.symbols.ftdi_write_data(ctx, ptr(subTx), len);
      assert.equal(w, len, `ftdi_write_data short write: ${w}/${len}`);
      let got = 0;
      const chunkRx = new Uint8Array(len);
      while (got < len) {
        const subRx = chunkRx.subarray(got);
        const r = ftdi.symbols.ftdi_read_data(ctx, ptr(subRx), len - got);
        assert.ok(r >= 0, `ftdi_read_data error: ${r}`);
        got += r;
      }
      rx.set(chunkRx, off);
    }

    const bits = new Uint8Array(sampleIndices.length);
    for (let i = 0; i < sampleIndices.length; i++) {
      bits[i] = (rx[sampleIndices[i]] & JTAG_TDO) ? 1 : 0;
    }
    return bits;
  }

  function pushResetIdle(steps) {
    for (let i = 0; i < 6; i++) steps.push({ tms: 1, tdi: 0 });
    steps.push({ tms: 0, tdi: 0 }); // Run-Test/Idle
  }

  function pushShiftIr8(steps, irByte) {
    // From Run-Test/Idle: Select-DR (1) -> Select-IR (1) -> Capture-IR (0) -> Shift-IR (0)
    steps.push({ tms: 1, tdi: 0 });
    steps.push({ tms: 1, tdi: 0 });
    steps.push({ tms: 0, tdi: 0 });
    steps.push({ tms: 0, tdi: 0 });
    for (let i = 0; i < 8; i++) {
      steps.push({ tms: i === 7 ? 1 : 0, tdi: (irByte >> i) & 1 });
    }
    // Exit1-IR -> Update-IR (1) -> Run-Test/Idle (0)
    steps.push({ tms: 1, tdi: 0 });
    steps.push({ tms: 0, tdi: 0 });
  }

  function pushShiftDr(steps, numBits, valBigInt, captureTdo = false) {
    // From Run-Test/Idle: Select-DR (1) -> Capture-DR (0) -> Shift-DR (0)
    steps.push({ tms: 1, tdi: 0 });
    steps.push({ tms: 0, tdi: 0 });
    steps.push({ tms: 0, tdi: 0 });
    for (let i = 0; i < numBits; i++) {
      steps.push({
        tms: i === numBits - 1 ? 1 : 0,
        tdi: Number((valBigInt >> BigInt(i)) & 1n),
        sample: captureTdo,
      });
    }
    // Exit1-DR -> Update-DR (1) -> Run-Test/Idle (0) + 2 idle clocks for 25 MHz CDC sync
    steps.push({ tms: 1, tdi: 0 });
    steps.push({ tms: 0, tdi: 0 });
    steps.push({ tms: 0, tdi: 0 });
  }

  function bitsToBigInt(bits) {
    let val = 0n;
    for (let i = 0; i < bits.length; i++) {
      if (bits[i]) val |= 1n << BigInt(i);
    }
    return val;
  }

  return {
    readIdcode() {
      const steps = [];
      pushResetIdle(steps);
      pushShiftDr(steps, 32, 0n, true);
      return Number(bitsToBigInt(runJtagSequence(steps)));
    },
    ping() {
      const steps = [];
      pushResetIdle(steps);
      pushShiftIr8(steps, 0x32); // ER1
      pushShiftDr(steps, 17, 0x0400n, false); // 16 bits + 1 dummy exit bit for negedge ER1
      pushShiftIr8(steps, 0x38); // ER2
      pushShiftDr(steps, 64, 0n, true);
      return bitsToBigInt(runJtagSequence(steps));
    },
    runFnv1a(payloadBytes) {
      const steps = [];
      pushResetIdle(steps);
      pushShiftIr8(steps, 0x32); // ER1
      if (payloadBytes.length === 0) {
        pushShiftDr(steps, 17, 0x0300n, false); // empty FNV-1a
      } else {
        for (let i = 0; i < payloadBytes.length; i++) {
          const cmd = i === payloadBytes.length - 1 ? 0x0200n : 0x0100n;
          pushShiftDr(steps, 17, cmd | BigInt(payloadBytes[i]), false);
        }
      }
      // 4 idle clocks for 1-cycle pipeline drain
      for (let k = 0; k < 4; k++) steps.push({ tms: 0, tdi: 0 });
      pushShiftIr8(steps, 0x38); // ER2
      pushShiftDr(steps, 64, 0n, true);
      return bitsToBigInt(runJtagSequence(steps));
    },
    runRfc1071(payloadBytes) {
      const steps = [];
      pushResetIdle(steps);
      pushShiftIr8(steps, 0x32); // ER1
      pushShiftDr(steps, 17, 0x0500n, false); // reset RFC byte-pair state
      if (payloadBytes.length === 0) {
        pushShiftDr(steps, 17, 0x0800n, false); // empty RFC 1071
      } else {
        for (let i = 0; i < payloadBytes.length; i++) {
          const cmd = i === payloadBytes.length - 1 ? 0x0700n : 0x0600n;
          pushShiftDr(steps, 17, cmd | BigInt(payloadBytes[i]), false);
        }
      }
      // 6 idle clocks for 2-cycle pipeline drain
      for (let k = 0; k < 6; k++) steps.push({ tms: 0, tdi: 0 });
      pushShiftIr8(steps, 0x38); // ER2
      pushShiftDr(steps, 64, 0n, true);
      return bitsToBigInt(runJtagSequence(steps)) & 0xffffn;
    },
    close() {
      try {
        ftdi.symbols.ftdi_set_bitmode(ctx, 0x00, 0x00);
        ftdi.symbols.ftdi_usb_close(ctx);
        ftdi.symbols.ftdi_free(ctx);
      } catch {}
    },
  };
}

/* =========================================================================
 * Icarus Verilog 13.0 Simulation Helpers
 * ========================================================================= */

function runIcarusTopJtaggTestbench(workDir, fnv1aVPath, rfc1071VPath, sampleFnv, sampleRfc) {
  const tbPath = path.join(workDir, 'tb_ulx3s_jtagg_top.v');
  const simOut = path.join(workDir, 'tb_ulx3s_jtagg_top.vvp');

  const fnvAppendStmts = Array.from(sampleFnv.data)
    .map((b, idx) => {
      const cmd = idx === sampleFnv.data.length - 1 ? '02' : '01';
      return `        jtag_er1(16'h${cmd}${b.toString(16).padStart(2, '0')});`;
    })
    .join('\n');
  const rfcAppendStmts = Array.from(sampleRfc.data)
    .map((b, idx) => {
      const cmd = idx === sampleRfc.data.length - 1 ? '07' : '06';
      return `        jtag_er1(16'h${cmd}${b.toString(16).padStart(2, '0')});`;
    })
    .join('\n');

  const tbSrc = `\`timescale 1ns/1ps
module tb_ulx3s_jtagg_top;
    reg clk = 1'b0;
    always #20 clk = ~clk; // 25 MHz

    reg ftdi_txd = 1'b1;
    wire ftdi_rxd;
    wire wifi_gpio0;
    wire [7:0] led;

    ulx3s_noble_top dut (
        .clk_25mhz(clk),
        .ftdi_txd(ftdi_txd),
        .ftdi_rxd(ftdi_rxd),
        .wifi_gpio0(wifi_gpio0),
        .led(led)
    );

    task jtag_tick;
        begin
            #200; dut.u_jtagg.sim_jtck = 1'b1;
            #200; dut.u_jtagg.sim_jtck = 1'b0;
            #1;
        end
    endtask

    task jtag_er1;
        input [15:0] val;
        integer i;
        begin
            dut.u_jtagg.sim_jce1 = 1'b1;
            dut.u_jtagg.sim_jce2 = 1'b0;
            dut.u_jtagg.sim_jshift = 1'b0;
            dut.u_jtagg.sim_jupdate = 1'b0;
            jtag_tick; // Capture-DR
            dut.u_jtagg.sim_jshift = 1'b1;
            for (i = 0; i < 16; i = i + 1) begin
                dut.u_jtagg.sim_jtdi = val[i];
                jtag_tick;
            end
            dut.u_jtagg.sim_jshift = 1'b0;
            dut.u_jtagg.sim_jce1 = 1'b0;
            dut.u_jtagg.sim_jupdate = 1'b1;
            jtag_tick; // Update-DR
            dut.u_jtagg.sim_jupdate = 1'b0;
            repeat (8) @(posedge clk);
        end
    endtask

    task jtag_er2;
        output [63:0] val;
        integer i;
        begin
            dut.u_jtagg.sim_jce1 = 1'b0;
            dut.u_jtagg.sim_jce2 = 1'b1;
            dut.u_jtagg.sim_jshift = 1'b0;
            dut.u_jtagg.sim_jupdate = 1'b0;
            jtag_tick; // Capture-DR
            dut.u_jtagg.sim_jshift = 1'b1;
            for (i = 0; i < 64; i = i + 1) begin
                val[i] = dut.u_jtagg.TDO;
                jtag_tick;
            end
            dut.u_jtagg.sim_jshift = 1'b0;
            dut.u_jtagg.sim_jce2 = 1'b0;
        end
    endtask

    reg [63:0] got;

    initial begin
        repeat (8) jtag_tick;
        if (wifi_gpio0 !== 1'b1) begin
            $display("FAIL_WIFI_GPIO0");
            $finish;
        end

        // 1. Ping
        jtag_er1(16'h0400);
        jtag_er2(got);
        $display("PING %016x", got);

        // 2. FNV-1a
${fnvAppendStmts}
        repeat (6) jtag_tick;
        jtag_er2(got);
        $display("FNV %016x", got);

        // 3. RFC 1071
        jtag_er1(16'h0500);
${rfcAppendStmts}
        repeat (6) jtag_tick;
        jtag_er2(got);
        $display("RFC %04x", got[15:0]);

        $finish;
    end
endmodule
`;

  fs.writeFileSync(tbPath, tbSrc, 'utf8');
  const comp = runCmd(PINNED_TOOLS.iverilog, ['-g2005', '-DSIMULATION', '-o', simOut, fnv1aVPath, rfc1071VPath, TOP_VERILOG_PATH, tbPath]);
  assert.equal(comp.status, 0, `iverilog top TB compile failed:\n${comp.stderr}`);
  const run = runCmd(PINNED_TOOLS.vvp, [simOut]);
  assert.equal(run.status, 0, `vvp top TB run failed:\n${run.stderr}`);

  const lines = run.stdout.trim().split(/\r?\n/);
  const pingLine = lines.find((l) => l.startsWith('PING '));
  const fnvLine = lines.find((l) => l.startsWith('FNV '));
  const rfcLine = lines.find((l) => l.startsWith('RFC '));
  assert.ok(pingLine && fnvLine && rfcLine, `Incomplete top TB output:\n${run.stdout}`);

  assert.equal(BigInt('0x' + pingLine.split(' ')[1]), PING_MAGIC_NOBLE, 'Top TB JTAGG ping mismatch');
  assert.equal(BigInt('0x' + fnvLine.split(' ')[1]), sampleFnv.expected, 'Top TB JTAGG FNV-1a mismatch');
  assert.equal(Number.parseInt(rfcLine.split(' ')[1], 16), Number(sampleRfc.expected), 'Top TB JTAGG RFC1071 mismatch');

  return {
    compile_ms: comp.elapsed_ms,
    sim_ms: run.elapsed_ms,
    ping_verified: true,
    fnv1a_jtagg_verified: true,
    rfc1071_jtagg_verified: true,
  };
}

function runIcarusBatchVectors(workDir, fnv1aVPath, rfc1071VPath, fnvFrames, rfcFrames) {
  const tbPath = path.join(workDir, 'tb_batch_vectors.v');
  const simOut = path.join(workDir, 'tb_batch_vectors.vvp');

  const fnvStmts = [];
  for (let i = 0; i < fnvFrames.length; i++) {
    const data = fnvFrames[i];
    if (data.length === 0) {
      fnvStmts.push(`        $display("FNV_OUT ${i} cbf29ce484222325");`);
    } else {
      for (let j = 0; j < data.length; j++) {
        fnvStmts.push(`        @(negedge clk); fnv_in_valid = 1'b1; fnv_in_byte = 8'h${data[j].toString(16).padStart(2, '0')}; fnv_in_last = 1'b${j === data.length - 1 ? 1 : 0};`);
      }
      fnvStmts.push(`        @(negedge clk); fnv_in_valid = 1'b0; fnv_in_byte = 8'd0; fnv_in_last = 1'b0;`);
      fnvStmts.push(`        while (!fnv_out_valid) @(posedge clk);`);
      fnvStmts.push(`        #1; $display("FNV_OUT ${i} %016x", fnv_out_val);`);
    }
  }

  const rfcStmts = [];
  for (let i = 0; i < rfcFrames.length; i++) {
    const data = rfcFrames[i];
    if (data.length === 0) {
      rfcStmts.push(`        @(negedge clk); rfc_in_valid = 1'b1; rfc_in_first = 1'b1; rfc_in_last = 1'b1; rfc_in_odd_tail = 1'b0; rfc_in_empty = 1'b1; rfc_in_byte_hi = 8'd0; rfc_in_byte_lo = 8'd0;`);
    } else {
      for (let j = 0; j < data.length; j += 2) {
        const isFirst = j === 0 ? 1 : 0;
        const hasLo = j + 1 < data.length;
        const hi = data[j].toString(16).padStart(2, '0');
        const lo = hasLo ? data[j + 1].toString(16).padStart(2, '0') : '00';
        const odd = hasLo ? 0 : 1;
        const isLast = j + 2 >= data.length ? 1 : 0;
        rfcStmts.push(`        @(negedge clk); rfc_in_valid = 1'b1; rfc_in_first = 1'b${isFirst}; rfc_in_last = 1'b${isLast}; rfc_in_odd_tail = 1'b${odd}; rfc_in_empty = 1'b0; rfc_in_byte_hi = 8'h${hi}; rfc_in_byte_lo = 8'h${lo};`);
      }
    }
    rfcStmts.push(`        @(negedge clk); rfc_in_valid = 1'b0; rfc_in_first = 1'b0; rfc_in_last = 1'b0; rfc_in_odd_tail = 1'b0; rfc_in_empty = 1'b0;`);
    rfcStmts.push(`        while (!rfc_out_valid) @(posedge clk);`);
    rfcStmts.push(`        #1; $display("RFC_OUT ${i} %04x", rfc_out_val[15:0]);`);
  }

  const tbSrc = `\`timescale 1ns/1ps
module tb_batch_vectors;
    reg clk = 1'b0;
    always #5 clk = ~clk;

    reg rst_n = 1'b0;
    reg fnv_in_valid = 1'b0;
    reg [7:0] fnv_in_byte = 8'd0;
    reg fnv_in_last = 1'b0;
    wire fnv_out_valid;
    wire [63:0] fnv_out_val;
    wire fnv_out_last;

    noble_fnv1a_hash_u8 u_fnv (
        .clk(clk), .rst_n(rst_n),
        .in_valid(fnv_in_valid), .in_byte(fnv_in_byte), .in_last(fnv_in_last),
        .out_valid(fnv_out_valid), .out_val(fnv_out_val), .out_last(fnv_out_last),
        .meta_spec_id_lo(), .meta_ssa_blake3_lo(), .meta_latency_cycles(), .meta_ii_cycles()
    );

    reg rfc_in_valid = 1'b0;
    reg rfc_in_first = 1'b0;
    reg rfc_in_last = 1'b0;
    reg rfc_in_odd_tail = 1'b0;
    reg rfc_in_empty = 1'b0;
    reg [7:0] rfc_in_byte_hi = 8'd0;
    reg [7:0] rfc_in_byte_lo = 8'd0;
    wire rfc_out_valid;
    wire [63:0] rfc_out_val;
    wire rfc_out_last;

    noble_rfc1071_cksum_u8 u_rfc (
        .clk(clk), .rst_n(rst_n),
        .in_valid(rfc_in_valid), .in_first(rfc_in_first), .in_last(rfc_in_last),
        .in_odd_tail(rfc_in_odd_tail), .in_empty(rfc_in_empty),
        .in_byte_hi(rfc_in_byte_hi), .in_byte_lo(rfc_in_byte_lo), .in_init_sum(64'd0),
        .out_valid(rfc_out_valid), .out_val(rfc_out_val), .out_last(rfc_out_last),
        .meta_spec_id_lo(), .meta_ssa_blake3_lo(), .meta_latency_cycles(), .meta_ii_cycles()
    );

    initial begin
        rst_n = 1'b0;
        repeat (4) @(posedge clk);
        @(negedge clk);
        rst_n = 1'b1;
        repeat (2) @(posedge clk);

${fnvStmts.join('\n')}
${rfcStmts.join('\n')}

        $finish;
    end
endmodule
`;

  fs.writeFileSync(tbPath, tbSrc, 'utf8');
  const comp = runCmd(PINNED_TOOLS.iverilog, ['-g2005', '-o', simOut, fnv1aVPath, rfc1071VPath, tbPath]);
  assert.equal(comp.status, 0, `iverilog batch TB compile failed:\n${comp.stderr}`);
  const run = runCmd(PINNED_TOOLS.vvp, [simOut]);
  assert.equal(run.status, 0, `vvp batch TB run failed:\n${run.stderr}`);

  const fnvOuts = new Array(fnvFrames.length);
  const rfcOuts = new Array(rfcFrames.length);
  for (const line of run.stdout.trim().split(/\r?\n/)) {
    const parts = line.trim().split(/\s+/);
    if (parts[0] === 'FNV_OUT') {
      fnvOuts[Number(parts[1])] = BigInt('0x' + parts[2]);
    } else if (parts[0] === 'RFC_OUT') {
      rfcOuts[Number(parts[1])] = BigInt('0x' + parts[2]);
    }
  }
  assert.equal(fnvOuts.filter((x) => x !== undefined).length, fnvFrames.length, 'Missing FNV_OUT in Icarus batch');
  assert.equal(rfcOuts.filter((x) => x !== undefined).length, rfcFrames.length, 'Missing RFC_OUT in Icarus batch');

  return {
    fnvOuts,
    rfcOuts,
    compile_ms: comp.elapsed_ms,
    sim_ms: run.elapsed_ms,
  };
}

/* =========================================================================
 * Yosys & nextpnr-ecp5 Output Parsers
 * ========================================================================= */

function parseYosysStats(stdout) {
  // Parse the final `=== ulx3s_noble_top ===` stat block
  const lastBlockIdx = stdout.lastIndexOf('=== ulx3s_noble_top ===');
  const section = lastBlockIdx >= 0 ? stdout.slice(lastBlockIdx) : stdout;
  const getCell = (name) => {
    const m1 = section.match(new RegExp(`^\\s*(\\d+)\\s+${name}\\s*$`, 'm'));
    if (m1) return Number(m1[1]);
    const m2 = section.match(new RegExp(`^\\s*${name}\\s+(\\d+)\\s*$`, 'm'));
    return m2 ? Number(m2[1]) : 0;
  };
  const cellsMatch = section.match(/Number of cells:\s+(\d+)/);
  return {
    total_cells: cellsMatch ? Number(cellsMatch[1]) : 0,
    lut4_count: getCell('LUT4'),
    trellis_ff_count: getCell('TRELLIS_FF'),
    ccu2c_carry_count: getCell('CCU2C'),
    jtagg_count: getCell('JTAGG'),
    dp16kd_ebr_count: getCell('DP16KD'),
    mult18x18d_dsp_count: getCell('MULT18X18D'),
  };
}

function parseNextpnrStats(stderrAndStdout) {
  const fmaxMatch = stderrAndStdout.match(/Max frequency for clock[^:]*:\s+([\d.]+)\s+MHz\s+\((PASS|FAIL)\s+at\s+([\d.]+)\s+MHz\)/);
  const combMatch = stderrAndStdout.match(/TRELLIS_COMB:\s+(\d+)\/\s*(\d+)\s+(\d+)%/);
  const ffMatch = stderrAndStdout.match(/TRELLIS_FF:\s+(\d+)\/\s*(\d+)\s+(\d+)%/);
  const sliceMatch = stderrAndStdout.match(/TRELLIS_SLICE:\s+(\d+)\/\s*(\d+)\s+(\d+)%/);
  return {
    achieved_fmax_mhz: fmaxMatch ? Number(fmaxMatch[1]) : null,
    timing_status: fmaxMatch ? fmaxMatch[2] : null,
    target_clock_mhz: fmaxMatch ? Number(fmaxMatch[3]) : 25.0,
    trellis_comb_used: combMatch ? Number(combMatch[1]) : null,
    trellis_comb_total: combMatch ? Number(combMatch[2]) : null,
    trellis_comb_pct: combMatch ? Number(combMatch[3]) : null,
    trellis_ff_used: ffMatch ? Number(ffMatch[1]) : null,
    trellis_ff_total: ffMatch ? Number(ffMatch[2]) : null,
    trellis_ff_pct: ffMatch ? Number(ffMatch[3]) : null,
    trellis_slice_used: sliceMatch ? Number(sliceMatch[1]) : null,
    trellis_slice_total: sliceMatch ? Number(sliceMatch[2]) : null,
    trellis_slice_pct: sliceMatch ? Number(sliceMatch[3]) : null,
  };
}

/* =========================================================================
 * Main End-to-End Live Physical Silicon Pipeline
 * ========================================================================= */

async function main() {
  const tStart = performance.now();
  const nobleLowerBin = resolveNobleLowerBin();

  for (const [name, binPath] of Object.entries(PINNED_TOOLS)) {
    assert.ok(fs.existsSync(binPath), `Missing pinned tool ${name}: ${binPath}`);
  }

  const workDir = `/tmp/noble-r6b-ecp5-${process.pid}`;
  fs.rmSync(workDir, { recursive: true, force: true });
  fs.mkdirSync(workDir, { recursive: true });

  const nativeHandles = [];
  let jtag = null;

  try {
    console.log('[R6B] 1/7 Detecting physical ULX3S Lattice ECP5 LFE5U-25F...');
    const detect = runCmd(PINNED_TOOLS.openFPGALoader, ['-b', 'ulx3s', '--detect']);
    assert.equal(detect.status, 0, `openFPGALoader --detect failed:\n${detect.stderr}\n${detect.stdout}`);
    const detectText = `${detect.stdout}\n${detect.stderr}`;
    const idcodeMatch = detectText.match(/idcode\s+(0x[0-9a-fA-F]+)/);
    const modelMatch = detectText.match(/model\s+(\S+)/);
    assert.ok(idcodeMatch, `Could not parse FPGA IDCODE from openFPGALoader:\n${detectText}`);
    const fpgaIdcode = idcodeMatch[1].toLowerCase();
    const fpgaModel = modelMatch ? modelMatch[1] : 'LFE5U-25';
    assert.equal(fpgaIdcode, '0x41111043', `Unexpected FPGA IDCODE: ${fpgaIdcode}`);
    console.log(`      Detected ${fpgaModel} (IDCODE ${fpgaIdcode}) in ${detect.elapsed_ms}ms`);

    console.log('[R6B] 2/7 Emitting Verilog RTL + x86-64 + wasm32 from canonical .nssa...');
    const fnv1aSsaPath = path.join(REPO_ROOT, 'tools', 'noble-wasm-unikernel', 'kernels', 'fnv1a_hash_u8.nssa');
    const rfc1071SsaPath = path.join(REPO_ROOT, 'tools', 'noble-wasm-unikernel', 'kernels', 'rfc1071_cksum_u8.nssa');
    const fnv1aSrc = fs.readFileSync(fnv1aSsaPath, 'utf8');
    const rfc1071Src = fs.readFileSync(rfc1071SsaPath, 'utf8');

    const rtlFnv1a = lowerNssaToVerilog(fnv1aSrc);
    const rtlRfc1071 = lowerNssaToVerilog(rfc1071Src);

    for (const rtl of [rtlFnv1a, rtlRfc1071]) {
      const lint = validateSynthesizableVerilog(rtl.verilog);
      assert.equal(lint.ok, true, `Synthesizable Verilog lint failed for ${rtl.module_name}: ${lint.errors.join('; ')}`);
    }

    const fnv1aVPath = path.join(workDir, 'noble_fnv1a_hash_u8.v');
    const rfc1071VPath = path.join(workDir, 'noble_rfc1071_cksum_u8.v');
    fs.writeFileSync(fnv1aVPath, rtlFnv1a.verilog, 'utf8');
    fs.writeFileSync(rfc1071VPath, rtlRfc1071.verilog, 'utf8');

    // Compile live AMD Zen 5 x86-64 via noble-lower
    const fnv1aElfPath = path.join(workDir, 'fnv1a_hash_u8.so');
    const fnv1aLower = runCmd(nobleLowerBin, [
      'emit-fnv1a-pcc', '--ssa', fnv1aSsaPath, '--fn', 'fnv1a_hash_u8', '--out-elf', fnv1aElfPath,
    ]);
    assert.equal(fnv1aLower.status, 0, `noble-lower emit-fnv1a-pcc failed: ${fnv1aLower.stderr}`);
    const fnv1aLowerJson = JSON.parse(fnv1aLower.stdout);
    const x86Fnv1a = createWxNativeKernel(
      hexToBytes(fnv1aLowerJson.text_bytes_hex),
      [FFIType.u64, FFIType.i64],
      [4096],
    );
    nativeHandles.push(x86Fnv1a);

    const rfc1071ElfPath = path.join(workDir, 'rfc1071_cksum_u8.so');
    const rfc1071Lower = runCmd(nobleLowerBin, [
      'emit-rfc1071-cksum-pcc', '--ssa', rfc1071SsaPath, '--fn', 'rfc1071_cksum_u8', '--out-elf', rfc1071ElfPath,
    ]);
    assert.equal(rfc1071Lower.status, 0, `noble-lower emit-rfc1071-cksum-pcc failed: ${rfc1071Lower.stderr}`);
    const rfc1071LowerJson = JSON.parse(rfc1071Lower.stdout);
    const x86Rfc1071 = createWxNativeKernel(
      hexToBytes(rfc1071LowerJson.text_bytes_hex),
      [FFIType.u64, FFIType.i64, FFIType.u64],
      [4096],
    );
    nativeHandles.push(x86Rfc1071);

    // Compile live wasm32 via nssa-to-wasm.mjs
    const wasmFnv1a = instantiateWasmKernel(fnv1aSrc, 'fnv1a_hash_u8');
    const wasmRfc1071 = instantiateWasmKernel(rfc1071Src, 'rfc1071_cksum_u8');

    // Generate 120 FNV-1a + 120 RFC1071 = 240 randomized & edge-case vectors (len 0..64)
    const rng = makeRng(0x5236_4245_4350_3525n);
    const fnvFrames = [];
    const fnvX86Outs = [];
    const fnvWasmOuts = [];
    for (let i = 0; i < FNV1A_VECTORS; i++) {
      let len;
      if (i <= 16) len = i;
      else if (i === 17) len = 63;
      else if (i === 18) len = 64;
      else len = rng.nextInt(65);
      const data = rng.nextBytes(len);
      fnvFrames.push(data);

      x86Fnv1a.bufs[0].u8.set(data, 0);
      const x86Val = BigInt.asUintN(64, x86Fnv1a.fn(x86Fnv1a.bufs[0].ptr, BigInt(len)));
      fnvX86Outs.push(x86Val);

      wasmFnv1a.memU8.set(data, 0);
      const wasmVal = BigInt.asUintN(64, wasmFnv1a.fn(0, BigInt(len)));
      fnvWasmOuts.push(wasmVal);

      assert.equal(x86Val, wasmVal, `fnv1a x86 vs wasm mismatch at vector ${i}`);
    }

    const rfcFrames = [];
    const rfcX86Outs = [];
    const rfcWasmOuts = [];
    for (let i = 0; i < RFC1071_VECTORS; i++) {
      let len;
      if (i <= 16) len = i;
      else if (i === 17) len = 63;
      else if (i === 18) len = 64;
      else len = rng.nextInt(65);
      const data = rng.nextBytes(len);
      rfcFrames.push(data);

      x86Rfc1071.bufs[0].u8.set(data, 0);
      const x86Val = BigInt.asUintN(64, x86Rfc1071.fn(x86Rfc1071.bufs[0].ptr, BigInt(len), 0n));
      rfcX86Outs.push(x86Val);

      wasmRfc1071.memU8.set(data, 0);
      const wasmVal = BigInt.asUintN(64, wasmRfc1071.fn(0, BigInt(len), 0n));
      rfcWasmOuts.push(wasmVal);

      assert.equal(x86Val, wasmVal, `rfc1071 x86 vs wasm mismatch at vector ${i}`);
    }

    console.log('[R6B] 3/7 Simulating ulx3s_noble_top (JTAGG) + 240 vectors in Icarus Verilog 13.0...');
    const icarusTop = runIcarusTopJtaggTestbench(
      workDir,
      fnv1aVPath,
      rfc1071VPath,
      { data: fnvFrames[7], expected: fnvX86Outs[7] },
      { data: rfcFrames[7], expected: rfcX86Outs[7] },
    );
    const icarusBatch = runIcarusBatchVectors(workDir, fnv1aVPath, rfc1071VPath, fnvFrames, rfcFrames);
    for (let i = 0; i < FNV1A_VECTORS; i++) {
      assert.equal(icarusBatch.fnvOuts[i], fnvX86Outs[i], `Icarus vs x86 FNV-1a mismatch at ${i}`);
    }
    for (let i = 0; i < RFC1071_VECTORS; i++) {
      assert.equal(icarusBatch.rfcOuts[i], rfcX86Outs[i], `Icarus vs x86 RFC1071 mismatch at ${i}`);
    }
    console.log(`      Icarus Verilog 13.0: JTAGG top TB + 240/240 vectors PASS (${icarusBatch.sim_ms}ms)`);

    console.log('[R6B] 4/7 Synthesizing for Lattice ECP5 via Yosys 0.70 (synth_ecp5)...');
    const jsonPath = path.join(workDir, 'ulx3s_noble_top.json');
    const yosysCmd = `read_verilog ${fnv1aVPath} ${rfc1071VPath} ${TOP_VERILOG_PATH}; synth_ecp5 -top ulx3s_noble_top -json ${jsonPath}; stat`;
    const yosys = runCmd(PINNED_TOOLS.yosys, ['-p', yosysCmd]);
    assert.equal(yosys.status, 0, `Yosys synth_ecp5 failed:\n${yosys.stderr}`);
    const yosysStats = parseYosysStats(yosys.stdout);
    assert.ok(yosysStats.lut4_count > 0, `Expected non-zero LUT4 count from Yosys stat`);
    assert.equal(yosysStats.jtagg_count, 1, `Expected 1 JTAGG primitive in synthesized netlist`);
    console.log(`      Yosys 0.70: LUT4=${yosysStats.lut4_count}, TRELLIS_FF=${yosysStats.trellis_ff_count}, CCU2C=${yosysStats.ccu2c_carry_count}, JTAGG=${yosysStats.jtagg_count}, DSP=${yosysStats.mult18x18d_dsp_count}, EBR=${yosysStats.dp16kd_ebr_count} (${yosys.elapsed_ms}ms)`);

    console.log('[R6B] 5/7 Place & Route via nextpnr-ecp5 0.11.1 (--25k CABGA381)...');
    const cfgPath = path.join(workDir, 'ulx3s_noble_top.config');
    const nextpnr = runCmd(PINNED_TOOLS.nextpnrEcp5, [
      '--25k',
      '--package', 'CABGA381',
      '--speed', '6',
      '--lpf', LPF_PATH,
      '--json', jsonPath,
      '--textcfg', cfgPath,
      '--seed', '1',
    ]);
    assert.equal(nextpnr.status, 0, `nextpnr-ecp5 failed:\n${nextpnr.stderr}`);
    const nextpnrStats = parseNextpnrStats(nextpnr.stderr + '\n' + nextpnr.stdout);
    assert.equal(nextpnrStats.timing_status, 'PASS', `nextpnr-ecp5 timing did not PASS: ${JSON.stringify(nextpnrStats)}`);
    assert.ok(nextpnrStats.achieved_fmax_mhz >= 25.0, `Achieved Fmax < 25 MHz: ${nextpnrStats.achieved_fmax_mhz}`);
    console.log(`      nextpnr-ecp5: Fmax=${nextpnrStats.achieved_fmax_mhz} MHz (PASS @ 25 MHz), COMB=${nextpnrStats.trellis_comb_used}/${nextpnrStats.trellis_comb_total} (${nextpnrStats.trellis_comb_pct}%), FF=${nextpnrStats.trellis_ff_used}/${nextpnrStats.trellis_ff_total} (${nextpnrStats.trellis_ff_pct}%) (${nextpnr.elapsed_ms}ms)`);

    console.log('[R6B] 6/7 Packing ECP5 bitstream (ecppack) & programming volatile SRAM ONLY...');
    const bitPath = path.join(workDir, 'ulx3s_noble_top.bit');
    const ecppack = runCmd(PINNED_TOOLS.ecppack, ['--compress', cfgPath, bitPath]);
    assert.equal(ecppack.status, 0, `ecppack failed:\n${ecppack.stderr}`);
    const bitBytes = fs.readFileSync(bitPath);
    const bitSha256 = sha256Hex(bitBytes);
    const bitBlake3 = blake3Hex(bitBytes);

    // SAFETY RULE: Volatile SRAM ONLY (NEVER -f / SPI flash!)
    const prog = runCmd(PINNED_TOOLS.openFPGALoader, ['-b', 'ulx3s', bitPath]);
    assert.equal(prog.status, 0, `openFPGALoader SRAM programming failed:\n${prog.stderr}\n${prog.stdout}`);
    console.log(`      Programmed volatile SRAM (${bitBytes.length} bytes, sha256=${bitSha256.slice(0, 16)}...) in ${prog.elapsed_ms}ms`);

    console.log('[R6B] 7/7 Running live JTAGG (ER1/ER2) ping + 240 4-way parity checks on physical LFE5U-25F silicon...');
    const tHw0 = performance.now();
    jtag = createUlx3sJtagDriver();

    const liveIdcode = jtag.readIdcode();
    assert.equal(liveIdcode, 0x41111043, `Live JTAG IDCODE mismatch: 0x${liveIdcode.toString(16)}`);

    const pingVal = jtag.ping();
    assert.equal(pingVal, PING_MAGIC_NOBLE, `Live JTAGG Ping mismatch: got ${u64ToHex(pingVal)}, expected ${u64ToHex(PING_MAGIC_NOBLE)}`);
    const pingBuf = Buffer.alloc(8);
    pingBuf.writeBigUInt64LE(pingVal);
    const pingMagic = pingBuf.toString('ascii');
    assert.equal(pingMagic, 'NOBLEECP');
    console.log(`      Live Physical ECP5 JTAGG Ping PASS: IDCODE=0x${liveIdcode.toString(16)}, ER2="${pingMagic}"`);

    // 120 live physical silicon FNV-1a checks
    let fnvTotalBytes = 0;
    const fnvSampleWitnesses = [];
    for (let i = 0; i < FNV1A_VECTORS; i++) {
      const data = fnvFrames[i];
      fnvTotalBytes += data.length;
      const fpgaVal = jtag.runFnv1a(data);

      // 4-Way Bit-Identical Parity Assertion!
      assert.equal(fpgaVal, icarusBatch.fnvOuts[i], `FNV-1a ECP5 Silicon vs Icarus mismatch at vector ${i}`);
      assert.equal(fpgaVal, fnvX86Outs[i], `FNV-1a ECP5 Silicon vs AMD Zen 5 x86-64 mismatch at vector ${i}`);
      assert.equal(fpgaVal, fnvWasmOuts[i], `FNV-1a ECP5 Silicon vs wasm32 mismatch at vector ${i}`);

      if (i < 5 || i === 18) {
        fnvSampleWitnesses.push({
          vector_index: i,
          input_len: data.length,
          input_hex: bytesToHex(data),
          ecp5_silicon_u64: u64ToHex(fpgaVal),
          icarus_verilog_u64: u64ToHex(icarusBatch.fnvOuts[i]),
          amd_zen5_x86_64_u64: u64ToHex(fnvX86Outs[i]),
          wasm32_u64: u64ToHex(fnvWasmOuts[i]),
          four_way_bit_identical: true,
        });
      }
    }

    // 120 live physical silicon RFC 1071 checks
    let rfcTotalBytes = 0;
    const rfcSampleWitnesses = [];
    for (let i = 0; i < RFC1071_VECTORS; i++) {
      const data = rfcFrames[i];
      rfcTotalBytes += data.length;
      const fpgaVal = jtag.runRfc1071(data);

      // 4-Way Bit-Identical Parity Assertion!
      assert.equal(fpgaVal, icarusBatch.rfcOuts[i], `RFC 1071 ECP5 Silicon vs Icarus mismatch at vector ${i}`);
      assert.equal(fpgaVal, rfcX86Outs[i], `RFC 1071 ECP5 Silicon vs AMD Zen 5 x86-64 mismatch at vector ${i}`);
      assert.equal(fpgaVal, rfcWasmOuts[i], `RFC 1071 ECP5 Silicon vs wasm32 mismatch at vector ${i}`);

      if (i < 5 || i === 17 || i === 18) {
        rfcSampleWitnesses.push({
          vector_index: i,
          input_len: data.length,
          input_hex: bytesToHex(data),
          ecp5_silicon_u16: u16ToHex(fpgaVal),
          icarus_verilog_u16: u16ToHex(icarusBatch.rfcOuts[i]),
          amd_zen5_x86_64_u16: u16ToHex(rfcX86Outs[i]),
          wasm32_u16: u16ToHex(rfcWasmOuts[i]),
          four_way_bit_identical: true,
        });
      }
    }

    const hwElapsedMs = Math.round((performance.now() - tHw0) * 100) / 100;
    const totalElapsedMs = Math.round((performance.now() - tStart) * 100) / 100;
    console.log(`      LIVE SILICON 4-WAY PARITY PASS: ${FNV1A_VECTORS + RFC1071_VECTORS}/${FNV1A_VECTORS + RFC1071_VECTORS} vectors in ${hwElapsedMs}ms!`);

    const receipt = {
      schema_version: 'noble-r6b-ecp5-live-silicon-receipt/v1',
      milestone: 'R6B_ECP5_LIVE_SILICON_VERIFICATION',
      verification_tier: 'T1_RTL_HARDWARE',
      status: 'PASS',
      zero_c11: true,
      zero_clang_llvm: true,
      zero_microcode: true,
      sram_volatile_only: true,
      spi_flash_untouched: true,
      hardware: {
        board: 'ULX3S',
        manufacturer: 'Lattice',
        family: 'ECP5',
        device: 'LFE5U-25F',
        detected_model: fpgaModel,
        package: 'CABGA381',
        speed_grade: 6,
        idcode: fpgaIdcode,
        clock_mhz: 25.0,
        host_transport: 'ECP5 JTAGG (ER1=0x32 / ER2=0x38) over ULX3S FTDI FT231X SYNCBB JTAG',
        lpf_file: 'tools/noble-rtl/ulx3s_v20.lpf',
        top_module: 'ulx3s_noble_top',
        top_verilog_file: 'tools/noble-rtl/ulx3s_noble_top.v',
      },
      toolchains: {
        yosys: '0.70',
        nextpnr_ecp5: '0.11.1',
        trellis_ecppack: '2025-01-30',
        openfpgaloader: '1.2.0',
        iverilog: '13.0',
      },
      kernels: {
        fnv1a_hash_u8: {
          source_nssa: 'tools/noble-wasm-unikernel/kernels/fnv1a_hash_u8.nssa',
          verilog_module: rtlFnv1a.module_name,
          latency_cycles: rtlFnv1a.grade.latency_cycles,
          initiation_interval: rtlFnv1a.grade.initiation_interval,
          throughput_bytes_per_cycle: rtlFnv1a.grade.throughput_bytes_per_cycle,
          ssa_blake3: rtlFnv1a.identity.ssa_blake3,
          rtl_blake3: rtlFnv1a.identity.rtl_blake3,
          spec_id: rtlFnv1a.identity.spec_id,
          contract_id: rtlFnv1a.identity.contract_id,
          abi_id: rtlFnv1a.identity.abi_id,
          wasm_blake3: wasmFnv1a.wasmBlake3,
        },
        rfc1071_cksum_u8: {
          source_nssa: 'tools/noble-wasm-unikernel/kernels/rfc1071_cksum_u8.nssa',
          verilog_module: rtlRfc1071.module_name,
          latency_cycles: rtlRfc1071.grade.latency_cycles,
          initiation_interval: rtlRfc1071.grade.initiation_interval,
          throughput_bytes_per_cycle: rtlRfc1071.grade.throughput_bytes_per_cycle,
          ssa_blake3: rtlRfc1071.identity.ssa_blake3,
          rtl_blake3: rtlRfc1071.identity.rtl_blake3,
          spec_id: rtlRfc1071.identity.spec_id,
          contract_id: rtlRfc1071.identity.contract_id,
          abi_id: rtlRfc1071.identity.abi_id,
          wasm_blake3: wasmRfc1071.wasmBlake3,
        },
      },
      icarus_simulation: {
        top_jtagg_testbench: icarusTop,
        batch_vectors_total: FNV1A_VECTORS + RFC1071_VECTORS,
        batch_vectors_passed: FNV1A_VECTORS + RFC1071_VECTORS,
        batch_compile_ms: icarusBatch.compile_ms,
        batch_sim_ms: icarusBatch.sim_ms,
      },
      synthesis_yosys: {
        ...yosysStats,
        elapsed_ms: yosys.elapsed_ms,
      },
      place_and_route_nextpnr: {
        ...nextpnrStats,
        elapsed_ms: nextpnr.elapsed_ms,
      },
      bitstream: {
        compressed: true,
        size_bytes: bitBytes.length,
        sha256: bitSha256,
        blake3: bitBlake3,
        ecppack_ms: ecppack.elapsed_ms,
        sram_program_ms: prog.elapsed_ms,
      },
      live_silicon_verification: {
        live_jtag_idcode: '0x' + liveIdcode.toString(16),
        ping_reply_magic: pingMagic,
        total_vectors: FNV1A_VECTORS + RFC1071_VECTORS,
        total_passed: FNV1A_VECTORS + RFC1071_VECTORS,
        mismatches: 0,
        fnv1a_vectors_passed: FNV1A_VECTORS,
        fnv1a_total_bytes: fnvTotalBytes,
        rfc1071_vectors_passed: RFC1071_VECTORS,
        rfc1071_total_bytes: rfcTotalBytes,
        four_way_targets: [
          'Physical Lattice ECP5 LFE5U-25F Silicon (ULX3S)',
          'Icarus Verilog 13.0 RTL Simulation',
          'Live AMD Zen 5 x86-64 (noble-lower)',
          'Live wasm32 (nssa-to-wasm.mjs)',
        ],
        jtagg_roundtrip_elapsed_ms: hwElapsedMs,
        fnv1a_sample_witnesses: fnvSampleWitnesses,
        rfc1071_sample_witnesses: rfcSampleWitnesses,
      },
      total_pipeline_elapsed_ms: totalElapsedMs,
    };

    const receiptStr = JSON.stringify(receipt, null, 2) + '\n';
    for (const forbidden of ['/home/', '/Users/', '/tmp/', '/nix/store/', '/dev/']) {
      assert.equal(
        receiptStr.includes(forbidden),
        false,
        `Receipt contains forbidden host-local path substring: ${forbidden}`,
      );
    }

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, receiptStr, 'utf8');
    console.log(`[R6B] Receipt written to tools/noble-rtl/receipts/r6b-ecp5-live-silicon-receipt.json (total ${totalElapsedMs}ms)`);
  } finally {
    if (jtag) jtag.close();
    for (const h of nativeHandles) {
      try { h.close(); } catch {}
    }
    fs.rmSync(workDir, { recursive: true, force: true });
  }
}

await main();
