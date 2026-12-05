#!/usr/bin/env bun
/**
 * Round 3 Track 5 Verification & Benchmark Harness:
 *   Stage 1: Formal Verification of `verification/gpu-lower/proofs/Aarch64PureSem.lean`
 *            via pinned Lean 4.35.0 (`0 sorryAx`, `0` native axioms, `0` warnings) +
 *            `leanexport` + strict `ulimit -s 8192 && nanoda_bin` (8 MiB stack) +
 *            `leanchecker-paranoid --fresh Aarch64PureSem`.
 *   Stage 2: Register-Allocating `StoreWorld` x86-64 Codegen Optimizer (`store_world_regalloc.rs`)
 *            vs Baseline Stack-Slot `StoreWorld` (`store_world_emit.rs`) across all 8 Pure Noble OS
 *            `.nssa` kernels:
 *            - Runs Rust `noble-lower` unit tests & exports baseline + regalloc PIC ELF64 `.so`s
 *            - Live AMD Zen 5 `bun:ffi` bit-identical execution parity (stateful + fuzz checks
 *              across return value, state buffer, and IO buffer for all 8 kernels)
 *            - Live AMD Zen 5 latency benchmark reporting code-size reduction `%`, compression
 *              ratio, stack-frame reduction, and hardware speedup ratio across all 8 kernels.
 *   Writes `verification/gpu-lower/receipts/r3-aarch64-tcb-receipt.json` (zero host-local paths).
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { dlopen, FFIType, ptr } from 'bun:ffi';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const LEAN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const RUST_BIN_DIR =
  process.env.NOBLE_RUST_BIN_DIR ||
  '/nix/store/zs89x63sd9q0rvrlb9f4bwg4v0ka7jfw-rust-default-1.96.0-nightly-2026-03-21/bin';
const CLANG_WRAPPER_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';

const LEAN_BIN = path.join(LEAN_DIR, 'lean');
const LEANEXPORT_BIN = path.join(LEAN_DIR, 'leanexport');
const NANODA_BIN = path.join(LEAN_DIR, 'nanoda_bin');
const LEANCHECKER_BIN = path.join(LEAN_DIR, 'leanchecker-paranoid');
const CARGO_BIN = path.join(RUST_BIN_DIR, 'cargo');

const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const PROOF_PATH = path.join(PROOFS_DIR, 'Aarch64PureSem.lean');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'r3-aarch64-tcb-receipt.json'
);

const OLEAN_DIR = '/tmp/noble-r3-arch-oleans';
const EXPORT_DIR = '/tmp/noble-r3-arch-export';
const BENCH_DIR = '/tmp/noble-r3-arch-bench';
const CARGO_TARGET_DIR = process.env.CARGO_TARGET_DIR || '/tmp/noble-target-r3-arch';

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

const A64_THEOREMS = [
  'Aarch64PureSem.readMem64Le_writeMem64Le_eq',
  'Aarch64PureSem.writeMem64Le_outside',
  'Aarch64PureSem.a64_cap_attenuate_sound',
  'Aarch64PureSem.a64_mesh_delegate_sound',
  'Aarch64PureSem.a64_sip_subsumption_sound',
  'Aarch64PureSem.a64_slot_update_select_sound',
  'Aarch64PureSem.a64_all_kernels_validate',
  'Aarch64PureSem.a64_decoder_coverage_ok',
  'Aarch64PureSem.a64_tampered_cap_opcode_rejected',
  'Aarch64PureSem.a64_tampered_mesh_opcode_rejected',
  'Aarch64PureSem.a64_tampered_sip_opcode_rejected',
  'Aarch64PureSem.a64_callee_saved_clobber_rejected',
  'Aarch64PureSem.a64_ooo_exact_wcet_rejected',
];

const A64_NEGATIVE_CONTROLS = [
  'Aarch64PureSem.a64_tampered_cap_opcode_rejected',
  'Aarch64PureSem.a64_tampered_mesh_opcode_rejected',
  'Aarch64PureSem.a64_tampered_sip_opcode_rejected',
  'Aarch64PureSem.a64_callee_saved_clobber_rejected',
  'Aarch64PureSem.a64_ooo_exact_wcet_rejected',
];

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 512 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 600000,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    signal: res.signal || null,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    elapsedMs: performance.now() - t0,
  };
}

function sha256File(filePath) {
  return crypto.createHash('sha256').update(fs.readFileSync(filePath)).digest('hex');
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

function parseAxioms(stdout) {
  const results = {};
  const depRe = /'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/gs;
  let m;
  while ((m = depRe.exec(stdout)) !== null) {
    const name = m[1];
    const axs = m[2]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
    for (const ax of axs) {
      assert.ok(
        PERMITTED_AXIOMS.has(ax),
        `UNAUTHORIZED AXIOM '${ax}' in theorem '${name}'!`
      );
    }
    results[name] = axs;
  }
  const noneRe = /'([^']+)'\s+does not depend on any axioms/g;
  while ((m = noneRe.exec(stdout)) !== null) {
    results[m[1]] = [];
  }
  return results;
}

function parseNanodaDecls(stdout, stderr) {
  const combined = `${stdout}\n${stderr}`;
  const m =
    combined.match(/checked\s+(\d+)\s+declarations/i) ||
    combined.match(/(\d+)\s+declarations/i);
  return m ? Number(m[1]) : null;
}

function makeRng(seed) {
  let x = BigInt(seed) & 0xffffffffffffffffn;
  return () => {
    x ^= (x << 13n) & 0xffffffffffffffffn;
    x ^= x >> 7n;
    x ^= (x << 17n) & 0xffffffffffffffffn;
    return x;
  };
}

function writeU64(buf, byteOff, val) {
  buf.writeBigUInt64LE(BigInt.asUintN(64, BigInt(val)), byteOff);
}

function loadSwKernel(soPath, fnName) {
  const lib = dlopen(soPath, {
    [fnName]: {
      args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    },
  });
  return {
    lib,
    fn: lib.symbols[fnName],
  };
}

/**
 * Build realistic stateful + randomized adversarial test vectors and a hot benchmark
 * workload for each of the 8 Pure Noble OS `.nssa` kernels.
 */
function buildKernelHarness(kernel) {
  const rng = makeRng(0x9e3779b97f4a7c15n ^ BigInt(kernel.length * 1009));

  if (kernel === 'os_cap_arena') {
    const bufSize = 2048;
    const initState = (buf) => {
      buf.fill(0);
      writeU64(buf, 0, 1n); // next_epoch = 1
    };
    const steps = [];
    // Stateful MINT -> CHECK -> ATTENUATE -> CHECK -> REVOKE -> stale CHECK
    for (let i = 0; i < 40; i++) {
      const scheme = BigInt(i % 9);
      const rights = BigInt((i * 7 + 3) & 0x1f);
      steps.push({ op: 1n, arg: 0n, io: [scheme, rights, 0n, 0n] });
      const slot = BigInt(i % 32);
      const epoch = BigInt(i + 2);
      steps.push({ op: 2n, arg: 0n, io: [slot, epoch, scheme, rights] });
      steps.push({ op: 3n, arg: 0n, io: [slot, epoch, rights & 0x0fn, 0n] });
      steps.push({ op: 4n, arg: 0n, io: [slot, epoch, 0n, 0n] });
      steps.push({ op: 2n, arg: 0n, io: [slot, epoch, scheme, 1n] });
    }
    // Adversarial edge cases
    for (let i = 0; i < 40; i++) {
      const op = BigInt(Number(rng() % 7n));
      steps.push({
        op,
        arg: rng() & 0xffn,
        io: [rng() % 40n, rng() % 64n, rng() % 64n, rng() % 64n],
      });
    }
    const benchSetup = (buf, io) => {
      initState(buf);
      io.fill(0);
      writeU64(io, 0, 3n);
      writeU64(io, 8, 0x1fn);
      return { op: 1n, arg: 0n, resetEach: false, isCheckHot: true };
    };
    // Hot benchmark: MINT slot 0 once, then run CHECK/ATTENUATE/MINT-scan loop!
    return {
      bufSize,
      initState,
      steps,
      benchInit: (fn, buf, io) => {
        initState(buf);
        // Fill all 32 slots so MINT scans the full 32-slot loop (hot ForLoop path!)
        for (let i = 0; i < 32; i++) {
          io.fill(0);
          writeU64(io, 0, BigInt(i % 9));
          writeU64(io, 8, 0x1fn);
          fn(ptr(buf), ptr(io), 1n, 0n);
        }
        io.fill(0);
        writeU64(io, 0, 3n);
        writeU64(io, 8, 0x1fn);
      },
      nativeOp: 1n,
      nativeArg: 0n,
      nativeIters: 500000,
    };
  }

  if (kernel === 'os_linear_ring') {
    const bufSize = 2048;
    const initState = (buf) => buf.fill(0);
    const steps = [];
    for (let i = 0; i < 40; i++) {
      const sip = BigInt((i % 4) + 1);
      const slot = BigInt(i % 16);
      steps.push({ op: 1n, arg: 0n, io: [sip, 0n, 0n, 0n, 0n] });
      steps.push({ op: 2n, arg: 0n, io: [slot, sip, 3n, 64n, BigInt(0x1000 + i)] });
      steps.push({ op: 3n, arg: 0n, io: [sip + 10n, 0n, 0n, 0n, 0n] });
      steps.push({ op: 4n, arg: 0n, io: [slot, sip + 10n, 0n, 0n, 0n] });
    }
    for (let i = 0; i < 40; i++) {
      steps.push({
        op: BigInt(Number(rng() % 6n)),
        arg: 0n,
        io: [rng() % 20n, rng() % 10n, rng() % 9n, rng() % 512n, rng() & 0xffffn],
      });
    }
    return {
      bufSize,
      initState,
      steps,
      benchInit: (fn, buf, io) => {
        initState(buf);
        // Acquire + publish 1 slot then measure steady-state PUBLISH ownership check (op=2)
        io.fill(0);
        writeU64(io, 0, 1n);
        fn(ptr(buf), ptr(io), 1n, 0n);
        writeU64(io, 0, 0n);
        writeU64(io, 8, 2n); // wrong owner -> full validation path without mutating ring
        writeU64(io, 16, 3n);
        writeU64(io, 24, 64n);
        writeU64(io, 32, 0xabcdn);
      },
      nativeOp: 2n,
      nativeArg: 0n,
      nativeIters: 2000000,
    };
  }

  if (kernel === 'os_cafs_engine') {
    const bufSize = 4096;
    const initState = (buf) => {
      buf.fill(0);
      const w0 = 0x534641434c424f4en;
      const w1 = 1n;
      const w2 = 1024n;
      const w3 = 16n;
      const w4 = 16n;
      const w5 = 0n;
      const w6 = 0n;
      const cksum = w0 ^ w1 ^ w2 ^ w3 ^ w4 ^ w5 ^ w6 ^ 0x9e3779b97f4a7c15n;
      writeU64(buf, 0, w0);
      writeU64(buf, 8, w1);
      writeU64(buf, 16, w2);
      writeU64(buf, 24, w3);
      writeU64(buf, 32, w4);
      writeU64(buf, 40, w5);
      writeU64(buf, 48, w6);
      writeU64(buf, 56, cksum);
    };
    const steps = [];
    for (let i = 0; i < 40; i++) {
      const nameHash = 0x1000n + BigInt(i % 20);
      steps.push({ op: 2n, arg: 0n, io: [nameHash, 512n, 0xaaaa0000n + BigInt(i), 0xbbbb0000n + BigInt(i)] });
      steps.push({ op: 1n, arg: 0n, io: [nameHash, 0n, 0n, 0n] });
      steps.push({ op: 3n, arg: 0n, io: [nameHash, 0xaaaa0000n + BigInt(i), 0xbbbb0000n + BigInt(i), 0n] });
      steps.push({ op: 3n, arg: 0n, io: [nameHash, 0xdeadbeefn, 0xbbbb0000n + BigInt(i), 0n] });
    }
    for (let i = 0; i < 40; i++) {
      steps.push({
        op: BigInt(Number(rng() % 6n)),
        arg: 0n,
        io: [0x1000n + (rng() % 25n), rng() % 4096n, rng(), rng()],
      });
    }
    return {
      bufSize,
      initState,
      steps,
      benchInit: (fn, buf, io) => {
        initState(buf);
        for (let i = 0; i < 24; i++) {
          io.fill(0);
          writeU64(io, 0, 0x2000n + BigInt(i));
          writeU64(io, 8, 512n);
          writeU64(io, 16, 0x1111n + BigInt(i));
          writeU64(io, 24, 0x2222n + BigInt(i));
          fn(ptr(buf), ptr(io), 2n, 0n);
        }
        io.fill(0);
        writeU64(io, 0, 0x2000n + 23n);
      },
      nativeOp: 1n,
      nativeArg: 0n,
      nativeIters: 500000,
    };
  }

  if (kernel === 'os_sip_exec') {
    const bufSize = 2048;
    const initState = (buf) => {
      buf.fill(0);
      writeU64(buf, 0, 8n); // verified_slot_count = 8
    };
    const steps = [];
    // ADMIT slot 0, STEP, HOTSWAP (valid & escalation), MIGRATE (valid & split-brain)
    steps.push({ op: 1n, arg: 0n, io: [0n, 1n, 0x1234n, 0x5678n, 0x1fn, 4096n, 1000n, 42n] });
    steps.push({ op: 2n, arg: 0n, io: [0n, 43n, 0n, 0n, 0n, 0n, 0n, 0n] });
    steps.push({ op: 3n, arg: 0n, io: [0n, 2n, 0x2222n, 0x3333n, 0x0fn, 2048n, 500n, 0n] });
    steps.push({ op: 3n, arg: 0n, io: [0n, 2n, 0x2222n, 0x3333n, 0x1fn, 2048n, 500n, 0n] }); // escalation -19
    steps.push({ op: 4n, arg: 0n, io: [0n, 2n, 0n, 0n, 0n, 0n, 0n, 0n] }); // RUNNING -> FROZEN
    steps.push({ op: 4n, arg: 0n, io: [0n, 3n, 0n, 0n, 0n, 0n, 0n, 0n] }); // FROZEN -> TRANSFERRED
    steps.push({ op: 4n, arg: 0n, io: [0n, 1n, 0n, 0n, 0n, 0n, 0n, 0n] }); // split-brain -17
    for (let i = 0; i < 160; i++) {
      steps.push({
        op: BigInt((i % 5) + 1),
        arg: 0n,
        io: [
          rng() % 6n,
          rng() % 12n,
          rng() & 0xffffn,
          rng() & 0xffffn,
          rng() % 0x30n,
          (rng() % 8192n) + 1n,
          (rng() % 10000n) + 1n,
          rng() & 0xffffn,
        ],
      });
    }
    return {
      bufSize,
      initState,
      steps,
      benchInit: (fn, buf, io) => {
        initState(buf);
        const vals = [0n, 1n, 0x1234n, 0x5678n, 0x1fn, 4096n, 1000000n, 42n];
        for (let k = 0; k < vals.length; k++) writeU64(io, k * 8, vals[k]);
        fn(ptr(buf), ptr(io), 1n, 0n);
        const hs = [0n, 2n, 0x2222n, 0x3333n, 0x1fn, 4096n, 1000000n, 0n];
        for (let k = 0; k < hs.length; k++) writeU64(io, k * 8, hs[k]);
      },
      nativeOp: 3n,
      nativeArg: 0n,
      nativeIters: 2000000,
    };
  }

  if (kernel === 'os_mesh_proto') {
    const bufSize = 256;
    const initState = (buf) => buf.fill(0);
    const steps = [];
    for (let i = 0; i < 60; i++) {
      const opc = BigInt((i % 7) + 1);
      const caps = BigInt((i * 5 + 3) & 0x1f);
      const hops = BigInt(i % 10);
      steps.push({ op: 1n, arg: 0n, io: [opc, caps, hops, BigInt(i + 1), 16n, 42n] });
      steps.push({ op: 2n, arg: 40n, io: [0n, 0n, 0n, 0n, 0n, 0n] });
      steps.push({ op: 3n, arg: 0n, io: [caps, BigInt(i & 0x1f), hops, 0n, 0n, 0n] });
    }
    for (let i = 0; i < 40; i++) {
      steps.push({
        op: BigInt(Number(rng() % 5n)),
        arg: rng() % 128n,
        io: [rng() % 200n, rng() % 64n, rng() % 16n, rng() & 0xffffffffn, rng() % 2048n, rng() & 0xffffffffn],
      });
    }
    return {
      bufSize,
      initState,
      steps,
      benchInit: (fn, buf, io) => {
        initState(buf);
        io.fill(0);
        writeU64(io, 0, 2n); // KV_GET
        writeU64(io, 8, 0x1fn);
        writeU64(io, 16, 2n);
        writeU64(io, 24, 99n);
        writeU64(io, 32, 16n);
        writeU64(io, 40, 7n);
        fn(ptr(buf), ptr(io), 1n, 0n); // populate canonical NMSH v1 header in buf
      },
      nativeOp: 2n, // DECODE_AND_AUTH hot path
      nativeArg: 40n,
      nativeIters: 2000000,
    };
  }

  if (kernel === 'os_net_frame') {
    const bufSize = 2048;
    const initState = (buf) => buf.fill(0);
    const steps = [];
    for (let i = 0; i < 80; i++) {
      const payloadLen = BigInt((i * 19) % 1600);
      steps.push({
        op: 2n,
        arg: 0n,
        io: [0x0a000001n, 0x0a000002n, 4242n, 4242n, payloadLen, 0x1234n],
      });
      steps.push({
        op: 1n,
        arg: 42n + (payloadLen <= 1472n ? payloadLen : 0n),
        io: [0n, 0n, 0n, 0n, 0n, 0n],
      });
    }
    for (let i = 0; i < 40; i++) {
      steps.push({
        op: BigInt(Number(rng() % 4n)),
        arg: rng() % 2048n,
        io: [rng() & 0xffffffffn, rng() & 0xffffffffn, rng() & 0xffffn, rng() & 0xffffn, rng() % 2000n, rng() & 0xffffn],
      });
    }
    return {
      bufSize,
      initState,
      steps,
      benchInit: (fn, buf, io) => {
        initState(buf);
        io.fill(0);
        writeU64(io, 0, 0xac100201n);
        writeU64(io, 8, 0xac100236n);
        writeU64(io, 16, 4242n);
        writeU64(io, 24, 4242n);
        writeU64(io, 32, 64n);
        writeU64(io, 40, 0x3b4cn);
        fn(ptr(buf), ptr(io), 2n, 0n); // build valid Eth+IPv4+UDP frame in buf
      },
      nativeOp: 1n, // CLASSIFY_RX hot path (heavy packed BE loads!)
      nativeArg: 106n,
      nativeIters: 2000000,
    };
  }

  if (kernel === 'os_kv_engine') {
    const bufSize = 4096;
    const initState = (buf) => buf.fill(0);
    const steps = [];
    for (let i = 0; i < 50; i++) {
      const h = BigInt(i % 24) * 3n + 7n;
      const kw0 = 0x6b657900n + BigInt(i % 24);
      const vw0 = 0x76616c00n + BigInt(i);
      steps.push({ op: 2n, arg: 0n, io: [h, 8n, kw0, 0n, 8n, vw0, 0n, 0n] }); // SET
      steps.push({ op: 1n, arg: 0n, io: [h, 8n, kw0, 0n, 0n, 0n, 0n, 0n] });  // GET
      if (i % 5 === 4) {
        steps.push({ op: 3n, arg: 0n, io: [h, 8n, kw0, 0n, 0n, 0n, 0n, 0n] }); // DEL
      }
    }
    for (let i = 0; i < 50; i++) {
      steps.push({
        op: BigInt(Number(rng() % 5n)),
        arg: 0n,
        io: [rng() & 0xffffn, rng() % 20n, rng() & 0xffffn, rng() & 0xffffn, rng() % 20n, rng(), rng(), 0n],
      });
    }
    return {
      bufSize,
      initState,
      steps,
      benchInit: (fn, buf, io) => {
        initState(buf);
        for (let i = 0; i < 20; i++) {
          io.fill(0);
          writeU64(io, 0, 5n);
          writeU64(io, 8, 8n);
          writeU64(io, 16, 0x100n + BigInt(i));
          writeU64(io, 24, 0n);
          writeU64(io, 32, 8n);
          writeU64(io, 40, 0x900n + BigInt(i));
          fn(ptr(buf), ptr(io), 2n, 0n);
        }
        io.fill(0);
        writeU64(io, 0, 5n);
        writeU64(io, 8, 8n);
        writeU64(io, 16, 0x100n + 19n);
      },
      nativeOp: 1n, // GET linear probe across 20 colliding slots!
      nativeArg: 0n,
      nativeIters: 500000,
    };
  }

  if (kernel === 'os_shell_parse') {
    const bufSize = 256;
    const initState = (buf) => buf.fill(0);
    const lines = [
      'help',
      '  ps  ',
      'set kv:alpha 42\r\n',
      'get kv:alpha',
      'del kv:alpha',
      'write fs:boot/hello.txt payload',
      'cat fs:boot/hello.txt',
      'ls fs:/',
      'spawn exec:worker 1000',
      'hotswap proc:0 new_hash',
      'mesh mesh:peer2 ping',
      '   ',
      'unknown_command_too_long_xyz foo',
      'shutdown\n',
      'schemes',
      'mem',
      'mkfs blk:0',
      'step proc:1',
    ];
    const steps = [];
    for (let rep = 0; rep < 10; rep++) {
      for (const line of lines) {
        steps.push({ op: 1n, arg: BigInt(line.length), line, io: [0n, 0n, 0n, 0n, 0n, 0n] });
      }
    }
    steps.push({ op: 1n, arg: 300n, line: 'help', io: [0n] }); // > 256 -> -2
    steps.push({ op: 2n, arg: 4n, line: 'help', io: [0n] });   // bad op -> -2
    const benchLine = Buffer.from('  hotswap exec:sip0/v2 0x1f 4096 100000\r\n', 'utf8');
    return {
      bufSize,
      initState,
      steps,
      benchInit: (_fn, buf, io) => {
        buf.fill(0);
        benchLine.copy(buf, 0);
        io.fill(0);
      },
      nativeOp: 1n,
      nativeArg: BigInt(benchLine.length),
      nativeIters: 500000,
    };
  }

  throw new Error(`Unknown kernel ${kernel}`);
}

function buildNativeZen5BenchDriver() {
  const cPath = path.join(BENCH_DIR, 'bench_native.c');
  const soPath = path.join(BENCH_DIR, 'bench_native.so');
  const cSrc = `
#define _POSIX_C_SOURCE 200809L
#include <dlfcn.h>
#include <stdint.h>
#include <time.h>

typedef int64_t (*sw_fn_t)(void *, void *, int64_t, int64_t);

int64_t bench_so_pair(
    const char *base_so, const char *opt_so, const char *sym,
    void *b_buf, void *b_io, void *o_buf, void *o_io,
    int64_t op, int64_t arg, int64_t iters,
    int64_t *out_base_ns, int64_t *out_opt_ns) {
  void *hb = dlopen(base_so, RTLD_NOW | RTLD_LOCAL);
  void *ho = dlopen(opt_so, RTLD_NOW | RTLD_LOCAL);
  if (!hb || !ho) return -9999;
  sw_fn_t fb = (sw_fn_t)dlsym(hb, sym);
  sw_fn_t fo = (sw_fn_t)dlsym(ho, sym);
  if (!fb || !fo) { dlclose(hb); dlclose(ho); return -9998; }

  volatile int64_t sink = 0;
  for (int64_t w = 0; w < 10000; w++) {
    sink ^= fb(b_buf, b_io, op, arg);
    sink ^= fo(o_buf, o_io, op, arg);
  }

  int64_t rounds = 4;
  int64_t per = iters / rounds;
  int64_t b_ns = 0, o_ns = 0;
  struct timespec t0, t1, t2;
  for (int64_t r = 0; r < rounds; r++) {
    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (int64_t i = 0; i < per; i++) sink ^= fb(b_buf, b_io, op, arg);
    clock_gettime(CLOCK_MONOTONIC, &t1);
    for (int64_t i = 0; i < per; i++) sink ^= fo(o_buf, o_io, op, arg);
    clock_gettime(CLOCK_MONOTONIC, &t2);
    b_ns += (int64_t)(t1.tv_sec - t0.tv_sec) * 1000000000LL + (int64_t)(t1.tv_nsec - t0.tv_nsec);
    o_ns += (int64_t)(t2.tv_sec - t1.tv_sec) * 1000000000LL + (int64_t)(t2.tv_nsec - t1.tv_nsec);
  }
  *out_base_ns = b_ns;
  *out_opt_ns = o_ns;
  int64_t rb = fb(b_buf, b_io, op, arg);
  int64_t ro = fo(o_buf, o_io, op, arg);
  dlclose(hb);
  dlclose(ho);
  return (rb == ro) ? 0 : -9997;
}
`;
  fs.writeFileSync(cPath, cSrc);
  const ccRes = runCmd(CLANG_WRAPPER_BIN, ['-O2', '-shared', '-fPIC', '-o', soPath, cPath, '-ldl']);
  assert.equal(ccRes.status, 0, `Failed compiling native bench driver:\n${ccRes.stderr}`);
  const lib = dlopen(soPath, {
    bench_so_pair: {
      args: [
        FFIType.cstring,
        FFIType.cstring,
        FFIType.cstring,
        FFIType.ptr,
        FFIType.ptr,
        FFIType.ptr,
        FFIType.ptr,
        FFIType.i64,
        FFIType.i64,
        FFIType.i64,
        FFIType.ptr,
        FFIType.ptr,
      ],
      returns: FFIType.i64,
    },
  });
  return { lib, benchPair: lib.symbols.bench_so_pair };
}

function runZen5ParityAndBench(statsJson) {
  const nativeDriver = buildNativeZen5BenchDriver();
  const results = [];
  let totalParityChecks = 0;
  let logSpeedupSum = 0;

  try {
    for (const row of statsJson.kernels) {
      const kernel = row.kernel;
      const fnName = row.fn_name;
      const baseSo = path.join(BENCH_DIR, `baseline_${kernel}.so`);
      const optSo = path.join(BENCH_DIR, `regalloc_${kernel}.so`);

      const baseHandle = loadSwKernel(baseSo, fnName);
      const optHandle = loadSwKernel(optSo, fnName);

      try {
        const harness = buildKernelHarness(kernel);

        // 1. Live AMD Zen 5 bit-identical parity verification
        const baseBuf = Buffer.alloc(harness.bufSize);
        const optBuf = Buffer.alloc(harness.bufSize);
        const baseIo = Buffer.alloc(64);
        const optIo = Buffer.alloc(64);
        harness.initState(baseBuf);
        harness.initState(optBuf);

        for (let i = 0; i < harness.steps.length; i++) {
          const st = harness.steps[i];
          if (st.line !== undefined) {
            baseBuf.fill(0);
            optBuf.fill(0);
            Buffer.from(st.line, 'utf8').copy(baseBuf, 0);
            Buffer.from(st.line, 'utf8').copy(optBuf, 0);
          }
          baseIo.fill(0);
          optIo.fill(0);
          for (let k = 0; k < st.io.length && k < 8; k++) {
            writeU64(baseIo, k * 8, st.io[k]);
            writeU64(optIo, k * 8, st.io[k]);
          }

          const rBase = baseHandle.fn(ptr(baseBuf), ptr(baseIo), st.op, st.arg);
          const rOpt = optHandle.fn(ptr(optBuf), ptr(optIo), st.op, st.arg);

          assert.equal(
            rOpt,
            rBase,
            `PARITY MISMATCH in ${kernel} step #${i} (op=${st.op}): regalloc=${rOpt} != baseline=${rBase}`
          );
          assert.equal(
            Buffer.compare(optBuf, baseBuf),
            0,
            `STATE BUFFER MISMATCH in ${kernel} step #${i} (op=${st.op})`
          );
          assert.equal(
            Buffer.compare(optIo, baseIo),
            0,
            `IO BUFFER MISMATCH in ${kernel} step #${i} (op=${st.op})`
          );
          totalParityChecks += 1;
        }

        // 2. Live AMD Zen 5 zero-FFI-overhead native x86-64 benchmark (CLOCK_MONOTONIC)
        const bBuf = Buffer.alloc(harness.bufSize);
        const bIo = Buffer.alloc(64);
        const oBuf = Buffer.alloc(harness.bufSize);
        const oIo = Buffer.alloc(64);
        harness.benchInit(baseHandle.fn, bBuf, bIo);
        harness.benchInit(optHandle.fn, oBuf, oIo);

        const outBaseNs = new BigInt64Array(1);
        const outOptNs = new BigInt64Array(1);
        const rc = nativeDriver.benchPair(
          Buffer.from(`${baseSo}\0`),
          Buffer.from(`${optSo}\0`),
          Buffer.from(`${fnName}\0`),
          ptr(bBuf),
          ptr(bIo),
          ptr(oBuf),
          ptr(oIo),
          harness.nativeOp,
          harness.nativeArg,
          BigInt(harness.nativeIters),
          ptr(outBaseNs),
          ptr(outOptNs)
        );
        assert.equal(rc, 0n, `Native Zen 5 bench parity failed for ${kernel} (rc=${rc})`);
        assert.equal(Buffer.compare(oBuf, bBuf), 0, `Native bench buf mismatch for ${kernel}`);
        assert.equal(Buffer.compare(oIo, bIo), 0, `Native bench io mismatch for ${kernel}`);

        const totalIters = Math.floor(harness.nativeIters / 4) * 4;
        const baseNsPerCall = Number(outBaseNs[0]) / totalIters;
        const optNsPerCall = Number(outOptNs[0]) / totalIters;
        const speedupX = baseNsPerCall / optNsPerCall;
        logSpeedupSum += Math.log(speedupX);

        results.push({
          ...row,
          size_reduction_pct: Number(row.size_reduction_pct.toFixed(2)),
          compression_ratio: Number(row.compression_ratio.toFixed(3)),
          zen5_parity_checks: harness.steps.length + 1,
          zen5_parity_mismatches: 0,
          zen5_bench_iters: totalIters,
          baseline_ns_per_call: Number(baseNsPerCall.toFixed(2)),
          regalloc_ns_per_call: Number(optNsPerCall.toFixed(2)),
          zen5_speedup_x: Number(speedupX.toFixed(3)),
        });
      } finally {
        baseHandle.lib.close();
        optHandle.lib.close();
      }
    }
  } finally {
    nativeDriver.lib.close();
  }

  const geomeanSpeedupX = Math.exp(logSpeedupSum / results.length);
  return {
    kernels: results,
    total_parity_checks: totalParityChecks,
    total_parity_mismatches: 0,
    geomean_zen5_speedup_x: Number(geomeanSpeedupX.toFixed(3)),
  };
}

function main() {
  console.log('=== Round 3 Track 5: Verified ARM64 (Aarch64PureSem) + Register-Allocating StoreWorld x86-64 ===');

  assert.ok(fs.existsSync(PROOF_PATH), `Missing proof file: ${PROOF_PATH}`);
  const sourceText = fs.readFileSync(PROOF_PATH, 'utf8');
  const sourceLines = sourceText.split('\n').length;
  const proofSha256 = sha256File(PROOF_PATH);

  // Source audit: 0 sorry/admit/axiom/bv_decide outside comments
  const stripped = sourceText.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
  const forbiddenMatches = stripped.match(/\b(sorry|admit|axiom|bv_decide)\b/g) || [];
  assert.equal(
    forbiddenMatches.length,
    0,
    `Forbidden tokens found in Aarch64PureSem.lean: ${forbiddenMatches.join(', ')}`
  );

  const verRes = runCmd(LEAN_BIN, ['--version']);
  assert.equal(verRes.status, 0, `lean --version failed: ${verRes.stderr}`);
  const leanVersion = verRes.stdout.trim();
  const leanBinSha256 = sha256File(LEAN_BIN);
  const leanexportSha256 = sha256File(LEANEXPORT_BIN);
  const nanodaSha256 = sha256File(NANODA_BIN);
  const leancheckerSha256 = sha256File(LEANCHECKER_BIN);

  const leanEnv = {
    ...process.env,
    PATH: `${LEAN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: OLEAN_DIR,
  };
  const rustEnv = {
    ...process.env,
    PATH: `${RUST_BIN_DIR}:${process.env.PATH || ''}`,
    CARGO_TARGET_DIR,
    NOBLE_R3_REGALLOC_OUT_DIR: BENCH_DIR,
  };

  try {
    fs.rmSync(OLEAN_DIR, { recursive: true, force: true });
    fs.rmSync(EXPORT_DIR, { recursive: true, force: true });
    fs.rmSync(BENCH_DIR, { recursive: true, force: true });
    fs.mkdirSync(OLEAN_DIR, { recursive: true });
    fs.mkdirSync(EXPORT_DIR, { recursive: true });
    fs.mkdirSync(BENCH_DIR, { recursive: true });

    // -------------------------------------------------------------------------
    // Stage 1: Formal Verification of Aarch64PureSem.lean
    // -------------------------------------------------------------------------
    console.log('\n[Stage 1.1] Compiling Aarch64PureSem.lean fresh with Lean 4.35.0 ...');
    const oleanPath = path.join(OLEAN_DIR, 'Aarch64PureSem.olean');
    const compileRes = runCmd(LEAN_BIN, ['-o', oleanPath, PROOF_PATH], { env: leanEnv });
    assert.equal(
      compileRes.status,
      0,
      `Lean compilation failed:\n${compileRes.stderr}\n${compileRes.stdout}`
    );
    const compileCombined = `${compileRes.stdout}\n${compileRes.stderr}`;
    const warningCount = (compileCombined.match(/\bwarning:/g) || []).length;
    assert.equal(warningCount, 0, `Expected 0 Lean warnings, got ${warningCount}:\n${compileCombined}`);

    const theoremAxioms = parseAxioms(compileRes.stdout);
    const observedSet = new Set();
    for (const thm of A64_THEOREMS) {
      assert.ok(
        Object.prototype.hasOwnProperty.call(theoremAxioms, thm),
        `Missing #print axioms output for ${thm}`
      );
      for (const ax of theoremAxioms[thm]) observedSet.add(ax);
    }
    const observedAxioms = [...observedSet].sort();
    console.log(
      `  PASS: ${compileRes.elapsedMs.toFixed(1)} ms, 0 warnings, ${A64_THEOREMS.length}/${A64_THEOREMS.length} theorems in ${JSON.stringify(observedAxioms)}`
    );

    console.log(`\n[Stage 1.2] Running leanexport on ${A64_THEOREMS.length} exported theorems ...`);
    const exportPath = path.join(EXPORT_DIR, 'Aarch64PureSem.export');
    const expRes = runCmd(LEANEXPORT_BIN, ['Aarch64PureSem', '--', ...A64_THEOREMS], {
      env: leanEnv,
    });
    assert.equal(expRes.status, 0, `leanexport failed:\n${expRes.stderr}\n${expRes.stdout}`);
    fs.writeFileSync(exportPath, expRes.stdout);
    const exportBytes = Buffer.byteLength(expRes.stdout, 'utf8');
    const exportLines = expRes.stdout.split('\n').filter(Boolean).length;
    const exportSha256 = sha256File(exportPath);
    console.log(`  PASS: ${expRes.elapsedMs.toFixed(1)} ms, ${exportLines} lines, ${exportBytes} bytes`);

    console.log('\n[Stage 1.3] Running nanoda_bin under strict ulimit -s 8192 (8 MiB stack) ...');
    const nanodaCfgPath = path.join(EXPORT_DIR, 'nanoda_8mb.json');
    fs.writeFileSync(
      nanodaCfgPath,
      JSON.stringify(
        {
          export_file_path: exportPath,
          use_stdin: false,
          num_threads: 1,
          permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
          unpermitted_axiom_hard_error: true,
          unsafe_permit_all_axioms: false,
          nat_extension: true,
          string_extension: true,
          print_success_message: true,
          stack_size_bytes: 8388608,
        },
        null,
        2
      )
    );
    const nanodaRes = runCmd(
      'bash',
      ['-c', `ulimit -s 8192 && "${NANODA_BIN}" "${nanodaCfgPath}"`],
      { env: leanEnv }
    );
    assert.equal(nanodaRes.status, 0, `nanoda_bin FAILED:\n${nanodaRes.stderr}\n${nanodaRes.stdout}`);
    const nanodaDecls = parseNanodaDecls(nanodaRes.stdout, nanodaRes.stderr);
    assert.ok(nanodaDecls !== null && nanodaDecls > 0, `Invalid nanoda decl count: ${nanodaRes.stdout}`);
    console.log(
      `  PASS: ${nanodaRes.elapsedMs.toFixed(1)} ms, declarations_checked=${nanodaDecls}`
    );

    console.log('\n[Stage 1.4] Running leanchecker-paranoid --fresh Aarch64PureSem ...');
    const paranoidRes = runCmd(LEANCHECKER_BIN, ['--fresh', 'Aarch64PureSem'], { env: leanEnv });
    assert.equal(
      paranoidRes.status,
      0,
      `leanchecker-paranoid --fresh FAILED:\n${paranoidRes.stderr}\n${paranoidRes.stdout}`
    );
    console.log(`  PASS: ${paranoidRes.elapsedMs.toFixed(1)} ms`);

    const strayOleans = fs.readdirSync(PROOFS_DIR).filter((f) => f.endsWith('.olean'));
    assert.equal(strayOleans.length, 0, `Stray .oleans in proofs/: ${strayOleans.join(', ')}`);

    // -------------------------------------------------------------------------
    // Stage 2: Register-Allocating StoreWorld vs Baseline (Rust + Live Zen 5)
    // -------------------------------------------------------------------------
    console.log('\n[Stage 2.1] Building & running Rust store_world_regalloc tests (compiling 8 OS kernels) ...');
    const cargoRes = runCmd(
      CARGO_BIN,
      ['test', '--locked', '-p', 'noble-lower', '--lib', 'store_world_regalloc'],
      { cwd: REPO_ROOT, env: rustEnv }
    );
    assert.equal(
      cargoRes.status,
      0,
      `cargo test store_world_regalloc FAILED:\n${cargoRes.stderr}\n${cargoRes.stdout}`
    );
    const statsPath = path.join(BENCH_DIR, 'regalloc-stats.json');
    assert.ok(fs.existsSync(statsPath), `Missing exported regalloc-stats.json`);
    const statsJson = JSON.parse(fs.readFileSync(statsPath, 'utf8'));
    console.log(
      `  PASS: ${cargoRes.elapsedMs.toFixed(1)} ms, aggregate text ${statsJson.total_baseline_text_bytes} B -> ${statsJson.total_regalloc_text_bytes} B (-${statsJson.aggregate_size_reduction_pct.toFixed(2)}%, ${statsJson.aggregate_compression_ratio.toFixed(2)}x smaller)`
    );

    console.log('\n[Stage 2.2] Running live AMD Zen 5 bun:ffi bit-identical parity & latency benchmark on all 8 OS kernels ...');
    const zen5 = runZen5ParityAndBench(statsJson);
    for (const k of zen5.kernels) {
      console.log(
        `  ${k.kernel.padEnd(16)} text: ${String(k.baseline_text_bytes).padStart(4)} B -> ${String(k.regalloc_text_bytes).padStart(4)} B (-${k.size_reduction_pct.toFixed(2)}%, ${k.compression_ratio.toFixed(2)}x) | frame: ${k.baseline_frame_bytes} -> ${k.regalloc_frame_bytes} B | zen5: ${k.baseline_ns_per_call.toFixed(1)} ns -> ${k.regalloc_ns_per_call.toFixed(1)} ns (${k.zen5_speedup_x.toFixed(2)}x) | parity: ${k.zen5_parity_checks}/${k.zen5_parity_checks} OK`
      );
    }
    console.log(
      `  PASS: ${zen5.total_parity_checks} live Zen 5 parity checks (0 mismatches), geomean speedup = ${zen5.geomean_zen5_speedup_x}x`
    );

    const receipt = {
      schema: 'noble-r3-aarch64-regalloc-receipt/v1',
      milestone: 'R3-TRACK-5-AARCH64-AND-REGALLOC',
      title:
        'Verified ARM64 (Aarch64PureSem.lean, 4th Formally Verified ISA) + Register-Allocating StoreWorld x86-64 Codegen Optimizer',
      timestamp_utc: new Date().toISOString(),
      host: os.hostname(),
      cpu_model: getCpuModel(),
      status: 'PASS',
      trust_model: 'lean4.35+nanoda-8MB+leanchecker-paranoid-fresh',
      stage1_aarch64_formal_verification: {
        proof_path: 'verification/gpu-lower/proofs/Aarch64PureSem.lean',
        proof_sha256: proofSha256,
        line_count: sourceLines,
        isa: 'aarch64',
        abi: 'AAPCS64',
        verification_tier: 'T1_NATIVE_BYTES',
        timing_grade_policy: 'step_count_only_ooo',
        verified_arm64_kernels: [
          {
            name: 'a64_cap_attenuate',
            words: 3,
            bytes: 12,
            theorem: 'Aarch64PureSem.a64_cap_attenuate_sound',
          },
          {
            name: 'a64_mesh_delegate',
            words: 10,
            bytes: 40,
            theorem: 'Aarch64PureSem.a64_mesh_delegate_sound',
          },
          {
            name: 'a64_sip_subsumption',
            words: 11,
            bytes: 44,
            theorem: 'Aarch64PureSem.a64_sip_subsumption_sound',
          },
          {
            name: 'a64_slot_update_select',
            words: 10,
            bytes: 40,
            theorem: 'Aarch64PureSem.a64_slot_update_select_sound',
          },
        ],
        exported_theorem_count: A64_THEOREMS.length,
        exported_theorems: A64_THEOREMS,
        fail_closed_negative_controls: A64_NEGATIVE_CONTROLS,
        lean_version: leanVersion,
        toolchain_sha256: {
          lean: leanBinSha256,
          leanexport: leanexportSha256,
          nanoda_bin: nanodaSha256,
          leanchecker_paranoid: leancheckerSha256,
        },
        lean_compile_ms: Number(compileRes.elapsedMs.toFixed(1)),
        lean_warnings: warningCount,
        sorry_count: 0,
        native_axioms: 0,
        permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
        observed_axioms: observedAxioms,
        theorem_axioms: theoremAxioms,
        leanexport: {
          status: 'PASS',
          wall_ms: Number(expRes.elapsedMs.toFixed(1)),
          export_lines: exportLines,
          export_bytes: exportBytes,
          export_sha256: exportSha256,
          exported_roots: A64_THEOREMS.length,
        },
        nanoda_bin: {
          status: 'PASS',
          ulimit_s_kb: 8192,
          stack_size_bytes: 8388608,
          unpermitted_axiom_hard_error: true,
          declarations_checked: nanodaDecls,
          wall_ms: Number(nanodaRes.elapsedMs.toFixed(1)),
        },
        leanchecker_paranoid_fresh: {
          status: 'PASS',
          wall_ms: Number(paranoidRes.elapsedMs.toFixed(1)),
        },
        proofs_dir_olean_count: strayOleans.length,
      },
      stage2_store_world_regalloc_x86_64: {
        module_path: 'crates/noble-lower/src/store_world_regalloc.rs',
        forbid_unsafe_code: true,
        allocatable_registers: ['r8', 'r9', 'r10', 'r11', 'rbx', 'r12', 'r13', 'r14', 'r15'],
        optimizations: [
          'top_level_constant_propagation',
          'fused_cmp_jcc_branch_lowering',
          'loop_aware_live_interval_register_coloring',
          'color_reused_disp8_spill_frame',
          'empty_branch_jmp_elision',
        ],
        kernels_tested: zen5.kernels.length,
        total_baseline_text_bytes: statsJson.total_baseline_text_bytes,
        total_regalloc_text_bytes: statsJson.total_regalloc_text_bytes,
        aggregate_size_reduction_pct: Number(statsJson.aggregate_size_reduction_pct.toFixed(2)),
        aggregate_compression_ratio: Number(statsJson.aggregate_compression_ratio.toFixed(3)),
        total_zen5_parity_checks: zen5.total_parity_checks,
        total_zen5_parity_mismatches: zen5.total_parity_mismatches,
        geomean_zen5_speedup_x: zen5.geomean_zen5_speedup_x,
        kernels: zen5.kernels,
      },
    };

    const receiptJson = JSON.stringify(receipt, null, 2) + '\n';
    for (const forbidden of ['/home/', '/Users/', '/tmp/', '/nix/store/']) {
      assert.ok(
        !receiptJson.includes(forbidden),
        `Host-local path '${forbidden}' leaked into receipt JSON!`
      );
    }

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, receiptJson);
    console.log(
      '\nReceipt written to: verification/gpu-lower/receipts/r3-aarch64-tcb-receipt.json'
    );
    console.log('=== ALL STAGE 1 + STAGE 2 CHECKS PASSED 100% ===');
  } finally {
    fs.rmSync(OLEAN_DIR, { recursive: true, force: true });
    fs.rmSync(EXPORT_DIR, { recursive: true, force: true });
    fs.rmSync(BENCH_DIR, { recursive: true, force: true });
  }
}

main();
