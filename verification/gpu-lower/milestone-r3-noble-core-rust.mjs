#!/usr/bin/env bun
/**
 * Round 3 Track 2 End-to-End Verification Gate:
 *   First-Class Rust `crates/noble-core` Compiler (`sandbox_policy.ncore`)
 *     -> Deterministic, `noble-ssa`-validated StoreWorld `.nssa` (`noble-core compile`)
 *     -> Pure x86-64 ELF64 `.so` (`noble-lower compile-store-world`, 0 Clang/LLVM, <= 4096 B)
 *     -> Dual-Kernel PCC Proof (`noble-pcc verify-store-world-pcc --independent-kernel`:
 *        Lean 4.35 `0 sorryAx` + `nanoda_bin` 8 MiB stack + `leanchecker-paranoid --fresh`)
 *     -> 1-Bit ELF Tamper Fail-Closed Negative Control (`E_PCC_SW_BYTES_MISMATCH`)
 *     -> Live AMD Zen 5 `bun:ffi` Silicon Execution with Hardware `PROT_NONE` Guard Pages (5,000 calls)
 *     -> Receipt written to `verification/gpu-lower/receipts/r3-noble-core-rust-receipt.json`
 *        (zero host-local paths!)
 */

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { dlopen, FFIType, toArrayBuffer } from "bun:ffi";
import { blake3Hex } from "../../tools/noble-spec-dossier/blake3.mjs";

const REPO_ROOT = path.resolve(import.meta.dir, "../..");
const NCORE_PATH = path.join(REPO_ROOT, "crates/noble-core/examples/sandbox_policy.ncore");
const RECEIPT_PATH = path.join(REPO_ROOT, "verification/gpu-lower/receipts/r3-noble-core-rust-receipt.json");
const PROOF_DIR = path.join(REPO_ROOT, "verification/gpu-lower/proofs");

const RUST_BIN_DIR =
  process.env.NOBLE_RUST_BIN_DIR ||
  "/nix/store/zs89x63sd9q0rvrlb9f4bwg4v0ka7jfw-rust-default-1.96.0-nightly-2026-03-21/bin";
const LEAN_BIN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";

const WORK_DIR = "/tmp/noble-r3-core-work";
const OLEAN_DIR = "/tmp/noble-r3-core-oleans";
const DEFAULT_TARGET_DIR = process.env.CARGO_TARGET_DIR || "/tmp/noble-target-r3-core";

const ALLOWED_AXIOMS = new Set(["propext", "Classical.choice", "Quot.sound"]);

const OP = Object.freeze({
  SPAWN_SANDBOX: 1n,
  CHECK_SYSCALL: 2n,
  KILL_SANDBOX: 3n,
});

const ERR = Object.freeze({
  NO_SLOT_OR_BAD_CFG: -1n,
  ACCESS_DENIED: -30n,
  QUOTA_EXHAUSTED: -36n,
});

const AUDIT_MAGIC_SBOX = 0x53424F58; // ASCII "SBOX"

function assert(cond, msg) {
  if (!cond) {
    throw new Error(`ASSERTION FAILED: ${msg}`);
  }
}

function resolveBin(name, envKey, allowBuild = false) {
  const candidates = [];
  if (envKey && process.env[envKey]) {
    candidates.push(process.env[envKey]);
  }
  if (process.env.CARGO_TARGET_DIR) {
    candidates.push(path.join(process.env.CARGO_TARGET_DIR, "release", name));
  }
  candidates.push(path.join(REPO_ROOT, "target/release", name));
  candidates.push(path.join(os.homedir(), ".cargo-target/release", name));
  candidates.push(path.join(DEFAULT_TARGET_DIR, "release", name));

  for (const cand of candidates) {
    if (cand && fs.existsSync(cand)) {
      return cand;
    }
  }

  if (allowBuild) {
    console.log(`  Building ${name} into ${DEFAULT_TARGET_DIR}...`);
    const res = spawnSync("cargo", ["build", "--locked", "--release", "-p", name], {
      cwd: REPO_ROOT,
      encoding: "utf8",
      env: {
        ...process.env,
        PATH: `${RUST_BIN_DIR}:${process.env.PATH || ""}`,
        CARGO_TARGET_DIR: DEFAULT_TARGET_DIR,
      },
    });
    assert(res.status === 0, `cargo build -p ${name} failed:\n${res.stderr}\n${res.stdout}`);
    const built = path.join(DEFAULT_TARGET_DIR, "release", name);
    assert(fs.existsSync(built), `Expected built binary at ${built}`);
    return built;
  }

  throw new Error(`Could not locate binary '${name}' in any candidate path`);
}

function runJsonCmd(bin, args, extraEnv = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    cwd: REPO_ROOT,
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
    env: {
      ...process.env,
      PATH: `${LEAN_BIN_DIR}:${RUST_BIN_DIR}:${process.env.PATH || ""}`,
      ...extraEnv,
    },
  });
  const elapsedMs = Math.round(performance.now() - t0);
  const rawOut = (res.stdout || "").trim();
  const rawErr = (res.stderr || "").trim();
  let json = null;
  for (const raw of [rawOut, rawErr]) {
    if (!raw) continue;
    try {
      json = JSON.parse(raw);
      break;
    } catch {
      const idx = raw.indexOf("{");
      if (idx >= 0) {
        try {
          json = JSON.parse(raw.slice(idx));
          break;
        } catch {
          // ignore
        }
      }
    }
  }
  return { status: res.status, stdout: rawOut, stderr: rawErr, json, elapsedMs };
}

function hexToBytes(hex) {
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = Number.parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

function findSubarray(haystack, needle) {
  outer: for (let i = 0; i <= haystack.length - needle.length; i++) {
    for (let j = 0; j < needle.length; j++) {
      if (haystack[i + j] !== needle[j]) continue outer;
    }
    return i;
  }
  return -1;
}

/* =========================================================================
 * Stage 4 Reference Model & Hardware PROT_NONE Guarded Execution
 * ========================================================================= */

class RefSandboxTable {
  constructor() {
    this.activeCount = 0n;
    this.allowTotal = 0n;
    this.denyTotal = 0n;
    this.quotaExhaustedTotal = 0n;
    this.slots = Array.from({ length: 16 }, () => ({
      epoch: 0n,
      capMask: 0n,
      stepQuota: 0,
      usedSteps: 0,
      memPageLimit: 0,
      active: 0,
      flags: 0,
      lastAuditBe: 0,
    }));
  }

  exec(io, op) {
    if (op === OP.SPAWN_SANDBOX) {
      if (
        io.caps > 0x1Fn ||
        io.memPages > 64n ||
        io.stepQuota === 0n ||
        io.stepQuota > 0xFFFFFFFFn
      ) {
        return ERR.NO_SLOT_OR_BAD_CFG;
      }
      let allocSlot = -1;
      for (let i = 0; i < 16; i++) {
        if (allocSlot < 0 && this.slots[i].active === 0) {
          allocSlot = i;
        }
      }
      if (allocSlot < 0) {
        return ERR.NO_SLOT_OR_BAD_CFG;
      }
      const s = this.slots[allocSlot];
      s.epoch = (s.epoch + 1n) & 0xFFFFFFFFFFFFFFFFn;
      s.capMask = io.caps;
      s.stepQuota = Number(io.stepQuota) >>> 0;
      s.usedSteps = 0;
      s.memPageLimit = Number(io.memPages) & 0xFFFF;
      s.active = 1;
      this.activeCount += 1n;

      io.outEpoch = s.epoch;
      io.outRem = io.stepQuota;
      io.auditMagicBe = AUDIT_MAGIC_SBOX;
      io.auditFlagsBe = 2;
      return BigInt(allocSlot);
    }

    if (op === OP.CHECK_SYSCALL) {
      if (io.slotId >= 16n) {
        this.denyTotal += 1n;
        return ERR.ACCESS_DENIED;
      }
      const s = this.slots[Number(io.slotId)];
      if (s.active !== 1 || s.epoch !== io.epoch) {
        this.denyTotal += 1n;
        return ERR.ACCESS_DENIED;
      }
      const capsOk = (io.caps & s.capMask) === io.caps;
      const pagesOk = io.memPages <= BigInt(s.memPageLimit);
      if (!capsOk || !pagesOk) {
        this.denyTotal += 1n;
        return ERR.ACCESS_DENIED;
      }
      if (s.usedSteps < s.stepQuota) {
        s.usedSteps = (s.usedSteps + 1) >>> 0;
        const rem = BigInt(s.stepQuota - s.usedSteps);
        this.allowTotal += 1n;
        io.outEpoch = s.epoch;
        io.outRem = rem;
        io.auditMagicBe = AUDIT_MAGIC_SBOX;
        io.auditFlagsBe = 1;
        return rem;
      }
      this.quotaExhaustedTotal += 1n;
      io.outEpoch = s.epoch;
      io.outRem = 0n;
      return ERR.QUOTA_EXHAUSTED;
    }

    if (op === OP.KILL_SANDBOX) {
      if (io.slotId >= 16n) {
        return ERR.ACCESS_DENIED;
      }
      const s = this.slots[Number(io.slotId)];
      const wasActive = s.active === 1;
      s.epoch = (s.epoch + 1n) & 0xFFFFFFFFFFFFFFFFn;
      s.active = 0;
      if (wasActive) {
        this.activeCount -= 1n;
      }
      io.outEpoch = s.epoch;
      io.outRem = 0n;
      io.auditMagicBe = AUDIT_MAGIC_SBOX;
      io.auditFlagsBe = 3;
      return 0n;
    }

    return ERR.ACCESS_DENIED;
  }
}

function runZen5ProtNoneFuzz(elfPath) {
  const PAGE = 4096;
  const PROT_NONE = 0;
  const PROT_RW = 3;
  const MAP_PRIVATE_ANON = 0x22;

  const libc = dlopen("libc.so.6", {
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

  const kernelLib = dlopen(elfPath, {
    sandbox_policy_exec: {
      args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    },
  });

  function allocGuardedPage() {
    const base = Number(libc.symbols.mmap(0, BigInt(3 * PAGE), PROT_NONE, MAP_PRIVATE_ANON, -1, 0n));
    assert(base > 0, "mmap PROT_NONE failed");
    const rwBase = base + PAGE;
    const mp = libc.symbols.mprotect(rwBase, BigInt(PAGE), PROT_RW);
    assert(mp === 0, "mprotect PROT_READ|PROT_WRITE failed");
    const ab = toArrayBuffer(rwBase, 0, PAGE);
    const u8 = new Uint8Array(ab);
    u8.fill(0);
    return { base, rwBase, ab, u8 };
  }

  const tableGuard = allocGuardedPage();
  const ioGuard = allocGuardedPage();

  const TABLE_LEN = 1024;
  const IO_LEN = 64;

  let tableHighFlush = true;
  let tableOff = PAGE - TABLE_LEN;

  const ref = new RefSandboxTable();
  const counters = {
    total_calls: 0,
    hi_flush_calls: 0,
    lo_flush_calls: 0,
    spawn_ok: 0,
    spawn_err: 0,
    check_allow: 0,
    check_cap_or_mem_or_epoch_deny: 0,
    check_quota_exhausted: 0,
    kill_ok: 0,
    kill_bad: 0,
    invalid_op_rejected: 0,
    stale_epoch_rejections: 0,
    mismatches: 0,
  };

  function flipTablePlacement() {
    const curBytes = new Uint8Array(tableGuard.u8.slice(tableOff, tableOff + TABLE_LEN));
    tableGuard.u8.fill(0xAA);
    tableHighFlush = !tableHighFlush;
    tableOff = tableHighFlush ? PAGE - TABLE_LEN : 0;
    tableGuard.u8.set(curBytes, tableOff);
  }

  function invoke(op, params = {}, arg = 0n) {
    const ioHigh = (counters.total_calls & 1) === 0;
    const ioOff = ioHigh ? PAGE - IO_LEN : 0;
    if (ioHigh) counters.hi_flush_calls++;
    else counters.lo_flush_calls++;

    ioGuard.u8.fill(0x55);
    const ioView = new DataView(ioGuard.ab, ioOff, IO_LEN);
    for (let k = 0; k < IO_LEN; k++) ioView.setUint8(k, 0);

    const ioModel = {
      slotId: BigInt(params.slotId ?? 0n),
      epoch: BigInt(params.epoch ?? 0n),
      caps: BigInt(params.caps ?? 0n),
      memPages: BigInt(params.memPages ?? 0n),
      stepQuota: BigInt(params.stepQuota ?? 0n),
      outEpoch: 0n,
      outRem: 0n,
      auditMagicBe: 0,
      auditOpBe: 0,
      auditFlagsBe: 0,
    };

    ioView.setBigUint64(0, ioModel.slotId, true);
    ioView.setBigUint64(8, ioModel.epoch, true);
    ioView.setBigUint64(16, ioModel.caps, true);
    ioView.setBigUint64(24, ioModel.memPages, true);
    ioView.setBigUint64(32, ioModel.stepQuota, true);

    const isInvalidOp =
      op !== OP.SPAWN_SANDBOX && op !== OP.CHECK_SYSCALL && op !== OP.KILL_SANDBOX;
    const tableSnapBefore = isInvalidOp
      ? new Uint8Array(tableGuard.u8.slice(tableOff, tableOff + TABLE_LEN))
      : null;

    const gotRc = BigInt(
      kernelLib.symbols.sandbox_policy_exec(
        tableGuard.rwBase + tableOff,
        ioGuard.rwBase + ioOff,
        op,
        arg
      )
    );
    const expRc = ref.exec(ioModel, op);

    counters.total_calls++;
    if (gotRc !== expRc) {
      counters.mismatches++;
      throw new Error(
        `Return mismatch on call #${counters.total_calls} (op=${op}): got=${gotRc}, exp=${expRc}`
      );
    }

    const tView = new DataView(tableGuard.ab, tableOff, TABLE_LEN);
    const gActive = tView.getBigUint64(0, true);
    const gAllow = tView.getBigUint64(8, true);
    const gDeny = tView.getBigUint64(16, true);
    const gQuota = tView.getBigUint64(24, true);
    if (
      gActive !== ref.activeCount ||
      gAllow !== ref.allowTotal ||
      gDeny !== ref.denyTotal ||
      gQuota !== ref.quotaExhaustedTotal
    ) {
      counters.mismatches++;
      throw new Error(
        `Header counter mismatch on call #${counters.total_calls}: ` +
          `got=[${gActive},${gAllow},${gDeny},${gQuota}], ` +
          `exp=[${ref.activeCount},${ref.allowTotal},${ref.denyTotal},${ref.quotaExhaustedTotal}]`
      );
    }

    const gOutEpoch = ioView.getBigUint64(40, true);
    const gOutRem = ioView.getBigUint64(48, true);
    const gMagicBe = ioView.getUint32(56, false);
    const gOpBe = ioView.getUint16(60, false);
    const gFlagsBe = ioView.getUint16(62, false);
    if (
      gOutEpoch !== ioModel.outEpoch ||
      gOutRem !== ioModel.outRem ||
      gMagicBe !== ioModel.auditMagicBe ||
      gOpBe !== ioModel.auditOpBe ||
      gFlagsBe !== ioModel.auditFlagsBe
    ) {
      counters.mismatches++;
      throw new Error(
        `IO mismatch on call #${counters.total_calls} (op=${op}, rc=${gotRc}): ` +
          `got={epoch:${gOutEpoch},rem:${gOutRem},magic:0x${gMagicBe.toString(16)},op:${gOpBe},flags:${gFlagsBe}}, ` +
          `exp={epoch:${ioModel.outEpoch},rem:${ioModel.outRem},magic:0x${ioModel.auditMagicBe.toString(16)},op:${ioModel.auditOpBe},flags:${ioModel.auditFlagsBe}}`
      );
    }

    if (tableSnapBefore) {
      const after = tableGuard.u8.subarray(tableOff, tableOff + TABLE_LEN);
      for (let i = 0; i < TABLE_LEN; i++) {
        if (after[i] !== tableSnapBefore[i]) {
          counters.mismatches++;
          throw new Error(`Invalid op=${op} mutated table byte ${i}!`);
        }
      }
      counters.invalid_op_rejected++;
    }

    if (op === OP.SPAWN_SANDBOX) {
      if (gotRc >= 0n) counters.spawn_ok++;
      else counters.spawn_err++;
    } else if (op === OP.CHECK_SYSCALL) {
      if (gotRc >= 0n) counters.check_allow++;
      else if (gotRc === ERR.QUOTA_EXHAUSTED) counters.check_quota_exhausted++;
      else counters.check_cap_or_mem_or_epoch_deny++;
    } else if (op === OP.KILL_SANDBOX) {
      if (gotRc === 0n) counters.kill_ok++;
      else counters.kill_bad++;
    }

    return { rc: gotRc, outEpoch: gOutEpoch, outRem: gOutRem };
  }

  function verifyAll16SlotsMatchModel() {
    const tView = new DataView(tableGuard.ab, tableOff, TABLE_LEN);
    for (let i = 0; i < 16; i++) {
      const base = 32 + i * 32;
      const s = ref.slots[i];
      assert(tView.getBigUint64(base + 0, true) === s.epoch, `slot ${i} epoch`);
      assert(tView.getBigUint64(base + 8, true) === s.capMask, `slot ${i} cap_mask`);
      assert(tView.getUint32(base + 16, true) === s.stepQuota, `slot ${i} step_quota`);
      assert(tView.getUint32(base + 20, true) === s.usedSteps, `slot ${i} used_steps`);
      assert(tView.getUint16(base + 24, true) === s.memPageLimit, `slot ${i} mem_page_limit`);
      assert(tView.getUint8(base + 26) === s.active, `slot ${i} active`);
      assert(tView.getUint8(base + 27) === s.flags, `slot ${i} flags`);
      assert(tView.getUint32(base + 28, false) === s.lastAuditBe, `slot ${i} last_audit_be`);
    }
  }

  const t0 = performance.now();

  try {
    // 1. Targeted scenarios covering every policy invariant
    // 1a. Bad SPAWN configs -> Err(-1)
    assert(invoke(OP.SPAWN_SANDBOX, { caps: 0x20n, memPages: 16n, stepQuota: 5n }).rc === ERR.NO_SLOT_OR_BAD_CFG, "cap_mask>0x1F");
    assert(invoke(OP.SPAWN_SANDBOX, { caps: 0x07n, memPages: 65n, stepQuota: 5n }).rc === ERR.NO_SLOT_OR_BAD_CFG, "mem_pages>64");
    assert(invoke(OP.SPAWN_SANDBOX, { caps: 0x07n, memPages: 16n, stepQuota: 0n }).rc === ERR.NO_SLOT_OR_BAD_CFG, "quota==0");
    assert(invoke(OP.SPAWN_SANDBOX, { caps: 0x07n, memPages: 16n, stepQuota: 0x100000000n }).rc === ERR.NO_SLOT_OR_BAD_CFG, "quota>u32");

    // 1b. Valid spawn -> Ok(0), epoch=1
    const s0 = invoke(OP.SPAWN_SANDBOX, { caps: 0x07n, memPages: 32n, stepQuota: 3n });
    assert(s0.rc === 0n && s0.outEpoch === 1n, "spawn slot 0");

    // 1c. Allow, cap-denied, mem-limit-denied, quota-exhausted
    assert(invoke(OP.CHECK_SYSCALL, { slotId: 0n, epoch: 1n, caps: 0x05n, memPages: 16n }).rc === 2n, "check #1 rem=2");
    assert(invoke(OP.CHECK_SYSCALL, { slotId: 0n, epoch: 1n, caps: 0x08n, memPages: 16n }).rc === ERR.ACCESS_DENIED, "cap denied");
    assert(invoke(OP.CHECK_SYSCALL, { slotId: 0n, epoch: 1n, caps: 0x01n, memPages: 33n }).rc === ERR.ACCESS_DENIED, "mem limit denied");
    assert(invoke(OP.CHECK_SYSCALL, { slotId: 0n, epoch: 1n, caps: 0x07n, memPages: 32n }).rc === 1n, "check #2 rem=1");
    assert(invoke(OP.CHECK_SYSCALL, { slotId: 0n, epoch: 1n, caps: 0x01n, memPages: 0n }).rc === 0n, "check #3 rem=0");
    assert(invoke(OP.CHECK_SYSCALL, { slotId: 0n, epoch: 1n, caps: 0x01n, memPages: 0n }).rc === ERR.QUOTA_EXHAUSTED, "quota exhausted");

    // 1d. KILL_SANDBOX revokes slot + increments epoch -> stale handle rejected!
    const k0 = invoke(OP.KILL_SANDBOX, { slotId: 0n });
    assert(k0.rc === 0n && k0.outEpoch === 2n, "kill slot 0 bumps epoch to 2");
    assert(invoke(OP.CHECK_SYSCALL, { slotId: 0n, epoch: 1n, caps: 0x01n, memPages: 1n }).rc === ERR.ACCESS_DENIED, "stale epoch 1 rejected");
    counters.stale_epoch_rejections++;
    assert(invoke(OP.CHECK_SYSCALL, { slotId: 0n, epoch: 2n, caps: 0x01n, memPages: 1n }).rc === ERR.ACCESS_DENIED, "killed slot rejected even with epoch 2");

    // Re-spawn slot 0 -> epoch=3, old epoch 1 still rejected!
    const s0b = invoke(OP.SPAWN_SANDBOX, { caps: 0x1Fn, memPages: 64n, stepQuota: 2n });
    assert(s0b.rc === 0n && s0b.outEpoch === 3n, "re-spawn slot 0 bumps epoch to 3");
    assert(invoke(OP.CHECK_SYSCALL, { slotId: 0n, epoch: 1n, caps: 0x01n, memPages: 1n }).rc === ERR.ACCESS_DENIED, "stale epoch 1 rejected after respawn");
    counters.stale_epoch_rejections++;
    assert(invoke(OP.CHECK_SYSCALL, { slotId: 0n, epoch: 3n, caps: 0x1Fn, memPages: 64n }).rc === 1n, "fresh epoch 3 accepted");

    // 1e. Fill all 16 slots, 17th spawn fails closed with Err(-1)
    for (let i = 1; i < 16; i++) {
      const sp = invoke(OP.SPAWN_SANDBOX, { caps: 0x0Fn, memPages: 16n, stepQuota: 4n });
      assert(sp.rc === BigInt(i), `expected slot ${i}, got ${sp.rc}`);
    }
    assert(invoke(OP.SPAWN_SANDBOX, { caps: 0x01n, memPages: 1n, stepQuota: 1n }).rc === ERR.NO_SLOT_OR_BAD_CFG, "17th spawn rejected");

    // 1f. OOB slot_id & invalid ops (zero table mutation)
    assert(invoke(OP.CHECK_SYSCALL, { slotId: 16n, epoch: 1n, caps: 1n, memPages: 1n }).rc === ERR.ACCESS_DENIED, "oob check");
    assert(invoke(OP.KILL_SANDBOX, { slotId: 16n }).rc === ERR.ACCESS_DENIED, "oob kill");
    for (const badOp of [0n, 4n, 99n, -1n]) {
      assert(invoke(badOp, { slotId: 0n, epoch: 3n, caps: 1n, memPages: 1n }).rc === ERR.ACCESS_DENIED, `invalid op ${badOp}`);
    }
    verifyAll16SlotsMatchModel();

    // 2. Deterministic xorshift64* PRNG fuzzing up to 5,000 live Zen 5 PROT_NONE calls
    let seed = 0xD1B54A32D192ED03n;
    const nextRand = () => {
      seed ^= seed >> 12n;
      seed ^= (seed << 25n) & 0xFFFFFFFFFFFFFFFFn;
      seed ^= seed >> 27n;
      return (seed * 0x2545F4914F6CDD1Dn) & 0xFFFFFFFFFFFFFFFFn;
    };

    const staleHandles = [];
    const TARGET_CALLS = 5000;
    while (counters.total_calls < TARGET_CALLS) {
      if (counters.total_calls % 250 === 0) {
        flipTablePlacement();
      }
      const r = Number(nextRand() % 100n);
      if (r < 22) {
        // SPAWN_SANDBOX (valid + occasional invalid)
        const bad = Number(nextRand() % 9n) === 0;
        const caps = bad && (nextRand() & 1n) === 1n ? 0x20n | (nextRand() & 0x3Fn) : 0x07n | (nextRand() & 0x1Fn);
        const memPages = bad && (nextRand() & 2n) === 2n ? 65n + (nextRand() % 32n) : 4n + (nextRand() % 61n);
        const stepQuota = bad && (nextRand() & 4n) === 4n ? 0n : 1n + (nextRand() % 5n);
        invoke(OP.SPAWN_SANDBOX, { caps, memPages, stepQuota });
      } else if (r < 78) {
        // CHECK_SYSCALL (valid active slot, cap-deny, mem-deny, quota-exhausted, or stale epoch)
        if (staleHandles.length > 0 && Number(nextRand() % 8n) === 0) {
          const sh = staleHandles[Number(nextRand() % BigInt(staleHandles.length))];
          const res = invoke(OP.CHECK_SYSCALL, {
            slotId: sh.slotId,
            epoch: sh.epoch,
            caps: 0x01n,
            memPages: 1n,
          });
          assert(res.rc === ERR.ACCESS_DENIED, "stale handle must always fail closed");
          counters.stale_epoch_rejections++;
        } else {
          const slotId = Number(nextRand() % 18n);
          const s = slotId < 16 ? ref.slots[slotId] : null;
          const useCorrectEpoch = s && Number(nextRand() % 10n) < 8;
          const epoch = useCorrectEpoch ? s.epoch : (s ? s.epoch + 1n : 1n);
          const mode = Number(nextRand() % 10n);
          const caps = mode < 7 ? (nextRand() & 0x07n) : (nextRand() & 0x3Fn);
          const memPages = mode < 7 ? (nextRand() % 20n) : (nextRand() % 80n);
          invoke(OP.CHECK_SYSCALL, { slotId: BigInt(slotId), epoch, caps, memPages });
        }
      } else if (r < 93) {
        // KILL_SANDBOX + record old epoch as stale handle
        const slotId = Number(nextRand() % 17n);
        if (slotId < 16 && ref.slots[slotId].active === 1) {
          if (staleHandles.length < 64) {
            staleHandles.push({ slotId: BigInt(slotId), epoch: ref.slots[slotId].epoch });
          } else {
            staleHandles[Number(nextRand() % 64n)] = {
              slotId: BigInt(slotId),
              epoch: ref.slots[slotId].epoch,
            };
          }
        }
        invoke(OP.KILL_SANDBOX, { slotId: BigInt(slotId) });
      } else {
        // Invalid op fail-closed
        const badOp = 4n + (nextRand() % 25n);
        invoke(badOp, { slotId: nextRand() % 16n, epoch: 1n, caps: 1n, memPages: 1n });
      }

      if (counters.total_calls % 500 === 0) {
        verifyAll16SlotsMatchModel();
      }
    }

    verifyAll16SlotsMatchModel();
  } finally {
    kernelLib.close();
    libc.symbols.munmap(tableGuard.base, BigInt(3 * PAGE));
    libc.symbols.munmap(ioGuard.base, BigInt(3 * PAGE));
    libc.close();
  }

  const elapsedMs = performance.now() - t0;
  const nsPerCall = Math.round((elapsedMs * 1e6) / counters.total_calls);

  return {
    ...counters,
    elapsed_ms: Math.round(elapsedMs * 100) / 100,
    ns_per_call: nsPerCall,
    guard_pages_active: true,
    big_endian_sbox_audit_verified: true,
  };
}

/* =========================================================================
 * Main End-to-End Verification Gate
 * ========================================================================= */

function runAllStages() {
  const NOBLE_CORE = resolveBin("noble-core", "NOBLE_CORE_BIN", true);
  const NOBLE_LOWER = resolveBin("noble-lower", "NOBLE_LOWER_BIN", false);
  const NOBLE_PCC = resolveBin("noble-pcc", "NOBLE_PCC_BIN", false);

  console.log("=== [Stage 1/4] Rust `noble-core` Compilation, Determinism & Fail-Closed Diagnostics ===");
  const nssaPath1 = path.join(WORK_DIR, "sandbox_policy_run1.nssa");
  const nssaPath2 = path.join(WORK_DIR, "sandbox_policy_run2.nssa");

  const comp1 = runJsonCmd(NOBLE_CORE, ["compile", NCORE_PATH, "--out-nssa", nssaPath1]);
  assert(comp1.status === 0, `noble-core run 1 failed:\n${comp1.stderr}\n${comp1.stdout}`);
  const comp2 = runJsonCmd(NOBLE_CORE, ["compile", NCORE_PATH, "--out-nssa", nssaPath2]);
  assert(comp2.status === 0, `noble-core run 2 failed:\n${comp2.stderr}\n${comp2.stdout}`);

  const nssa1 = fs.readFileSync(nssaPath1, "utf8");
  const nssa2 = fs.readFileSync(nssaPath2, "utf8");
  assert(nssa1 === nssa2, "Non-deterministic .nssa emission across 2 runs!");
  assert(comp1.json && comp1.json.validated_by_noble_ssa === true, "validated_by_noble_ssa must be true!");
  assert(comp1.json.core_blake3 === comp2.json.core_blake3, "core_blake3 mismatch across 2 runs!");
  assert(comp1.json.core_alpha_blake3 === comp2.json.core_alpha_blake3, "core_alpha_blake3 mismatch across 2 runs!");
  assert(comp1.json.nssa_blake3 === comp2.json.nssa_blake3, "nssa_blake3 mismatch across 2 runs!");
  assert(comp1.json.structs.SandboxSlot.size === 32, "SandboxSlot must be 32 B");
  assert(comp1.json.structs.SandboxTable.size === 544, "SandboxTable must be 544 B");
  assert(comp1.json.structs.SandboxReq.size === 64, "SandboxReq must be 64 B");

  // CLI Fail-Closed Negative Controls
  const negCases = [
    ["E_NCORE_NON_POD", "struct Bad { p: *u64 }\nfn f(%x: i64) -> i64 { return %x; }"],
    ["E_NCORE_UNBOUNDED_LOOP", "fn f(%x: i64) -> i64 { while (1) { } return %x; }"],
    [
      "E_NCORE_OOB_ARENA",
      "struct S { v: u64 }\nstruct T { a: Arena<S, 4> }\n@pre readable_const %t 32\nfn f(buf %t: T) -> i64 { return %t.a[4].v; }",
    ],
    ["E_NCORE_UNKNOWN_IDENT", "fn f(%x: i64) -> i64 { return ghost_var; }"],
    ["E_NCORE_PARSE", "fn f(%x: i64) -> Result<i64, i64> { return Ok(-1); }"],
  ];
  const negativeControls = {};
  for (const [expectedCode, src] of negCases) {
    const tmpNeg = path.join(WORK_DIR, `neg_${expectedCode}.ncore`);
    fs.writeFileSync(tmpNeg, src, "utf8");
    const r = runJsonCmd(NOBLE_CORE, ["compile", tmpNeg]);
    assert(r.status !== 0, `Expected failure for ${expectedCode}`);
    assert(
      r.json && r.json.error_code === expectedCode,
      `Expected ${expectedCode}, got stderr=${r.stderr} stdout=${r.stdout}`
    );
    negativeControls[expectedCode] = "rejected_fail_closed";
  }

  console.log(
    `  PASS: ${comp1.json.fn_name} compiled in ${comp1.elapsedMs} ms ` +
      `(validated_by_noble_ssa=true, stmt_count=${comp1.json.stmt_count}, deterministic=true, ` +
      `core_blake3=${comp1.json.core_blake3.slice(0, 16)}..., nssa_blake3=${comp1.json.nssa_blake3.slice(0, 16)}...)`
  );

  console.log("=== [Stage 2/4] StoreWorld .nssa -> Pure x86-64 ELF64 (0 Clang/LLVM) ===");
  const elfPath = path.join(WORK_DIR, "sandbox_policy.so");
  const witnessPath = path.join(WORK_DIR, "sandbox_policy.witness.json");
  const lowerJsonPath = path.join(WORK_DIR, "sandbox_policy.lower.json");
  const lowerRes = runJsonCmd(NOBLE_LOWER, [
    "compile-store-world",
    "--ssa", nssaPath1,
    "--out-elf", elfPath,
    "--out-witness", witnessPath,
    "--out-json", lowerJsonPath,
  ]);
  assert(lowerRes.status === 0, `noble-lower failed (rc=${lowerRes.status}): ${lowerRes.stderr}\n${lowerRes.stdout}`);
  const lowerJson = JSON.parse(fs.readFileSync(lowerJsonPath, "utf8"));
  assert(lowerJson.status === "ok", `Unexpected lower status: ${lowerJson.status}`);
  const textLen = lowerJson.artifact.linked_text_len;
  assert(textLen > 0 && textLen <= 4096, `Expected .text <= 4096 B (single 4 KiB page), got ${textLen} B`);
  console.log(
    `  PASS: x86-64 ELF64 emitted in ${lowerRes.elapsedMs} ms (.text=${textLen} B <= 4096 B, ` +
      `frame=${lowerJson.artifact.frame_bytes} B, static_stack=${lowerJson.artifact.static_stack_bound_bytes} B, ` +
      `linked_text_blake3=${lowerJson.artifact.linked_text_blake3.slice(0, 16)}...)`
  );

  console.log("=== [Stage 3/4] Dual-Kernel PCC Proof (Lean 4.35 + nanoda_bin 8 MiB + leanchecker-paranoid) ===");
  const pccRes = runJsonCmd(NOBLE_PCC, [
    "verify-store-world-pcc",
    "--ssa", nssaPath1,
    "--elf", elfPath,
    "--witness", witnessPath,
    "--proof-dir", PROOF_DIR,
    "--olean-dir", OLEAN_DIR,
    "--independent-kernel",
  ]);
  assert(pccRes.status === 0, `noble-pcc failed (rc=${pccRes.status}): ${pccRes.stderr}\n${pccRes.stdout}`);
  const pcc = pccRes.json;
  assert(pcc && pcc.verified === true && pcc.status === "verified", `PCC did not verify: ${pccRes.stdout}`);
  const axioms = Array.isArray(pcc.axioms) ? pcc.axioms : [];
  for (const ax of axioms) {
    assert(ALLOWED_AXIOMS.has(ax), `Forbidden axiom in PCC theorem: ${ax}`);
  }
  const ind = pcc.independent_kernel_recheck;
  assert(ind && ind.nanoda_passed === true, "nanoda_bin did not pass!");
  assert(ind.nanoda_stack_size_bytes === 8388608, "nanoda_bin stack must be strict 8 MiB (8388608 B)!");
  assert(ind.leanchecker_paranoid_passed === true, "leanchecker-paranoid --fresh did not pass!");
  assert(pcc.entry_pre_nonvacuous_verified === true, "entry_pre_nonvacuous_verified must be true!");
  assert(pcc.inclusive_resource_verified === true, "inclusive_resource_verified must be true!");

  console.log(
    `  PASS: Lean 4.35 (${pcc.lean_ms} ms, axioms=[${axioms.join(", ")}]) + ` +
      `nanoda_bin (${ind.nanoda_ms} ms, ${ind.nanoda_declarations_checked} decls, 8 MiB stack) + ` +
      `leanchecker-paranoid --fresh (${ind.leanchecker_paranoid_ms} ms) — total ${pccRes.elapsedMs} ms`
  );

  // 1-Bit ELF Tamper Negative Control
  console.log("  Running 1-bit ELF tamper negative control...");
  const elfBytes = new Uint8Array(fs.readFileSync(elfPath));
  const textNeedle = hexToBytes(lowerJson.diagnostic_linked_text_hex.slice(0, 64));
  const textOffInElf = findSubarray(elfBytes, textNeedle);
  assert(textOffInElf >= 0, "Could not locate proved .text inside ELF for 1-bit tamper test");
  const tamperBytes = new Uint8Array(elfBytes);
  const flipPos = textOffInElf + Math.floor(textLen / 2);
  tamperBytes[flipPos] ^= 0x01;
  const tamperElfPath = path.join(WORK_DIR, "sandbox_policy.tampered.so");
  fs.writeFileSync(tamperElfPath, tamperBytes);

  const pinnedOleanSpec = Object.entries(pcc.authenticated_base_olean_pins || {})
    .sort(([a], [b]) => a.localeCompare(b))
    .map(([mod, hex]) => `${mod}=${hex}`)
    .join(",");
  assert(pinnedOleanSpec.length > 0, "Missing authenticated_base_olean_pins from cold PCC run");

  const tamperRes = runJsonCmd(NOBLE_PCC, [
    "verify-store-world-pcc",
    "--ssa", nssaPath1,
    "--elf", tamperElfPath,
    "--witness", witnessPath,
    "--proof-dir", PROOF_DIR,
    "--olean-dir", OLEAN_DIR,
    "--require-pinned-oleans",
    "--expected-olean-blake3", pinnedOleanSpec,
  ]);
  assert(tamperRes.status !== 0, "Tampered ELF MUST fail closed!");
  assert(
    tamperRes.json && tamperRes.json.verified === false && tamperRes.json.error_code === "E_PCC_SW_BYTES_MISMATCH",
    `Expected E_PCC_SW_BYTES_MISMATCH on 1-bit tamper, got: ${tamperRes.stdout}`
  );
  console.log(`  PASS: 1-bit ELF tamper at byte offset ${flipPos} rejected fail-closed with ${tamperRes.json.error_code}!`);

  console.log("=== [Stage 4/4] Live AMD Zen 5 bun:ffi Execution with PROT_NONE Guard Pages (5,000 calls) ===");
  const zen5 = runZen5ProtNoneFuzz(elfPath);
  assert(zen5.total_calls === 5000, `Expected 5,000 live calls, got ${zen5.total_calls}`);
  assert(zen5.mismatches === 0, `Expected 0 mismatches, got ${zen5.mismatches}`);
  console.log(
    `  PASS: ${zen5.total_calls} live Zen 5 PROT_NONE calls ` +
      `(${zen5.hi_flush_calls} hi-flush, ${zen5.lo_flush_calls} lo-flush; ` +
      `spawn_ok=${zen5.spawn_ok}, spawn_err=${zen5.spawn_err}, allow=${zen5.check_allow}, ` +
      `deny=${zen5.check_cap_or_mem_or_epoch_deny}, quota_exhausted=${zen5.check_quota_exhausted}, ` +
      `kill_ok=${zen5.kill_ok}, stale_epoch=${zen5.stale_epoch_rejections}, invalid_op=${zen5.invalid_op_rejected}; ` +
      `0 mismatches, 0 SIGSEGV, ${zen5.ns_per_call} ns/call)`
  );

  // Build receipt with ZERO host-local paths (/home/, /Users/, /tmp/)!
  const receipt = {
    schema_version: "r3-noble-core-rust-receipt/v1",
    generated_at_utc: new Date().toISOString(),
    verification_tier: "T1_NATIVE_BYTES",
    pipeline:
      "Rust crates/noble-core (sandbox_policy.ncore) -> noble-ssa validated StoreWorld .nssa -> x86-64 ELF64 (.so, 0 Clang/LLVM) -> Lean 4.35 + nanoda_bin (8 MiB) + leanchecker-paranoid --fresh",
    source_files: {
      crate: "crates/noble-core",
      example: "crates/noble-core/examples/sandbox_policy.ncore",
      verifier: "verification/gpu-lower/milestone-r3-noble-core-rust.mjs",
    },
    toolchain: {
      compiler_crate: "crates/noble-core (#![forbid(unsafe_code)], zero new external deps)",
      lean_version: "4.35.0",
      independent_kernels: ["nanoda_bin (strict 8 MiB stack)", "leanchecker-paranoid --fresh"],
      clang_used: false,
      llvm_used: false,
    },
    stage1_rust_noble_core: {
      fn_name: comp1.json.fn_name,
      validated_by_noble_ssa: comp1.json.validated_by_noble_ssa,
      deterministic_across_2_runs: true,
      core_blake3: comp1.json.core_blake3,
      core_alpha_blake3: comp1.json.core_alpha_blake3,
      nssa_blake3: comp1.json.nssa_blake3,
      ssa_canonical_blake3: comp1.json.ssa_canonical_blake3,
      stmt_count: comp1.json.stmt_count,
      hoisted_consts: comp1.json.hoisted_consts,
      line_count: comp1.json.line_count,
      compile_ms: comp1.elapsedMs,
      packed_structs: comp1.json.structs,
      enums: comp1.json.enums,
      negative_controls: negativeControls,
    },
    stage2_storeworld_elf64: {
      fn_name: lowerJson.artifact.fn_name,
      linked_text_bytes: textLen,
      fits_single_4kib_page: textLen <= 4096,
      frame_bytes: lowerJson.artifact.frame_bytes,
      static_stack_bound_bytes: lowerJson.artifact.static_stack_bound_bytes,
      num_slots: lowerJson.artifact.num_slots,
      stmt_count: lowerJson.artifact.stmt_count,
      ssa_blake3: lowerJson.artifact.ssa_blake3,
      linked_text_blake3: lowerJson.artifact.linked_text_blake3,
      raw_linked_text_blake3: lowerJson.artifact.raw_linked_text_blake3,
      elf_blake3: blake3Hex(elfBytes),
      lower_ms: lowerRes.elapsedMs,
    },
    stage3_dual_kernel_pcc: {
      verified: pcc.verified,
      trust_model: pcc.trust_model,
      entry_pre_nonvacuous_verified: pcc.entry_pre_nonvacuous_verified,
      inclusive_resource_verified: pcc.inclusive_resource_verified,
      stmt_blake3: pcc.stmt_blake3,
      semantics_blake3: pcc.semantics_blake3,
      axioms,
      sorry_count: 0,
      lean_ms: pcc.lean_ms,
      leanexport_ms: ind.leanexport_ms,
      leanexport_blake3: ind.export_blake3,
      nanoda_passed: ind.nanoda_passed,
      nanoda_ms: ind.nanoda_ms,
      nanoda_declarations_checked: ind.nanoda_declarations_checked,
      nanoda_stack_size_bytes: ind.nanoda_stack_size_bytes,
      leanchecker_paranoid_passed: ind.leanchecker_paranoid_passed,
      leanchecker_paranoid_ms: ind.leanchecker_paranoid_ms,
      exported_theorem_roots: ind.exported_theorem_roots,
      total_pcc_ms: pccRes.elapsedMs,
      tamper_negative_control: {
        bit_flipped_elf_offset: flipPos,
        rejected_fail_closed: true,
        error_code: tamperRes.json.error_code,
      },
    },
    stage4_zen5_prot_none_silicon: zen5,
  };

  const receiptJson = JSON.stringify(receipt, null, 2) + "\n";
  assert(
    !receiptJson.includes("/home/") && !receiptJson.includes("/Users/") && !receiptJson.includes("/tmp/"),
    "Host-local absolute path leaked into receipt JSON!"
  );

  fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
  fs.writeFileSync(RECEIPT_PATH, receiptJson, "utf8");
  console.log(
    "=== ALL 4 STAGES PASSED 100%! Receipt written to verification/gpu-lower/receipts/r3-noble-core-rust-receipt.json ==="
  );
}

function main() {
  fs.rmSync(WORK_DIR, { recursive: true, force: true });
  fs.rmSync(OLEAN_DIR, { recursive: true, force: true });
  fs.mkdirSync(WORK_DIR, { recursive: true });
  fs.mkdirSync(OLEAN_DIR, { recursive: true });

  try {
    runAllStages();
  } finally {
    if (!process.env.KEEP_TMP) {
      fs.rmSync(WORK_DIR, { recursive: true, force: true });
      fs.rmSync(OLEAN_DIR, { recursive: true, force: true });
    }
  }
}

main();
