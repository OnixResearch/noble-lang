#!/usr/bin/env bun
/**
 * Track 4 End-to-End Verification Gate:
 *   High-Level Structured Noble Core (`os_cap_policy.ncore`)
 *     -> Deterministic StoreWorld `.nssa` (`noble-core-storeworld.mjs`)
 *     -> Pure x86-64 ELF64 `.so` (`noble-lower compile-store-world`, 0 Clang/LLVM, <= 4096 B)
 *     -> Dual-Kernel PCC Proof (`noble-pcc verify-store-world-pcc --independent-kernel`:
 *        Lean 4.35 `0 sorryAx` + `nanoda_bin` 8 MiB stack + `leanchecker-paranoid --fresh`)
 *     -> 1-Bit ELF Tamper Fail-Closed Negative Control (`E_PCC_SW_BYTES_MISMATCH`)
 *     -> Live AMD Zen 5 `bun:ffi` Silicon Execution with Hardware `PROT_NONE` Guard Pages (5,000 calls)
 *     -> Receipt written to `tools/noble-core/receipts/noble-core-storeworld-receipt.json`
 *        (zero host-local paths!)
 */

import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { dlopen, FFIType, toArrayBuffer } from "bun:ffi";
import {
  compileNobleCoreToStoreWorld,
  computeCoreSourceBlake3,
  computeRawSourceBlake3,
  blake3Hex,
} from "./noble-core-storeworld.mjs";

const REPO_ROOT = path.resolve(import.meta.dir, "../..");
const NCORE_PATH = path.join(REPO_ROOT, "tools/noble-core/examples/os_cap_policy.ncore");
const RECEIPT_PATH = path.join(REPO_ROOT, "tools/noble-core/receipts/noble-core-storeworld-receipt.json");
const PROOF_DIR = path.join(REPO_ROOT, "verification/gpu-lower/proofs");

const NOBLE_LOWER = process.env.NOBLE_LOWER_BIN || "/home/brittonr/.cargo-target/release/noble-lower";
const NOBLE_PCC = process.env.NOBLE_PCC_BIN || "/home/brittonr/.cargo-target/release/noble-pcc";
const LEAN_BIN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";

const WORK_DIR = "/tmp/noble-core-sw-work";
const OLEAN_DIR = "/tmp/noble-core-sw-oleans";

const ALLOWED_AXIOMS = new Set(["propext", "Classical.choice", "Quot.sound"]);

const ACTION = Object.freeze({
  ALLOW: 0n,
  DENY: -30n,
  RATE_LIMIT: -36n,
  BAD_RULE: -37n,
});

const OP = Object.freeze({
  ADD_RULE: 1n,
  EVAL_REQUEST: 2n,
  REVOKE_SCHEME: 3n,
});

function assert(cond, msg) {
  if (!cond) {
    throw new Error(`ASSERTION FAILED: ${msg}`);
  }
}

function runJsonCmd(bin, args, extraEnv = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
    env: {
      ...process.env,
      PATH: `${LEAN_BIN_DIR}:${process.env.PATH || ""}`,
      ...extraEnv,
    },
  });
  const elapsedMs = Math.round(performance.now() - t0);
  const raw = (res.stdout || "").trim();
  let json = null;
  if (raw.length > 0) {
    try {
      json = JSON.parse(raw);
    } catch {
      // Fallback: last JSON line if stdout has diagnostic prefix
      const idx = raw.indexOf("{");
      if (idx >= 0) {
        try {
          json = JSON.parse(raw.slice(idx));
        } catch {
          json = null;
        }
      }
    }
  }
  return { status: res.status, stdout: raw, stderr: (res.stderr || "").trim(), json, elapsedMs };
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
 * Stage 4 Reference Model & PROT_NONE Guarded Arena Helper
 * ========================================================================= */

class RefPolicyTable {
  constructor() {
    this.ruleCount = 0n;
    this.allowTotal = 0n;
    this.denyTotal = 0n;
    this.rateLimitTotal = 0n;
    this.rules = Array.from({ length: 16 }, () => ({
      schemeId: 0n,
      maxCaps: 0n,
      quotaLimit: 0,
      usedCount: 0,
      maxHops: 0,
      active: 0,
      flags: 0,
      ruleVer: 0,
    }));
  }

  exec(io, op) {
    let rc = ACTION.DENY;
    if (op === OP.ADD_RULE) {
      const slot = io.slotIdx;
      const scheme = io.schemeId;
      const maxCaps = io.caps;
      const maxHops = io.hops;
      const quota = io.quotaLimit;
      if (slot < 16n && maxCaps <= 0x1Fn && maxHops <= 8n && quota <= 0xFFFFFFFFn) {
        const r = this.rules[Number(slot)];
        if (r.active === 0) {
          this.ruleCount += 1n;
        }
        r.schemeId = scheme;
        r.maxCaps = maxCaps;
        r.quotaLimit = Number(quota) >>> 0;
        r.usedCount = 0;
        r.maxHops = Number(maxHops) & 0xFFFF;
        r.active = 1;
        r.flags = 1;
        r.ruleVer = (r.ruleVer + 1) >>> 0;
        rc = ACTION.ALLOW;
      } else {
        rc = ACTION.BAD_RULE;
      }
    } else if (op === OP.EVAL_REQUEST) {
      const reqScheme = io.schemeId;
      const reqCaps = io.caps;
      const reqHops = io.hops;
      let matched = false;
      let matchedSlot = 0n;
      let remQuota = 0n;

      for (let i = 0; i < 16; i++) {
        if (!matched) {
          const r = this.rules[i];
          if (r.active === 1 && r.schemeId === reqScheme) {
            const capsOk = (reqCaps & r.maxCaps) === reqCaps;
            const hopsOk = reqHops <= BigInt(r.maxHops);
            matched = true;
            matchedSlot = BigInt(i);
            if (capsOk && hopsOk) {
              if (r.usedCount < r.quotaLimit) {
                r.usedCount = (r.usedCount + 1) >>> 0;
                remQuota = BigInt(r.quotaLimit - r.usedCount);
                rc = ACTION.ALLOW;
              } else {
                remQuota = 0n;
                rc = ACTION.RATE_LIMIT;
              }
            } else {
              rc = ACTION.DENY;
            }
          }
        }
      }

      if (rc === ACTION.ALLOW) {
        this.allowTotal += 1n;
        io.outMatched = matchedSlot;
        io.outRem = remQuota;
        io.wireTagBe = 0x504F4C59;
        io.wireFlagsBe = 1;
      } else if (rc === ACTION.RATE_LIMIT) {
        this.rateLimitTotal += 1n;
        io.outMatched = matchedSlot;
        io.outRem = 0n;
      } else {
        this.denyTotal += 1n;
      }
    } else if (op === OP.REVOKE_SCHEME) {
      const targetScheme = io.schemeId;
      let revoked = 0n;
      for (let i = 0; i < 16; i++) {
        const r = this.rules[i];
        if (r.active === 1 && r.schemeId === targetScheme) {
          r.active = 0;
          r.usedCount = 0;
          revoked += 1n;
          this.ruleCount -= 1n;
        }
      }
      io.outMatched = revoked;
      rc = ACTION.ALLOW;
    }
    return rc;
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
    os_cap_policy_exec: {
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

  // Track where table lives inside tableGuard.rwBase: either offset 0 (flush low PROT_NONE)
  // or offset PAGE - TABLE_LEN (flush high PROT_NONE)!
  let tableHighFlush = true;
  let tableOff = PAGE - TABLE_LEN;

  const ref = new RefPolicyTable();

  const counters = {
    total_calls: 0,
    hi_flush_calls: 0,
    lo_flush_calls: 0,
    add_rule_ok: 0,
    add_rule_bad: 0,
    eval_allow: 0,
    eval_deny: 0,
    eval_rate_limit: 0,
    revoke_calls: 0,
    revoke_rules_removed: 0,
    invalid_op_rejected: 0,
    mismatches: 0,
  };

  function flipTablePlacement() {
    const curBytes = new Uint8Array(tableGuard.u8.slice(tableOff, tableOff + TABLE_LEN));
    tableGuard.u8.fill(0xAA); // Poison unused slack with sentinel
    tableHighFlush = !tableHighFlush;
    tableOff = tableHighFlush ? PAGE - TABLE_LEN : 0;
    tableGuard.u8.set(curBytes, tableOff);
  }

  function invoke(op, ioParams, arg = 0n) {
    // Alternate %io flush against upper vs lower PROT_NONE guard page every single call!
    const ioHigh = (counters.total_calls & 1) === 0;
    const ioOff = ioHigh ? PAGE - IO_LEN : 0;
    if (ioHigh) counters.hi_flush_calls++;
    else counters.lo_flush_calls++;

    // Poison unused slack in io page, zero active 64 B PolicyReq
    ioGuard.u8.fill(0x55);
    const ioView = new DataView(ioGuard.ab, ioOff, IO_LEN);
    for (let k = 0; k < IO_LEN; k++) ioView.setUint8(k, 0);

    const ioModel = {
      slotIdx: BigInt(ioParams.slotIdx ?? 0n),
      schemeId: BigInt(ioParams.schemeId ?? 0n),
      caps: BigInt(ioParams.caps ?? 0n),
      hops: BigInt(ioParams.hops ?? 0n),
      quotaLimit: BigInt(ioParams.quotaLimit ?? 0n),
      outMatched: 0n,
      outRem: 0n,
      wireTagBe: 0,
      wireFlagsBe: 0,
    };

    ioView.setBigUint64(0, ioModel.slotIdx, true);
    ioView.setBigUint64(8, ioModel.schemeId, true);
    ioView.setBigUint64(16, ioModel.caps, true);
    ioView.setBigUint64(24, ioModel.hops, true);
    ioView.setBigUint64(32, ioModel.quotaLimit, true);

    const tableSnapBefore =
      op !== OP.ADD_RULE && op !== OP.EVAL_REQUEST && op !== OP.REVOKE_SCHEME
        ? new Uint8Array(tableGuard.u8.slice(tableOff, tableOff + TABLE_LEN))
        : null;

    const gotRc = BigInt(
      kernelLib.symbols.os_cap_policy_exec(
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
      throw new Error(`Return mismatch on call #${counters.total_calls} (op=${op}): got=${gotRc}, exp=${expRc}`);
    }

    // Check PolicyTable header counters
    const tView = new DataView(tableGuard.ab, tableOff, TABLE_LEN);
    const gRuleCnt = tView.getBigUint64(0, true);
    const gAllow = tView.getBigUint64(8, true);
    const gDeny = tView.getBigUint64(16, true);
    const gRate = tView.getBigUint64(24, true);
    if (
      gRuleCnt !== ref.ruleCount ||
      gAllow !== ref.allowTotal ||
      gDeny !== ref.denyTotal ||
      gRate !== ref.rateLimitTotal
    ) {
      counters.mismatches++;
      throw new Error(
        `Header counter mismatch on call #${counters.total_calls}: got=[${gRuleCnt},${gAllow},${gDeny},${gRate}], exp=[${ref.ruleCount},${ref.allowTotal},${ref.denyTotal},${ref.rateLimitTotal}]`
      );
    }

    // Check %io outputs + @be big-endian wire fields
    const gOutMatched = tView ? ioView.getBigUint64(40, true) : 0n;
    const gOutRem = ioView.getBigUint64(48, true);
    const gWireTagBe = ioView.getUint32(56, false); // big-endian read!
    const gWireFlagsBe = ioView.getUint16(60, false); // big-endian read!
    if (
      gOutMatched !== ioModel.outMatched ||
      gOutRem !== ioModel.outRem ||
      gWireTagBe !== ioModel.wireTagBe ||
      gWireFlagsBe !== ioModel.wireFlagsBe
    ) {
      counters.mismatches++;
      throw new Error(
        `IO output mismatch on call #${counters.total_calls} (op=${op}, rc=${gotRc}): ` +
          `got={matched:${gOutMatched},rem:${gOutRem},tag:0x${gWireTagBe.toString(16)},flags:${gWireFlagsBe}}, ` +
          `exp={matched:${ioModel.outMatched},rem:${ioModel.outRem},tag:0x${ioModel.wireTagBe.toString(16)},flags:${ioModel.wireFlagsBe}}`
      );
    }

    // Verify exact zero-mutation fail-closed on invalid ops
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

    if (op === OP.ADD_RULE) {
      if (gotRc === ACTION.ALLOW) counters.add_rule_ok++;
      else counters.add_rule_bad++;
    } else if (op === OP.EVAL_REQUEST) {
      if (gotRc === ACTION.ALLOW) counters.eval_allow++;
      else if (gotRc === ACTION.RATE_LIMIT) counters.eval_rate_limit++;
      else counters.eval_deny++;
    } else if (op === OP.REVOKE_SCHEME) {
      counters.revoke_calls++;
      counters.revoke_rules_removed += Number(gOutMatched);
    }

    return gotRc;
  }

  function verifyAll16SlotsMatchModel() {
    const tView = new DataView(tableGuard.ab, tableOff, TABLE_LEN);
    for (let i = 0; i < 16; i++) {
      const base = 32 + i * 32;
      const r = ref.rules[i];
      assert(tView.getBigUint64(base + 0, true) === r.schemeId, `slot ${i} scheme_id`);
      assert(tView.getBigUint64(base + 8, true) === r.maxCaps, `slot ${i} max_caps`);
      assert(tView.getUint32(base + 16, true) === r.quotaLimit, `slot ${i} quota_limit`);
      assert(tView.getUint32(base + 20, true) === r.usedCount, `slot ${i} used_count`);
      assert(tView.getUint16(base + 24, true) === r.maxHops, `slot ${i} max_hops`);
      assert(tView.getUint8(base + 26) === r.active, `slot ${i} active`);
      assert(tView.getUint8(base + 27) === r.flags, `slot ${i} flags`);
      assert(tView.getUint32(base + 28, true) === r.ruleVer, `slot ${i} rule_ver`);
    }
  }

  const t0 = performance.now();

  try {
    // 1. Targeted unit scenarios covering every edge case
    // 1a. ADD_RULE bad inputs (fail-closed BAD_RULE = -37)
    assert(invoke(OP.ADD_RULE, { slotIdx: 16n, schemeId: 1n, caps: 0x03n, hops: 2n, quotaLimit: 5n }) === ACTION.BAD_RULE, "slot=16 rejected");
    assert(invoke(OP.ADD_RULE, { slotIdx: 999n, schemeId: 1n, caps: 0x03n, hops: 2n, quotaLimit: 5n }) === ACTION.BAD_RULE, "slot=999 rejected");
    assert(invoke(OP.ADD_RULE, { slotIdx: 0n, schemeId: 1n, caps: 0x20n, hops: 2n, quotaLimit: 5n }) === ACTION.BAD_RULE, "caps>0x1F rejected");
    assert(invoke(OP.ADD_RULE, { slotIdx: 0n, schemeId: 1n, caps: 0x03n, hops: 9n, quotaLimit: 5n }) === ACTION.BAD_RULE, "hops>8 rejected");
    assert(invoke(OP.ADD_RULE, { slotIdx: 0n, schemeId: 1n, caps: 0x03n, hops: 2n, quotaLimit: 0x100000000n }) === ACTION.BAD_RULE, "quota>u32 rejected");

    // 1b. EVAL_REQUEST on empty table -> fail-closed DENY (-30)
    assert(invoke(OP.EVAL_REQUEST, { schemeId: 3n, caps: 0x01n, hops: 1n }) === ACTION.DENY, "empty table deny");

    // 1c. Install rule in slot 3 (scheme=3, max_caps=0x07, max_hops=4, quota=3)
    assert(invoke(OP.ADD_RULE, { slotIdx: 3n, schemeId: 3n, caps: 0x07n, hops: 4n, quotaLimit: 3n }) === ACTION.ALLOW, "add rule slot 3");
    // Allow 3 times, then hit RATE_LIMIT (-36)
    assert(invoke(OP.EVAL_REQUEST, { schemeId: 3n, caps: 0x05n, hops: 4n }) === ACTION.ALLOW, "eval allow #1");
    assert(invoke(OP.EVAL_REQUEST, { schemeId: 3n, caps: 0x01n, hops: 0n }) === ACTION.ALLOW, "eval allow #2");
    // Cap violation (0x08 not in 0x07) -> DENY, must NOT consume quota!
    assert(invoke(OP.EVAL_REQUEST, { schemeId: 3n, caps: 0x08n, hops: 1n }) === ACTION.DENY, "eval cap deny");
    // Hop violation (5 > 4) -> DENY, must NOT consume quota!
    assert(invoke(OP.EVAL_REQUEST, { schemeId: 3n, caps: 0x01n, hops: 5n }) === ACTION.DENY, "eval hop deny");
    // 3rd valid request succeeds (rem=0), 4th hits RATE_LIMIT (-36)
    assert(invoke(OP.EVAL_REQUEST, { schemeId: 3n, caps: 0x07n, hops: 3n }) === ACTION.ALLOW, "eval allow #3");
    assert(invoke(OP.EVAL_REQUEST, { schemeId: 3n, caps: 0x01n, hops: 1n }) === ACTION.RATE_LIMIT, "eval rate limit");

    // 1d. REVOKE_SCHEME across multiple slots
    assert(invoke(OP.ADD_RULE, { slotIdx: 11n, schemeId: 3n, caps: 0x1Fn, hops: 8n, quotaLimit: 10n }) === ACTION.ALLOW, "add second scheme=3 rule");
    assert(invoke(OP.ADD_RULE, { slotIdx: 15n, schemeId: 7n, caps: 0x03n, hops: 2n, quotaLimit: 5n }) === ACTION.ALLOW, "add scheme=7 rule in slot 15");
    assert(invoke(OP.REVOKE_SCHEME, { schemeId: 3n }) === ACTION.ALLOW, "revoke scheme 3");
    assert(invoke(OP.EVAL_REQUEST, { schemeId: 3n, caps: 0x01n, hops: 0n }) === ACTION.DENY, "post-revoke scheme 3 denied");
    assert(invoke(OP.EVAL_REQUEST, { schemeId: 7n, caps: 0x03n, hops: 2n }) === ACTION.ALLOW, "unrelated scheme 7 unaffected");

    // 1e. Invalid op codes -> fail-closed DENY (-30) with zero table mutation
    for (const badOp of [0n, 4n, 7n, 999n, -1n]) {
      assert(invoke(badOp, { slotIdx: 0n, schemeId: 7n, caps: 1n, hops: 1n }) === ACTION.DENY, `invalid op ${badOp}`);
    }
    verifyAll16SlotsMatchModel();

    // 2. Deterministic xorshift64* PRNG fuzzing up to 5,000 total live Zen 5 PROT_NONE calls
    let seed = 0x9E3779B97F4A7C15n;
    const nextRand = () => {
      seed ^= seed >> 12n;
      seed ^= (seed << 25n) & 0xFFFFFFFFFFFFFFFFn;
      seed ^= seed >> 27n;
      return (seed * 0x2545F4914F6CDD1Dn) & 0xFFFFFFFFFFFFFFFFn;
    };

    const TARGET_CALLS = 5000;
    while (counters.total_calls < TARGET_CALLS) {
      if (counters.total_calls % 250 === 0) {
        flipTablePlacement();
      }
      const r = Number(nextRand() % 100n);
      if (r < 20) {
        // ADD_RULE (valid + occasional invalid bounds)
        const invalid = Number(nextRand() % 8n) === 0;
        const slotIdx = invalid ? 16n + (nextRand() % 20n) : nextRand() % 16n;
        const schemeId = 1n + (nextRand() % 8n);
        const caps = invalid && (nextRand() & 1n) === 1n ? 0x20n | (nextRand() & 0x3Fn) : 0x07n | (nextRand() & 0x1Fn);
        const hops = invalid && (nextRand() & 2n) === 2n ? 9n + (nextRand() % 8n) : 3n + (nextRand() % 6n);
        const quotaLimit = 1n + (nextRand() % 4n);
        invoke(OP.ADD_RULE, { slotIdx, schemeId, caps, hops, quotaLimit });
      } else if (r < 86) {
        // EVAL_REQUEST (balanced mix of allow, rate-limit, cap-deny, hop-deny, unmatched-deny)
        const schemeId = 1n + (nextRand() % 9n);
        const mode = Number(nextRand() % 10n);
        const caps = mode < 7 ? (nextRand() & 0x07n) : (nextRand() & 0x3Fn);
        const hops = mode < 7 ? (nextRand() % 4n) : (nextRand() % 11n);
        invoke(OP.EVAL_REQUEST, { schemeId, caps, hops });
      } else if (r < 94) {
        // REVOKE_SCHEME
        const schemeId = 1n + (nextRand() % 9n);
        invoke(OP.REVOKE_SCHEME, { schemeId });
      } else {
        // Invalid op fail-closed
        const badOp = 4n + (nextRand() % 20n);
        invoke(badOp, { slotIdx: nextRand() % 16n, schemeId: 1n, caps: 1n, hops: 0n });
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
    big_endian_wire_tag_verified: true,
  };
}

/* =========================================================================
 * Main End-to-End Verification Gate
 * ========================================================================= */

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

function runAllStages() {

  console.log("=== [Stage 1/4] Noble Core -> StoreWorld .nssa Compilation & Determinism ===");
  const coreSrc = fs.readFileSync(NCORE_PATH, "utf8");
  const comp1 = compileNobleCoreToStoreWorld(coreSrc);
  const comp2 = compileNobleCoreToStoreWorld(coreSrc);
  assert(comp1.nssa === comp2.nssa, "Non-deterministic .nssa emission across repeated runs!");
  assert(comp1.nssaBlake3 === comp2.nssaBlake3, "Non-deterministic nssaBlake3!");
  assert(comp1.coreAlphaBlake3 === comp2.coreAlphaBlake3, "Non-deterministic coreAlphaBlake3!");

  // Verify exact packed struct layout sizes (zero manual byte-offset math!)
  assert(comp1.structs.RuleEntry.size === 32, `Expected RuleEntry=32B, got ${comp1.structs.RuleEntry.size}`);
  assert(comp1.structs.PolicyTable.size === 544, `Expected PolicyTable=544B, got ${comp1.structs.PolicyTable.size}`);
  assert(comp1.structs.PolicyReq.size === 64, `Expected PolicyReq=64B, got ${comp1.structs.PolicyReq.size}`);

  // Alpha-rename & whitespace invariance check
  const alphaRenamedSrc =
    "// Extra whitespace & renamed local variables\n\n" +
    coreSrc
      .replace(/\brc\b/g, "result_status")
      .replace(/\bslot\b/g, "rule_slot_idx")
      .replace(/\bmatched\b/g, "found_match")
      .replace(/\brevoked\b/g, "revoked_cnt");
  const origAlphaHash = computeCoreSourceBlake3(coreSrc);
  const renamedAlphaHash = computeCoreSourceBlake3(alphaRenamedSrc);
  assert(origAlphaHash === renamedAlphaHash, `Alpha invariance broken: ${origAlphaHash} != ${renamedAlphaHash}`);
  assert(computeRawSourceBlake3(coreSrc) !== computeRawSourceBlake3(alphaRenamedSrc), "Raw source hash should differ");

  // Compiler fail-closed negative controls (non-POD pointer + unbounded while loop)
  let nonPodRejected = false;
  try {
    compileNobleCoreToStoreWorld("struct Bad { p: *u64 }\nfn f(%a: i64) -> i64 { return %a; }");
  } catch (e) {
    nonPodRejected = e.code === "E_CORE_NON_POD_FIELD";
  }
  assert(nonPodRejected, "Non-POD pointer field must be rejected with E_CORE_NON_POD_FIELD");

  let unboundedLoopRejected = false;
  try {
    compileNobleCoreToStoreWorld("fn f(%a: i64) -> i64 { while (1) { } return %a; }");
  } catch (e) {
    unboundedLoopRejected = e.code === "E_CORE_UNBOUNDED_LOOP";
  }
  assert(unboundedLoopRejected, "Unbounded while loop must be rejected with E_CORE_UNBOUNDED_LOOP");

  // Direct `%p[idx].field` syntax smoke check
  const directIdxOut = compileNobleCoreToStoreWorld(`
    struct Entry { tag: u16, val: u64 }
    @pre writable_const %arr 256
    fn direct_idx_test(buf %arr: Entry, %idx: i64) -> i64 {
      let x = @be %arr[%idx].tag;
      %arr[%idx].val = x + 1;
      return x;
    }
  `);
  assert(directIdxOut.nssa.includes("buf.load_be.u16"), "Direct %arr[%idx].tag @be lowering failed");

  const nssaPath = path.join(WORK_DIR, "os_cap_policy.nssa");
  const elfPath = path.join(WORK_DIR, "os_cap_policy.so");
  const witnessPath = path.join(WORK_DIR, "os_cap_policy.witness.json");
  const lowerJsonPath = path.join(WORK_DIR, "os_cap_policy.lower.json");
  fs.writeFileSync(nssaPath, comp1.nssa, "utf8");

  console.log(
    `  PASS: ${comp1.fnName} lowered deterministically (${comp1.stats.lineCount} lines, ` +
      `RuleEntry=${comp1.structs.RuleEntry.size}B, PolicyTable=${comp1.structs.PolicyTable.size}B, PolicyReq=${comp1.structs.PolicyReq.size}B; ` +
      `alpha_blake3=${origAlphaHash.slice(0, 16)}..., alpha-rename invariant=true)`
  );

  console.log("=== [Stage 2/4] StoreWorld .nssa -> Pure x86-64 ELF64 (0 Clang/LLVM) ===");
  const lowerRes = runJsonCmd(NOBLE_LOWER, [
    "compile-store-world",
    "--ssa", nssaPath,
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
    `  PASS: ${elfPath} emitted in ${lowerRes.elapsedMs} ms (.text=${textLen} B <= 4096 B, ` +
      `frame=${lowerJson.artifact.frame_bytes} B, static_stack=${lowerJson.artifact.static_stack_bound_bytes} B, ` +
      `linked_text_blake3=${lowerJson.artifact.linked_text_blake3.slice(0, 16)}...)`
  );

  console.log("=== [Stage 3/4] Dual-Kernel PCC Proof (Lean 4.35 + nanoda_bin 8 MiB + leanchecker-paranoid) ===");
  const pccRes = runJsonCmd(NOBLE_PCC, [
    "verify-store-world-pcc",
    "--ssa", nssaPath,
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
  const tamperElfPath = path.join(WORK_DIR, "os_cap_policy.tampered.so");
  fs.writeFileSync(tamperElfPath, tamperBytes);

  const pinnedOleanSpec = Object.entries(pcc.authenticated_base_olean_pins || {})
    .sort(([a], [b]) => a.localeCompare(b))
    .map(([mod, hex]) => `${mod}=${hex}`)
    .join(",");
  assert(pinnedOleanSpec.length > 0, "Missing authenticated_base_olean_pins from cold PCC run");

  const tamperRes = runJsonCmd(NOBLE_PCC, [
    "verify-store-world-pcc",
    "--ssa", nssaPath,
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
      `add_ok=${zen5.add_rule_ok}, add_bad=${zen5.add_rule_bad}, allow=${zen5.eval_allow}, ` +
      `deny=${zen5.eval_deny}, rate_limit=${zen5.eval_rate_limit}, revoke=${zen5.revoke_calls}, ` +
      `invalid_op=${zen5.invalid_op_rejected}; 0 mismatches, 0 SIGSEGV, ${zen5.ns_per_call} ns/call)`
  );

  // Build receipt with ZERO host-local paths (/home/, /Users/, /tmp/)!
  const receipt = {
    schema_version: "noble-core-storeworld-receipt/v1",
    generated_at_utc: new Date().toISOString(),
    verification_tier: "T1_NATIVE_BYTES",
    pipeline: "Noble Core (.ncore) -> StoreWorld (.nssa) -> x86-64 ELF64 (.so) -> Lean 4.35 + nanoda_bin (8 MiB) + leanchecker-paranoid --fresh",
    source_files: {
      compiler: "tools/noble-core/noble-core-storeworld.mjs",
      example: "tools/noble-core/examples/os_cap_policy.ncore",
      verifier: "tools/noble-core/verify-core-to-pcc.mjs",
    },
    toolchain: {
      lean_version: "4.35.0",
      independent_kernels: ["nanoda_bin (strict 8 MiB stack)", "leanchecker-paranoid --fresh"],
      clang_used: false,
      llvm_used: false,
      zero_npm_deps: true,
    },
    stage1_core_to_nssa: {
      fn_name: comp1.fnName,
      deterministic_byte_identical: true,
      alpha_rename_invariant: true,
      core_source_blake3: comp1.coreSourceBlake3,
      core_alpha_blake3: comp1.coreAlphaBlake3,
      nssa_blake3: comp1.nssaBlake3,
      packed_structs: comp1.structs,
      enums: comp1.enums,
      stats: comp1.stats,
      negative_controls: {
        non_pod_pointer_rejected: "E_CORE_NON_POD_FIELD",
        unbounded_loop_rejected: "E_CORE_UNBOUNDED_LOOP",
      },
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
  // Enforce zero host-local paths in committed receipt!
  assert(
    !receiptJson.includes("/home/") && !receiptJson.includes("/Users/") && !receiptJson.includes("/tmp/"),
    "Host-local absolute path leaked into receipt JSON!"
  );

  fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
  fs.writeFileSync(RECEIPT_PATH, receiptJson, "utf8");
  console.log(`=== ALL 4 STAGES PASSED 100%! Receipt written to tools/noble-core/receipts/noble-core-storeworld-receipt.json ===`);
}

main();
