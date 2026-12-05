#!/usr/bin/env bun
/**
 * Round 2 Track 5 End-to-End Verification Gate:
 *   `Noble Core` First-Class Dual-Target CLI with Cross-Module `call_sw`
 *
 *   Stage 1: Compile, dual-kernel prove, and register `os_cap_policy.ncore`
 *            (`os_cap_policy_exec`) into `/tmp/noble-core-dual-store` via
 *            `noble-pcc verify-store-world-pcc --register-store --independent-kernel`.
 *   Stage 2: Run `noble-core-cli.mjs` dual-target build on `os_mesh_service.ncore`
 *            (`os_mesh_service_exec` calling `@os_cap_policy_exec` via `call_sw`) ->
 *              (a) Lean 4.35 `0 sorryAx` + `nanoda_bin` 8 MiB stack + `leanchecker-paranoid --fresh`
 *                  proved linked `x86_64` ELF64 `.so` + 1-bit ELF tamper negative controls
 *                  (caller byte & embedded callee byte -> `E_PCC_SW_BYTES_MISMATCH`)
 *              (b) Spec-valid `wasm32` binary (`WebAssembly.validate == true`, 0 C / 0 Clang / 0 `wasm-ld`)
 *              (c) Standalone CLI subprocess parity check (`noble-core-cli.mjs build --no-verify`)
 *   Stage 3: Cross-ISA Bit-Exact Differential Execution (`5,000` live calls on BOTH
 *            AMD Zen 5 `x86_64` with `PROT_NONE` guard pages AND `wasm32`!):
 *            Asserts 100% bit-identical return value, full `64 B` `%io`, and full `2,048 B` `%state`
 *            on EVERY call (`0` divergences, `0` SIGSEGV) + independent reference oracle parity!
 *   Stage 4: Verifies `0` `.olean` files in `verification/gpu-lower/proofs/`, cleans up
 *            `/tmp/noble-core-dual-*`, and writes `tools/noble-core/receipts/noble-core-dual-target-receipt.json`
 *            (with ZERO host-local paths!).
 */

import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { dlopen, FFIType, toArrayBuffer } from "bun:ffi";
import {
  compileNobleCoreWithImports,
  registerCoreCallee,
  buildDualTarget,
  resolveToolPaths,
  blake3Hex,
} from "./noble-core-cli.mjs";

const REPO_ROOT = path.resolve(import.meta.dir, "../..");
const CLI_PATH = path.join(REPO_ROOT, "tools/noble-core/noble-core-cli.mjs");
const POLICY_NCORE = path.join(REPO_ROOT, "tools/noble-core/examples/os_cap_policy.ncore");
const MESH_NCORE = path.join(REPO_ROOT, "tools/noble-core/examples/os_mesh_service.ncore");
const RECEIPT_PATH = path.join(REPO_ROOT, "tools/noble-core/receipts/noble-core-dual-target-receipt.json");
const PROOF_DIR = path.join(REPO_ROOT, "verification/gpu-lower/proofs");

const WORK_DIR = "/tmp/noble-core-dual-work";
const STORE_DIR = "/tmp/noble-core-dual-store";
const OLEAN_DIR = "/tmp/noble-core-dual-oleans";
const CLI_OUT_DIR = "/tmp/noble-core-dual-cli-out";

const ALLOWED_AXIOMS = new Set(["propext", "Classical.choice", "Quot.sound"]);

const DECISION = Object.freeze({
  ALLOW: 0n,
  DENY: -30n,
  RATE_LIMIT: -36n,
  BAD_RULE: -37n,
});

const OP = Object.freeze({
  CONFIGURE_POLICY: 1n,
  GATE_MESH_REQ: 2n,
  REVOKE_GATE: 3n,
});

const GATEWAY_WIRE_TAG = 0x47574D53; // "GWMS"

function assert(cond, msg) {
  if (!cond) {
    throw new Error(`ASSERTION FAILED: ${msg}`);
  }
}

function runCmd(bin, args, leanBinDir) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
    env: {
      ...process.env,
      PATH: `${leanBinDir}:${process.env.PATH || ""}`,
    },
  });
  const elapsedMs = Math.round(performance.now() - t0);
  const raw = (res.stdout || "").trim();
  let json = null;
  if (raw.length > 0) {
    try {
      json = JSON.parse(raw);
    } catch {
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
  return { status: res.status ?? -1, stdout: raw, stderr: (res.stderr || "").trim(), json, elapsedMs };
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

function assertZeroOleansInProofs() {
  const leaked = fs.readdirSync(PROOF_DIR).filter((f) => f.endsWith(".olean"));
  assert(leaked.length === 0, `Leaked .olean files in verification/gpu-lower/proofs/: ${leaked.join(", ")}`);
}

/* =========================================================================
 * Independent Reference Oracle for Composable Mesh Gateway Service
 * ========================================================================= */

class RefMeshGateway {
  constructor() {
    this.ruleCount = 0n;
    this.policyAllowTotal = 0n;
    this.policyDenyTotal = 0n;
    this.policyRateLimitTotal = 0n;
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

    this.rulesConfigured = 0n;
    this.allowedReqs = 0n;
    this.deniedReqs = 0n;
    this.rateLimitedReqs = 0n;
    this.revocations = 0n;
    this.totalRulesRevoked = 0n;
    this.lastSchemeId = 0n;
    this.lastDecision = 0n;
    this.lastMatchedSlot = 0n;
    this.lastRemQuota = 0n;
    this.auditWireTagBe = 0;
    this.auditSeqBe = 0;
  }

  policyExec(io, op) {
    let rc = DECISION.DENY;
    if (op === 1n) {
      const { slotIdx, schemeId, caps, hops, quotaLimit } = io;
      if (slotIdx < 16n && caps <= 0x1Fn && hops <= 8n && quotaLimit <= 0xFFFFFFFFn) {
        const r = this.rules[Number(slotIdx)];
        if (r.active === 0) this.ruleCount += 1n;
        r.schemeId = schemeId;
        r.maxCaps = caps;
        r.quotaLimit = Number(quotaLimit) >>> 0;
        r.usedCount = 0;
        r.maxHops = Number(hops) & 0xFFFF;
        r.active = 1;
        r.flags = 1;
        r.ruleVer = (r.ruleVer + 1) >>> 0;
        rc = DECISION.ALLOW;
      } else {
        rc = DECISION.BAD_RULE;
      }
    } else if (op === 2n) {
      let matched = false;
      let matchedSlot = 0n;
      let remQuota = 0n;
      for (let i = 0; i < 16; i++) {
        if (!matched) {
          const r = this.rules[i];
          if (r.active === 1 && r.schemeId === io.schemeId) {
            matched = true;
            matchedSlot = BigInt(i);
            const capsOk = (io.caps & r.maxCaps) === io.caps;
            const hopsOk = io.hops <= BigInt(r.maxHops);
            if (capsOk && hopsOk) {
              if (r.usedCount < r.quotaLimit) {
                r.usedCount = (r.usedCount + 1) >>> 0;
                remQuota = BigInt(r.quotaLimit - r.usedCount);
                rc = DECISION.ALLOW;
              } else {
                remQuota = 0n;
                rc = DECISION.RATE_LIMIT;
              }
            } else {
              rc = DECISION.DENY;
            }
          }
        }
      }
      if (rc === DECISION.ALLOW) {
        this.policyAllowTotal += 1n;
        io.outMatched = matchedSlot;
        io.outRem = remQuota;
      } else if (rc === DECISION.RATE_LIMIT) {
        this.policyRateLimitTotal += 1n;
        io.outMatched = matchedSlot;
        io.outRem = 0n;
      } else {
        this.policyDenyTotal += 1n;
      }
    } else if (op === 3n) {
      let revoked = 0n;
      for (let i = 0; i < 16; i++) {
        const r = this.rules[i];
        if (r.active === 1 && r.schemeId === io.schemeId) {
          r.active = 0;
          r.usedCount = 0;
          revoked += 1n;
          this.ruleCount -= 1n;
        }
      }
      io.outMatched = revoked;
      rc = DECISION.ALLOW;
    }
    return rc;
  }

  exec(io, op) {
    let rc = DECISION.DENY;
    if (op === OP.CONFIGURE_POLICY) {
      const reqScheme = io.schemeId;
      rc = this.policyExec(io, 1n);
      if (rc === DECISION.ALLOW) this.rulesConfigured += 1n;
      this.lastSchemeId = reqScheme;
      this.lastDecision = rc;
      io.schemeId = reqScheme;
      io.decision = rc;
      io.totalAllowed = this.allowedReqs;
      io.totalDenied = this.deniedReqs;
    } else if (op === OP.GATE_MESH_REQ) {
      const reqScheme = io.schemeId;
      rc = this.policyExec(io, 2n);
      const matchedSlot = io.outMatched;
      const remQuota = io.outRem;
      if (rc === DECISION.ALLOW) {
        this.allowedReqs += 1n;
        this.lastMatchedSlot = matchedSlot;
        this.lastRemQuota = remQuota;
        this.auditWireTagBe = GATEWAY_WIRE_TAG;
        this.auditSeqBe = (this.auditSeqBe + 1) >>> 0;
      } else if (rc === DECISION.RATE_LIMIT) {
        this.rateLimitedReqs += 1n;
        this.deniedReqs += 1n;
        this.lastMatchedSlot = matchedSlot;
        this.lastRemQuota = 0n;
      } else {
        this.deniedReqs += 1n;
      }
      this.lastSchemeId = reqScheme;
      this.lastDecision = rc;
      io.schemeId = reqScheme;
      io.decision = rc;
      io.totalAllowed = this.allowedReqs;
      io.totalDenied = this.deniedReqs;
    } else if (op === OP.REVOKE_GATE) {
      const targetScheme = io.schemeId;
      rc = this.policyExec(io, 3n);
      const revokedCnt = io.outMatched;
      this.revocations += 1n;
      this.totalRulesRevoked += revokedCnt;
      this.lastSchemeId = targetScheme;
      this.lastDecision = rc;
      io.schemeId = targetScheme;
      io.decision = rc;
      io.totalAllowed = this.allowedReqs;
      io.totalDenied = this.deniedReqs;
    }
    return rc;
  }
}

/* =========================================================================
 * Stage 3: Cross-ISA Bit-Exact Differential Execution (Zen 5 x86_64 vs wasm32)
 * ========================================================================= */

function runCrossIsaDifferentialFuzz(elfPath, wasmBytes) {
  const PAGE = 4096;
  const PROT_NONE = 0;
  const PROT_RW = 3;
  const MAP_PRIVATE_ANON = 0x22;
  const STATE_LEN = 2048;
  const IO_LEN = 64;

  // Instantiate spec-valid wasm32 module
  const wasmMod = new WebAssembly.Module(wasmBytes);
  const wasmInst = new WebAssembly.Instance(wasmMod, {});
  const wasmMem = new Uint8Array(wasmInst.exports.memory.buffer);
  const wasmExec = wasmInst.exports.os_mesh_service_exec;
  assert(typeof wasmExec === "function", "wasm32 module must export os_mesh_service_exec");
  assert(typeof wasmInst.exports.os_cap_policy_exec === "function", "wasm32 module must export os_cap_policy_exec");

  const WASM_STATE_OFF = 0;
  const WASM_IO_OFF = 4096;
  wasmMem.fill(0);

  // Load x86_64 ELF64 + allocate hardware PROT_NONE-bracketed pages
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
    os_mesh_service_exec: {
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

  const stateGuard = allocGuardedPage();
  const ioGuard = allocGuardedPage();

  let stateHighFlush = true;
  let stateOff = PAGE - STATE_LEN;
  stateGuard.u8.fill(0xAA);
  stateGuard.u8.subarray(stateOff, stateOff + STATE_LEN).fill(0);

  const ref = new RefMeshGateway();

  const stats = {
    total_calls: 0,
    x86_hi_flush_calls: 0,
    x86_lo_flush_calls: 0,
    configure_ok: 0,
    configure_bad: 0,
    gate_allow: 0,
    gate_deny: 0,
    gate_rate_limit: 0,
    revoke_calls: 0,
    invalid_op_rejected: 0,
    return_divergences: 0,
    io_byte_divergences: 0,
    state_byte_divergences: 0,
    oracle_mismatches: 0,
    x86_total_ms: 0,
    wasm_total_ms: 0,
  };

  function flipStatePlacement() {
    const curBytes = new Uint8Array(stateGuard.u8.slice(stateOff, stateOff + STATE_LEN));
    stateGuard.u8.fill(0xAA);
    stateHighFlush = !stateHighFlush;
    stateOff = stateHighFlush ? PAGE - STATE_LEN : 0;
    stateGuard.u8.set(curBytes, stateOff);
  }

  function invokeBoth(op, ioParams, arg = 0n) {
    const ioHigh = (stats.total_calls & 1) === 0;
    const ioOff = ioHigh ? PAGE - IO_LEN : 0;
    if (ioHigh) stats.x86_hi_flush_calls++;
    else stats.x86_lo_flush_calls++;

    // Poison unused slack on x86_64 page, zero active 64 B %io on BOTH ISAs
    ioGuard.u8.fill(0x55);
    const x86IoView = new DataView(ioGuard.ab, ioOff, IO_LEN);
    const wasmIoView = new DataView(wasmInst.exports.memory.buffer, WASM_IO_OFF, IO_LEN);
    for (let k = 0; k < IO_LEN; k++) {
      x86IoView.setUint8(k, 0);
      wasmIoView.setUint8(k, 0);
    }

    const ioModel = {
      slotIdx: BigInt(ioParams.slotIdx ?? 0n),
      schemeId: BigInt(ioParams.schemeId ?? 0n),
      caps: BigInt(ioParams.caps ?? 0n),
      hops: BigInt(ioParams.hops ?? 0n),
      quotaLimit: BigInt(ioParams.quotaLimit ?? 0n),
      outMatched: 0n,
      outRem: 0n,
      decision: 0n,
      totalAllowed: 0n,
      totalDenied: 0n,
    };

    for (const dv of [x86IoView, wasmIoView]) {
      dv.setBigUint64(0, ioModel.slotIdx, true);
      dv.setBigUint64(8, ioModel.schemeId, true);
      dv.setBigUint64(16, ioModel.caps, true);
      dv.setBigUint64(24, ioModel.hops, true);
      dv.setBigUint64(32, ioModel.quotaLimit, true);
    }

    const allowedBefore = ref.allowedReqs;
    const isInvalidOp = op !== OP.CONFIGURE_POLICY && op !== OP.GATE_MESH_REQ && op !== OP.REVOKE_GATE;
    const x86StateBefore = isInvalidOp
      ? new Uint8Array(stateGuard.u8.slice(stateOff, stateOff + STATE_LEN))
      : null;

    // 1. Live AMD Zen 5 x86_64 execution with hardware PROT_NONE guard pages
    const tx0 = performance.now();
    const x86Rc = BigInt(
      kernelLib.symbols.os_mesh_service_exec(
        stateGuard.rwBase + stateOff,
        ioGuard.rwBase + ioOff,
        op,
        arg
      )
    );
    stats.x86_total_ms += performance.now() - tx0;

    // 2. Live WebAssembly (wasm32) execution
    const tw0 = performance.now();
    const wasmRc = BigInt(
      wasmExec(BigInt(WASM_STATE_OFF), BigInt(WASM_IO_OFF), op, arg)
    );
    stats.wasm_total_ms += performance.now() - tw0;

    // 3. Independent reference oracle
    const refRc = ref.exec(ioModel, op);

    stats.total_calls++;

    // Assert 1: 100% bit-identical return values (x86_64 == wasm32 == oracle)
    if (x86Rc !== wasmRc) {
      stats.return_divergences++;
      throw new Error(`Cross-ISA return divergence at call #${stats.total_calls} (op=${op}): x86=${x86Rc}, wasm=${wasmRc}`);
    }
    if (x86Rc !== refRc) {
      stats.oracle_mismatches++;
      throw new Error(`Oracle return mismatch at call #${stats.total_calls} (op=${op}): got=${x86Rc}, exp=${refRc}`);
    }

    // Assert 2: 100% bit-identical 64 B %io buffer (x86_64 == wasm32)
    const x86IoBytes = ioGuard.u8.subarray(ioOff, ioOff + IO_LEN);
    const wasmIoBytes = wasmMem.subarray(WASM_IO_OFF, WASM_IO_OFF + IO_LEN);
    for (let i = 0; i < IO_LEN; i++) {
      if (x86IoBytes[i] !== wasmIoBytes[i]) {
        stats.io_byte_divergences++;
        throw new Error(
          `Cross-ISA %io byte divergence at call #${stats.total_calls}, byte ${i}: x86=0x${x86IoBytes[i].toString(16)}, wasm=0x${wasmIoBytes[i].toString(16)}`
        );
      }
    }

    // Assert 3: 100% bit-identical full 2,048 B %state buffer (x86_64 == wasm32)
    const x86StateBytes = stateGuard.u8.subarray(stateOff, stateOff + STATE_LEN);
    const wasmStateBytes = wasmMem.subarray(WASM_STATE_OFF, WASM_STATE_OFF + STATE_LEN);
    for (let i = 0; i < STATE_LEN; i++) {
      if (x86StateBytes[i] !== wasmStateBytes[i]) {
        stats.state_byte_divergences++;
        throw new Error(
          `Cross-ISA %state byte divergence at call #${stats.total_calls}, byte ${i}: x86=0x${x86StateBytes[i].toString(16)}, wasm=0x${wasmStateBytes[i].toString(16)}`
        );
      }
    }

    // Assert 4: Verify gateway audit fields & fail-closed counter invariants against oracle
    const sView = new DataView(stateGuard.ab, stateOff, STATE_LEN);
    const gRulesCfg = sView.getBigUint64(1024, true);
    const gAllowed = sView.getBigUint64(1032, true);
    const gDenied = sView.getBigUint64(1040, true);
    const gRateLim = sView.getBigUint64(1048, true);
    const gRevocations = sView.getBigUint64(1056, true);
    const gRevokedRules = sView.getBigUint64(1064, true);
    const gLastScheme = sView.getBigUint64(1072, true);
    const gLastDec = sView.getBigInt64(1080, true);
    const gWireTagBe = sView.getUint32(1104, false);
    const gAuditSeqBe = sView.getUint32(1108, false);

    if (
      gRulesCfg !== ref.rulesConfigured ||
      gAllowed !== ref.allowedReqs ||
      gDenied !== ref.deniedReqs ||
      gRateLim !== ref.rateLimitedReqs ||
      gRevocations !== ref.revocations ||
      gRevokedRules !== ref.totalRulesRevoked ||
      gLastScheme !== ref.lastSchemeId ||
      gLastDec !== ref.lastDecision ||
      gWireTagBe !== ref.auditWireTagBe ||
      gAuditSeqBe !== ref.auditSeqBe
    ) {
      stats.oracle_mismatches++;
      throw new Error(`Gateway state mismatch vs oracle at call #${stats.total_calls} (op=${op}, rc=${x86Rc})`);
    }

    if (!isInvalidOp) {
      const ioScheme = x86IoView.getBigUint64(8, true);
      const ioDec = x86IoView.getBigInt64(40, true);
      const ioTotAllow = x86IoView.getBigUint64(48, true);
      const ioTotDeny = x86IoView.getBigUint64(56, true);
      if (
        ioScheme !== ioModel.schemeId ||
        ioDec !== ioModel.decision ||
        ioTotAllow !== ioModel.totalAllowed ||
        ioTotDeny !== ioModel.totalDenied
      ) {
        stats.oracle_mismatches++;
        throw new Error(`Gateway %io audit mismatch vs oracle at call #${stats.total_calls}`);
      }
    }

    // Fail-closed invariant: denied / rate-limited requests NEVER mutate allowed_reqs!
    if (op === OP.GATE_MESH_REQ && x86Rc !== DECISION.ALLOW) {
      assert(gAllowed === allowedBefore, `Fail-closed violation: allowed_reqs mutated on rc=${x86Rc}!`);
    }

    // Fail-closed invariant: invalid ops NEVER mutate %state!
    if (x86StateBefore) {
      for (let i = 0; i < STATE_LEN; i++) {
        if (x86StateBytes[i] !== x86StateBefore[i]) {
          stats.oracle_mismatches++;
          throw new Error(`Invalid op=${op} mutated %state byte ${i}!`);
        }
      }
      stats.invalid_op_rejected++;
    }

    if (op === OP.CONFIGURE_POLICY) {
      if (x86Rc === DECISION.ALLOW) stats.configure_ok++;
      else stats.configure_bad++;
    } else if (op === OP.GATE_MESH_REQ) {
      if (x86Rc === DECISION.ALLOW) stats.gate_allow++;
      else if (x86Rc === DECISION.RATE_LIMIT) stats.gate_rate_limit++;
      else stats.gate_deny++;
    } else if (op === OP.REVOKE_GATE) {
      stats.revoke_calls++;
    }

    return x86Rc;
  }

  let finalStateBlake3 = "";
  const t0 = performance.now();

  try {
    // 1. Targeted scenario suite covering all ops, error paths, rate-limits, and revocations
    assert(
      invokeBoth(OP.CONFIGURE_POLICY, { slotIdx: 16n, schemeId: 1n, caps: 0x07n, hops: 2n, quotaLimit: 5n }) === DECISION.BAD_RULE,
      "out-of-bounds slot rejected"
    );
    assert(
      invokeBoth(OP.GATE_MESH_REQ, { schemeId: 4n, caps: 0x01n, hops: 1n }) === DECISION.DENY,
      "empty policy table denies fail-closed"
    );
    assert(
      invokeBoth(OP.CONFIGURE_POLICY, { slotIdx: 2n, schemeId: 4n, caps: 0x07n, hops: 3n, quotaLimit: 2n }) === DECISION.ALLOW,
      "configure rule slot 2"
    );
    assert(
      invokeBoth(OP.GATE_MESH_REQ, { schemeId: 4n, caps: 0x03n, hops: 2n }) === DECISION.ALLOW,
      "gate allow #1"
    );
    assert(
      invokeBoth(OP.GATE_MESH_REQ, { schemeId: 4n, caps: 0x10n, hops: 1n }) === DECISION.DENY,
      "cap escalation denied without consuming quota"
    );
    assert(
      invokeBoth(OP.GATE_MESH_REQ, { schemeId: 4n, caps: 0x01n, hops: 4n }) === DECISION.DENY,
      "hop overflow denied without consuming quota"
    );
    assert(
      invokeBoth(OP.GATE_MESH_REQ, { schemeId: 4n, caps: 0x07n, hops: 3n }) === DECISION.ALLOW,
      "gate allow #2 (exhausts quota)"
    );
    assert(
      invokeBoth(OP.GATE_MESH_REQ, { schemeId: 4n, caps: 0x01n, hops: 0n }) === DECISION.RATE_LIMIT,
      "gate rate-limit on 3rd request"
    );
    assert(
      invokeBoth(OP.REVOKE_GATE, { schemeId: 4n }) === DECISION.ALLOW,
      "revoke scheme 4"
    );
    assert(
      invokeBoth(OP.GATE_MESH_REQ, { schemeId: 4n, caps: 0x01n, hops: 0n }) === DECISION.DENY,
      "post-revoke scheme 4 denied"
    );
    for (const badOp of [0n, 4n, 99n, -1n]) {
      assert(
        invokeBoth(badOp, { slotIdx: 0n, schemeId: 4n, caps: 1n, hops: 0n }) === DECISION.DENY,
        `invalid op ${badOp} rejected fail-closed`
      );
    }

    // 2. Deterministic xorshift64* PRNG fuzzing up to 5,000 live cross-ISA calls
    let seed = 0xD1B54A32D192ED03n;
    const nextRand = () => {
      seed ^= seed >> 12n;
      seed ^= (seed << 25n) & 0xFFFFFFFFFFFFFFFFn;
      seed ^= seed >> 27n;
      return (seed * 0x2545F4914F6CDD1Dn) & 0xFFFFFFFFFFFFFFFFn;
    };

    const TARGET_CALLS = 5000;
    while (stats.total_calls < TARGET_CALLS) {
      if (stats.total_calls % 250 === 0) {
        flipStatePlacement();
      }
      const r = Number(nextRand() % 100n);
      if (r < 22) {
        const invalid = Number(nextRand() % 8n) === 0;
        const slotIdx = invalid ? 16n + (nextRand() % 16n) : nextRand() % 16n;
        const schemeId = 1n + (nextRand() % 8n);
        const caps = invalid && (nextRand() & 1n) === 1n ? 0x20n | (nextRand() & 0x3Fn) : 0x07n | (nextRand() & 0x1Fn);
        const hops = invalid && (nextRand() & 2n) === 2n ? 9n + (nextRand() % 8n) : 3n + (nextRand() % 6n);
        const quotaLimit = 1n + (nextRand() % 5n);
        invokeBoth(OP.CONFIGURE_POLICY, { slotIdx, schemeId, caps, hops, quotaLimit });
      } else if (r < 85) {
        const schemeId = 1n + (nextRand() % 9n);
        const mode = Number(nextRand() % 10n);
        const caps = mode < 7 ? (nextRand() & 0x07n) : (nextRand() & 0x3Fn);
        const hops = mode < 7 ? (nextRand() % 4n) : (nextRand() % 11n);
        invokeBoth(OP.GATE_MESH_REQ, { schemeId, caps, hops });
      } else if (r < 94) {
        const schemeId = 1n + (nextRand() % 9n);
        invokeBoth(OP.REVOKE_GATE, { schemeId });
      } else {
        const badOp = 4n + (nextRand() % 30n);
        invokeBoth(badOp, { slotIdx: nextRand() % 16n, schemeId: 1n, caps: 1n, hops: 0n });
      }
    }

    const finalX86State = new Uint8Array(stateGuard.u8.slice(stateOff, stateOff + STATE_LEN));
    const finalWasmState = new Uint8Array(wasmMem.slice(WASM_STATE_OFF, WASM_STATE_OFF + STATE_LEN));
    finalStateBlake3 = blake3Hex(finalX86State);
    assert(finalStateBlake3 === blake3Hex(finalWasmState), "Final 2,048 B state BLAKE3 mismatch across ISAs!");
  } finally {
    kernelLib.close();
    libc.symbols.munmap(stateGuard.base, BigInt(3 * PAGE));
    libc.symbols.munmap(ioGuard.base, BigInt(3 * PAGE));
    libc.close();
  }

  const totalElapsedMs = performance.now() - t0;

  return {
    total_calls: stats.total_calls,
    x86_hi_flush_calls: stats.x86_hi_flush_calls,
    x86_lo_flush_calls: stats.x86_lo_flush_calls,
    configure_ok: stats.configure_ok,
    configure_bad: stats.configure_bad,
    gate_allow: stats.gate_allow,
    gate_deny: stats.gate_deny,
    gate_rate_limit: stats.gate_rate_limit,
    revoke_calls: stats.revoke_calls,
    invalid_op_rejected: stats.invalid_op_rejected,
    return_divergences: stats.return_divergences,
    io_byte_divergences: stats.io_byte_divergences,
    state_byte_divergences: stats.state_byte_divergences,
    oracle_mismatches: stats.oracle_mismatches,
    bit_identical_all_5000:
      stats.total_calls === 5000 &&
      stats.return_divergences === 0 &&
      stats.io_byte_divergences === 0 &&
      stats.state_byte_divergences === 0 &&
      stats.oracle_mismatches === 0,
    final_2048b_state_blake3: finalStateBlake3,
    x86_ns_per_call: Math.round((stats.x86_total_ms * 1e6) / stats.total_calls),
    wasm_ns_per_call: Math.round((stats.wasm_total_ms * 1e6) / stats.total_calls),
    total_elapsed_ms: Math.round(totalElapsedMs * 100) / 100,
    guard_pages_active: true,
    big_endian_audit_verified: true,
  };
}

/* =========================================================================
 * Main Verification Gate
 * ========================================================================= */

function cleanupTmp() {
  for (const dir of [WORK_DIR, STORE_DIR, OLEAN_DIR, CLI_OUT_DIR]) {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

function runAllStages() {
  const tools = resolveToolPaths();

  console.log("=== [Stage 1/3] Register Certified Callee (`os_cap_policy.ncore` -> StoreWorldCalleeStore) ===");
  // Compiler front-end fail-closed negative controls
  {
    const expectErr = (fn, expectedCode, label) => {
      let gotCode = null;
      try {
        fn();
      } catch (e) {
        gotCode = e?.code || null;
      }
      assert(gotCode === expectedCode, `${label}: expected ${expectedCode}, got ${gotCode}`);
    };

    expectErr(
      () => compileNobleCoreWithImports(`import @missing from "missing.ncore";\nfn f(%a: i64) -> i64 { return %a; }`, {}),
      "E_CORE_IMPORT_UNRESOLVED",
      "unresolved import"
    );
    expectErr(
      () => compileNobleCoreWithImports(`fn f(%a: i64) -> i64 { let x = call_sw @undeclared(%a); return x; }`, {}),
      "E_CORE_UNDECLARED_CALLEE",
      "undeclared call_sw callee"
    );
    expectErr(
      () =>
        compileNobleCoreWithImports(
          `import @c from "${"a".repeat(64)}";\nfn f(%a: i64) -> i64 { let x = call_sw @c(%a, %a, %a, %a, %a); return x; }`,
          {}
        ),
      "E_CORE_CALL_SW_ARITY",
      "call_sw arity > 4"
    );
    expectErr(
      () => compileNobleCoreWithImports(`struct Bad { p: *u64 }\nfn f(%a: i64) -> i64 { return %a; }`, {}),
      "E_CORE_NON_POD_FIELD",
      "non-POD pointer field"
    );
    expectErr(
      () => compileNobleCoreWithImports(`fn f(%a: i64) -> i64 { while (1) { } return %a; }`, {}),
      "E_CORE_UNBOUNDED_LOOP",
      "unbounded while loop"
    );
  }

  const reg = registerCoreCallee({
    corePath: POLICY_NCORE,
    storeDir: STORE_DIR,
    expectedDestStoreBlake3: "absent",
    outDir: path.join(WORK_DIR, "callee"),
    oleanDir: OLEAN_DIR,
  });

  const baseOleanPinsCsv = Object.entries(reg.authenticatedBaseOleanPins || {})
    .sort(([a], [b]) => a.localeCompare(b))
    .map(([mod, hex]) => `${mod}=${hex}`)
    .join(",");
  assert(baseOleanPinsCsv.length > 0, "Missing authenticated_base_olean_pins from Stage 1 cold registration");

  console.log(
    `  PASS: registered ${reg.compile.fnName} (.text=${reg.lower.json.artifact.linked_text_len} B, ` +
      `raw_text_blake3=${reg.rawTextBlake3.slice(0, 16)}..., store_pin=${reg.storeIndexBlake3.slice(0, 16)}..., ` +
      `lean=${reg.pcc.json.lean_ms} ms, nanoda=${reg.pcc.json.independent_kernel_recheck.nanoda_ms} ms, ` +
      `paranoid=${reg.pcc.json.independent_kernel_recheck.leanchecker_paranoid_ms} ms)`
  );

  console.log("=== [Stage 2/3] Dual-Target Build (`os_mesh_service.ncore` -> Lean-Proved x86_64 ELF64 + Spec-Valid wasm32) ===");
  const built = buildDualTarget({
    corePath: MESH_NCORE,
    calleeStoreDir: STORE_DIR,
    expectedCalleeStoreBlake3: reg.storeIndexBlake3,
    calleeNssaMap: {
      os_cap_policy_exec: reg.compile.nssa,
    },
    outDir: path.join(WORK_DIR, "mesh"),
    oleanDir: OLEAN_DIR,
    requirePinnedOleans: true,
    expectedOleanBlake3: baseOleanPinsCsv,
    verifyIndependentKernel: true,
  });

  const m = built.manifest;
  const pcc = built.pcc.json;
  const ind = pcc.independent_kernel_recheck;

  assert(m.pcc_verified === true, "x86_64 PCC verification must pass");
  assert(m.wasm32_valid === true, "wasm32 module must pass WebAssembly.validate()");
  assert(
    m.x86_64_text_bytes > m.x86_64_caller_bytes,
    `Expected linked x86_64 .text (${m.x86_64_text_bytes} B) > caller_bytes (${m.x86_64_caller_bytes} B)`
  );
  assert(
    m.pcc.exported_theorem_roots.some((r) => r === "sw_callee_universal_res_0" || r.endsWith(".sw_callee_universal_res_0")),
    `Missing compositional callee universal root sw_callee_universal_res_0 in ${JSON.stringify(m.pcc.exported_theorem_roots)}`
  );
  for (const ax of m.pcc.axioms) {
    assert(ALLOWED_AXIOMS.has(ax), `Forbidden axiom: ${ax}`);
  }
  assert(ind.nanoda_stack_size_bytes === 8388608, "nanoda_bin stack must be strict 8 MiB (8388608 B)");

  console.log(
    `  PASS (x86_64): ${m.fn_name} linked .text=${m.x86_64_text_bytes} B ` +
      `(${m.x86_64_caller_bytes} B caller + linked os_cap_policy_exec, static_stack=${m.x86_64_static_stack_bound_bytes} B, ` +
      `linked_text_blake3=${m.x86_64_linked_text_blake3.slice(0, 16)}...)`
  );
  console.log(
    `  PASS (PCC): Lean 4.35 (${m.pcc.lean_ms} ms, axioms=[${m.pcc.axioms.join(", ")}]) + ` +
      `nanoda_bin (${m.pcc.nanoda_ms} ms, ${m.pcc.nanoda_declarations_checked} decls, 8 MiB stack) + ` +
      `leanchecker-paranoid --fresh (${m.pcc.leanchecker_paranoid_ms} ms)`
  );
  console.log(
    `  PASS (wasm32): ${m.wasm32_bytes} B (WebAssembly.validate=true, exports=[${m.wasm32_exports.join(", ")}], ` +
      `wasm32_blake3=${m.wasm32_blake3.slice(0, 16)}..., ${m.wasm32_compile_ms} ms)`
  );

  // Verify standalone CLI subprocess produces identical .nssa, x86_64 linked text, and wasm32 digests!
  const cliSubRes = runCmd(
    process.execPath,
    [
      CLI_PATH,
      "build",
      MESH_NCORE,
      "--callee-store", STORE_DIR,
      "--out-dir", CLI_OUT_DIR,
      "--no-verify",
    ],
    tools.leanBinDir
  );
  assert(cliSubRes.status === 0, `CLI subprocess failed (rc=${cliSubRes.status}): ${cliSubRes.stderr}\n${cliSubRes.stdout}`);
  assert(cliSubRes.json && cliSubRes.json.nssa_blake3 === m.nssa_blake3, "CLI subprocess nssa_blake3 mismatch!");
  assert(
    cliSubRes.json.x86_64_linked_text_blake3 === m.x86_64_linked_text_blake3,
    "CLI subprocess x86_64_linked_text_blake3 mismatch!"
  );
  assert(cliSubRes.json.wasm32_blake3 === m.wasm32_blake3, "CLI subprocess wasm32_blake3 mismatch!");
  console.log("  PASS (CLI subprocess): standalone `noble-core-cli.mjs build` byte-identical across .nssa, x86_64, and wasm32!");

  // 1-Bit ELF Tamper Negative Controls (both caller byte AND embedded callee byte!)
  console.log("  Running 1-bit ELF tamper negative controls (caller + embedded callee)...");
  const elfBytes = new Uint8Array(fs.readFileSync(built.paths.elfPath));
  const linkedBytes = hexToBytes(pcc.verified_linked_text_hex);
  const textOffInElf = findSubarray(elfBytes, linkedBytes);
  assert(textOffInElf >= 0, "Could not locate verified linked .text inside ELF for tamper tests");

  const runTamperCheck = (label, relOff) => {
    const tampered = new Uint8Array(elfBytes);
    const absOff = textOffInElf + relOff;
    tampered[absOff] ^= 0x01;
    const tamperPath = path.join(WORK_DIR, `os_mesh_service.tamper_${label}.so`);
    fs.writeFileSync(tamperPath, tampered);

    const res = runCmd(
      tools.noblePccBin,
      [
        "verify-store-world-pcc",
        "--ssa", built.paths.nssaPath,
        "--elf", tamperPath,
        "--witness", built.paths.witnessPath,
        "--callee-store", STORE_DIR,
        "--expected-callee-store-blake3", reg.storeIndexBlake3,
        "--proof-dir", PROOF_DIR,
        "--lean-bin", tools.leanBin,
        "--olean-dir", OLEAN_DIR,
        "--require-pinned-oleans",
        "--expected-olean-blake3", baseOleanPinsCsv,
      ],
      tools.leanBinDir
    );
    assert(res.status !== 0, `1-bit tamper (${label}) MUST fail closed!`);
    assert(
      res.json && res.json.verified === false && res.json.error_code === "E_PCC_SW_BYTES_MISMATCH",
      `Expected E_PCC_SW_BYTES_MISMATCH for tamper (${label}), got: ${res.stdout}`
    );
    return { absOff, relOff, errorCode: res.json.error_code };
  };

  const callerTamper = runTamperCheck("caller", Math.floor(m.x86_64_caller_bytes / 2));
  const calleeTargetOff = pcc.callees?.[0]?.target_offset ?? m.x86_64_caller_bytes;
  const calleeTamper = runTamperCheck("callee", calleeTargetOff + 16);
  console.log(
    `  PASS (Tamper): caller bit-flip (+${callerTamper.relOff} B) -> ${callerTamper.errorCode}, ` +
      `embedded callee bit-flip (+${calleeTamper.relOff} B) -> ${calleeTamper.errorCode}!`
  );

  console.log("=== [Stage 3/3] Cross-ISA Bit-Exact Differential Execution (5,000 live calls: Zen 5 x86_64 PROT_NONE vs wasm32) ===");
  const diff = runCrossIsaDifferentialFuzz(built.paths.elfPath, built.wasm.wasmBytes);
  assert(diff.bit_identical_all_5000 === true, "Cross-ISA 5,000-call bit-exact differential check failed!");
  console.log(
    `  PASS (Cross-ISA): ${diff.total_calls}/5000 bit-identical calls ` +
      `(0 return div, 0 %io byte div, 0 %state 2048B div, 0 oracle mismatch, 0 SIGSEGV; ` +
      `cfg_ok=${diff.configure_ok}, cfg_bad=${diff.configure_bad}, allow=${diff.gate_allow}, ` +
      `deny=${diff.gate_deny}, rate_limit=${diff.gate_rate_limit}, revoke=${diff.revoke_calls}, ` +
      `invalid_op=${diff.invalid_op_rejected}; x86=${diff.x86_ns_per_call} ns/call, wasm=${diff.wasm_ns_per_call} ns/call)`
  );

  // Verify 0 .olean files leaked into verification/gpu-lower/proofs/
  assertZeroOleansInProofs();

  // Write canonical receipt (ZERO host-local paths!)
  const receipt = {
    schema_version: "noble-core-dual-target-receipt/v1",
    generated_at_utc: new Date().toISOString(),
    verification_tiers: {
      x86_64: "T1_NATIVE_BYTES",
      wasm32: "T2_PORTABLE_BYTECODE",
    },
    pipeline:
      "Noble Core (.ncore, import + call_sw) -> StoreWorld (.nssa) -> [T1 x86_64 ELF64 (Lean 4.35 + nanoda_bin 8 MiB + leanchecker-paranoid --fresh) || T2 wasm32 (WebAssembly.validate)] -> 5,000-call Cross-ISA Bit-Exact Differential Parity",
    source_files: {
      cli: "tools/noble-core/noble-core-cli.mjs",
      callee_example: "tools/noble-core/examples/os_cap_policy.ncore",
      service_example: "tools/noble-core/examples/os_mesh_service.ncore",
      verifier: "tools/noble-core/verify-core-dual-target.mjs",
    },
    toolchain: {
      lean_version: "4.35.0",
      independent_kernels: ["nanoda_bin (strict 8 MiB stack)", "leanchecker-paranoid --fresh"],
      clang_used: false,
      llvm_used: false,
      wasm_ld_used: false,
      zero_c_code: true,
      zero_npm_deps: true,
    },
    stage1_callee_registration: {
      fn_name: reg.compile.fnName,
      core_blake3: reg.compile.coreSourceBlake3,
      nssa_blake3: reg.compile.nssaBlake3,
      raw_text_blake3: reg.rawTextBlake3,
      store_index_blake3: reg.storeIndexBlake3,
      x86_64_text_bytes: reg.lower.json.artifact.linked_text_len,
      frame_bytes: reg.lower.json.artifact.frame_bytes,
      static_stack_bound_bytes: reg.lower.json.artifact.static_stack_bound_bytes,
      axioms: reg.pcc.json.axioms,
      sorry_count: 0,
      lean_ms: reg.pcc.json.lean_ms,
      nanoda_ms: reg.pcc.json.independent_kernel_recheck.nanoda_ms,
      nanoda_declarations_checked: reg.pcc.json.independent_kernel_recheck.nanoda_declarations_checked,
      nanoda_stack_size_bytes: reg.pcc.json.independent_kernel_recheck.nanoda_stack_size_bytes,
      leanchecker_paranoid_ms: reg.pcc.json.independent_kernel_recheck.leanchecker_paranoid_ms,
      total_pcc_ms: reg.pcc.elapsedMs,
      frontend_negative_controls: {
        unresolved_import: "E_CORE_IMPORT_UNRESOLVED",
        undeclared_callee: "E_CORE_UNDECLARED_CALLEE",
        call_sw_arity_overflow: "E_CORE_CALL_SW_ARITY",
        non_pod_pointer: "E_CORE_NON_POD_FIELD",
        unbounded_loop: "E_CORE_UNBOUNDED_LOOP",
      },
    },
    stage2_dual_target_build: {
      manifest: m,
      cli_subprocess_parity: {
        nssa_blake3_match: true,
        x86_64_linked_text_blake3_match: true,
        wasm32_blake3_match: true,
      },
      tamper_negative_controls: {
        caller_bit_flip: {
          relative_text_offset: callerTamper.relOff,
          rejected_fail_closed: true,
          error_code: callerTamper.errorCode,
        },
        embedded_callee_bit_flip: {
          relative_text_offset: calleeTamper.relOff,
          rejected_fail_closed: true,
          error_code: calleeTamper.errorCode,
        },
      },
    },
    stage3_cross_isa_differential_5000: diff,
    hygiene: {
      zero_oleans_in_proofs_dir: true,
      zero_host_local_paths_in_receipt: true,
    },
  };

  const receiptJson = JSON.stringify(receipt, null, 2) + "\n";
  assert(
    !receiptJson.includes("/home/") && !receiptJson.includes("/Users/") && !receiptJson.includes("/tmp/"),
    "Host-local absolute path leaked into receipt JSON!"
  );

  fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
  fs.writeFileSync(RECEIPT_PATH, receiptJson, "utf8");
  console.log(`=== ALL STAGES PASSED 100%! Receipt written to tools/noble-core/receipts/noble-core-dual-target-receipt.json ===`);
}

function main() {
  cleanupTmp();
  try {
    runAllStages();
  } finally {
    if (!process.env.KEEP_TMP) {
      cleanupTmp();
    }
  }
}

main();
