#!/usr/bin/env bun
/**
 * Milestone NOS-6: Pure Noble SSA 4-Core Share-Nothing Preemptive SMP Actor Scheduler
 * End-to-End Formal PCC + Live AMD Zen 5 `bun:ffi` `PROT_NONE` Verification Harness
 *
 * Stages:
 *   - Stage 1: Compile `kernels/os/os_smp_sched.nssa` via `noble-lower compile-store-world`
 *              (zero Clang/LLVM, single verified `StoreWorld` x86-64 ELF64).
 *   - Stage 2: Formally verify via `noble-pcc verify-store-world-pcc --independent-kernel`
 *              (Lean 4.35 `0 sorryAx` + `nanoda_bin` strict 8 MiB stack + `leanchecker-paranoid --fresh`),
 *              plus 1-bit ELF tamper negative control (`E_PCC_SW_BYTES_MISMATCH`).
 *   - Stage 3: Live AMD Zen 5 `bun:ffi` execution with `PROT_NONE` guard pages flush against
 *              both low and high boundaries of `%sched` (4,096 B) and `%io` (64 B):
 *              >= 10,000 live calls verifying 4-core simultaneous APIC timer preemption,
 *              round-robin fairness, strict per-core shard isolation, cross-core linear message
 *              send/receive (zero double-delivery + WAITING_MSG wake-up), capability escalation
 *              rejection (-30), live actor-while-running migration rejection (-54), safe READY
 *              core migration, mailbox-full (-52), empty-recv (-53), bad-arg (-50), slot-busy (-51),
 *              and step-limit exhaustion!
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/nos6-smp-actors-receipt.json
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { dlopen, FFIType, toArrayBuffer } from 'bun:ffi';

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
const NOBLE_PCC_BIN = resolveBin('NOBLE_PCC_BIN', [
  process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-pcc') : null,
  path.join(REPO_ROOT, 'target', 'release', 'noble-pcc'),
  path.join(os.homedir(), '.cargo-target', 'release', 'noble-pcc'),
]);
const LEAN_BIN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';

const SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_smp_sched.nssa');
const PROOF_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'nos6-smp-actors-receipt.json',
);

const SKIP_PCC = process.argv.includes('--skip-pcc');
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const MAX_CODE_BYTES = 8192; // 2 x 4 KiB W^X RX pages

const ALLOWED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

// Scheduler layout constants (in u64 word indices and byte sizes).
const SCHED_BYTES = 4096;
const IO_BYTES = 64;
const IDLE = 0xffffn;

const OP_SPAWN = 1n;
const OP_TICK = 2n;
const OP_SEND = 3n;
const OP_RECV = 4n;
const OP_MIGRATE = 5n;

const ST_EMPTY = 0n;
const ST_READY = 1n;
const ST_RUNNING = 2n;
const ST_WAITING_MSG = 3n;
const ST_EXHAUSTED = 4n;

const ERR_CAP_DENIED = -30n;
const ERR_SMP_BAD_ARG = -50n;
const ERR_SMP_SLOT_BUSY = -51n;
const ERR_SMP_MAILBOX_FULL = -52n;
const ERR_SMP_NO_MSG = -53n;
const ERR_SMP_ACTOR_RUNNING = -54n;

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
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

function parseJsonStrict(raw, label) {
  try {
    return JSON.parse(raw);
  } catch (err) {
    throw new Error(`Failed to parse JSON from ${label}: ${err.message}\nRAW:\n${raw.slice(0, 1000)}`);
  }
}

function assertNoOleansInProofDir() {
  const bad = [];
  function walk(dir) {
    for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
      const p = path.join(dir, ent.name);
      if (ent.isDirectory()) walk(p);
      else if (ent.name.endsWith('.olean')) bad.push(p);
    }
  }
  walk(PROOF_DIR);
  assert.equal(bad.length, 0, `Found stray .olean files in proof dir: ${bad.join(', ')}`);
}

// ---------------------------------------------------------------------------
// Exact Reference Oracle for `os_smp_sched_exec` (4,096 B %sched + 64 B %io)
// ---------------------------------------------------------------------------
function coreWord(c, f) {
  return 8 + Number(c) * 8 + f; // byte 64 + c*64 + f*8
}
function actorWord(a, f) {
  return 40 + Number(a) * 8 + f; // byte 320 + a*64 + f*8
}
function msgWord(m, f) {
  return 168 + Number(m) * 8 + f; // byte 1344 + m*64 + f*8
}

function refInitSched(buf, numCores = 4n) {
  buf.fill(0n);
  buf[0] = numCores;
  for (let c = 0; c < 4; c++) {
    buf[coreWord(c, 0)] = IDLE; // current_actor_id
    buf[coreWord(c, 1)] = 0n; // quantum_remaining
    buf[coreWord(c, 2)] = 0n; // core_ticks
    buf[coreWord(c, 3)] = 0n; // rr_cursor
    // Disjoint 64-page W^X memory shards per core!
    buf[coreWord(c, 4)] = 0x100n + BigInt(c) * 0x40n; // shard_base_page
    buf[coreWord(c, 5)] = 0x40n; // shard_pages
  }
}

function refStep(sched, io, op, arg) {
  const numCores = sched[0];
  if (numCores < 1n || numCores > 4n) return ERR_SMP_BAD_ARG;

  const r0 = io[0];
  const r1 = io[1];
  const r2 = io[2];
  const r3 = io[3];
  const r4 = io[4];
  const r5 = io[5];

  if (op === OP_SPAWN) {
    if (
      r0 >= 16n ||
      r1 >= numCores ||
      r2 >= 4n ||
      r3 < 1n ||
      r3 > 1000n ||
      r4 < 1n ||
      r4 > 1000000n ||
      r5 > 0x1fn
    ) {
      return ERR_SMP_BAD_ARG;
    }
    if (sched[actorWord(r0, 0)] !== ST_EMPTY) return ERR_SMP_SLOT_BUSY;
    sched[actorWord(r0, 0)] = ST_READY;
    sched[actorWord(r0, 1)] = r1;
    sched[actorWord(r0, 2)] = r2;
    sched[actorWord(r0, 3)] = r3;
    sched[actorWord(r0, 4)] = 0n;
    sched[actorWord(r0, 5)] = r4;
    sched[actorWord(r0, 6)] = 0n;
    sched[actorWord(r0, 7)] = r5;
    sched[5] += 1n; // active_actors
    return 0n;
  }

  if (op === OP_TICK) {
    if (arg < 0n || arg >= numCores) return ERR_SMP_BAD_ARG;
    const c = Number(arg);
    const rr = sched[coreWord(c, 3)];
    // Pre-scan RR over currently READY actors on core c
    let rrSel = IDLE;
    for (let step = 0n; step < 16n; step++) {
      const cand = (rr + step) & 15n;
      if (sched[actorWord(cand, 0)] === ST_READY && sched[actorWord(cand, 1)] === arg) {
        rrSel = cand;
        break;
      }
    }

    sched[1] += 1n; // global_tick
    sched[coreWord(c, 2)] += 1n; // core_ticks
    const cur = sched[coreWord(c, 0)];
    const qrem = sched[coreWord(c, 1)];

    let preempted = 0n;
    let sel = rrSel;
    let newQ = 0n;
    let doPick = true;

    if (cur < 16n && sched[actorWord(cur, 0)] === ST_RUNNING && sched[actorWord(cur, 1)] === arg) {
      const stp1 = sched[actorWord(cur, 4)] + 1n;
      sched[actorWord(cur, 4)] = stp1;
      const lim = sched[actorWord(cur, 5)];
      if (stp1 < lim) {
        if (qrem > 1n) {
          newQ = qrem - 1n;
          sel = cur;
          doPick = false;
        } else {
          sched[actorWord(cur, 0)] = ST_READY;
          sched[2] += 1n; // total_preemptions
          preempted = 1n;
          if (sel === IDLE) sel = cur;
        }
      } else {
        sched[actorWord(cur, 0)] = ST_EXHAUSTED;
      }
    }

    if (doPick && sel < 16n) {
      sched[actorWord(sel, 0)] = ST_RUNNING;
      newQ = sched[actorWord(sel, 3)];
      sched[coreWord(c, 3)] = (sel + 1n) & 15n;
    }

    sched[coreWord(c, 0)] = sel;
    sched[coreWord(c, 1)] = newQ;
    io[4] = sel;
    io[5] = preempted;
    return 0n;
  }

  if (op === OP_SEND) {
    if (r0 >= 16n || r1 >= 16n) return ERR_SMP_BAD_ARG;
    const sSt = sched[actorWord(r0, 0)];
    const dSt = sched[actorWord(r1, 0)];
    if (sSt === ST_EMPTY || dSt === ST_EMPTY) return ERR_SMP_BAD_ARG;
    const sCap = sched[actorWord(r0, 7)];
    if (r5 > 0x1fn || (r5 & sCap) !== r5) return ERR_CAP_DENIED;
    let freeM = 16;
    for (let m = 0; m < 16; m++) {
      if (sched[msgWord(m, 0)] === 0n) {
        freeM = m;
        break;
      }
    }
    if (freeM === 16) return ERR_SMP_MAILBOX_FULL;
    const dCore = sched[actorWord(r1, 1)];
    sched[msgWord(freeM, 0)] = 1n;
    sched[msgWord(freeM, 1)] = r0;
    sched[msgWord(freeM, 2)] = r1;
    sched[msgWord(freeM, 3)] = dCore;
    sched[msgWord(freeM, 4)] = r2;
    sched[msgWord(freeM, 5)] = r3;
    sched[msgWord(freeM, 6)] = r4;
    sched[msgWord(freeM, 7)] = r5;
    sched[actorWord(r1, 6)] += 1n;
    if (dSt === ST_WAITING_MSG) sched[actorWord(r1, 0)] = ST_READY;
    sched[3] += 1n; // total_msgs_routed
    return 0n;
  }

  if (op === OP_RECV) {
    if (arg < 0n || arg >= 16n) return ERR_SMP_BAD_ARG;
    if (sched[actorWord(arg, 0)] !== ST_RUNNING) return ERR_SMP_BAD_ARG;
    let hitM = 16;
    for (let m = 0; m < 16; m++) {
      if (sched[msgWord(m, 0)] === 1n && sched[msgWord(m, 2)] === arg) {
        hitM = m;
        break;
      }
    }
    if (hitM === 16) return ERR_SMP_NO_MSG;
    const oSrc = sched[msgWord(hitM, 1)];
    const oTag = sched[msgWord(hitM, 4)];
    const oW0 = sched[msgWord(hitM, 5)];
    const oW1 = sched[msgWord(hitM, 6)];
    sched[msgWord(hitM, 0)] = 0n;
    if (sched[actorWord(arg, 6)] > 0n) sched[actorWord(arg, 6)] -= 1n;
    io[4] = oSrc;
    io[5] = oTag;
    io[6] = oW0;
    io[7] = oW1;
    return 0n;
  }

  if (op === OP_MIGRATE) {
    if (r0 >= 16n || r1 >= numCores) return ERR_SMP_BAD_ARG;
    const st = sched[actorWord(r0, 0)];
    if (st === ST_READY) {
      sched[actorWord(r0, 1)] = r1;
      sched[4] += 1n; // total_affinity_migrations
      return 0n;
    }
    if (st === ST_RUNNING) return ERR_SMP_ACTOR_RUNNING;
    return ERR_SMP_BAD_ARG;
  }

  return ERR_SMP_BAD_ARG;
}

// ---------------------------------------------------------------------------
// Stage 3: Live Zen 5 `bun:ffi` + `PROT_NONE` Guard Page Execution Harness
// ---------------------------------------------------------------------------
function runZen5ProtNoneSuite(elfPath) {
  const libc = dlopen('libc.so.6', {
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
    os_smp_sched_exec: {
      args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    },
  });

  const PROT_NONE = 0;
  const PROT_READ = 1;
  const PROT_WRITE = 2;
  const MAP_PRIVATE = 2;
  const MAP_ANONYMOUS = 0x20;
  const PAGE = 4096;

  function allocGuarded(dataBytes) {
    const pages = Math.ceil(dataBytes / PAGE);
    const total = (pages + 2) * PAGE;
    const raw = Number(
      libc.symbols.mmap(0, BigInt(total), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0n),
    );
    assert.ok(raw > 0 && raw !== -1, 'mmap failed');
    assert.equal(libc.symbols.mprotect(raw, BigInt(PAGE), PROT_NONE), 0, 'mprotect lo PROT_NONE failed');
    assert.equal(
      libc.symbols.mprotect(raw + (pages + 1) * PAGE, BigInt(PAGE), PROT_NONE),
      0,
      'mprotect hi PROT_NONE failed',
    );
    const loPtr = raw + PAGE;
    const hiPtr = raw + (pages + 1) * PAGE - dataBytes;
    return {
      raw,
      total,
      loPtr,
      hiPtr,
      loView: new BigUint64Array(toArrayBuffer(loPtr, 0, dataBytes)),
      hiView: new BigUint64Array(toArrayBuffer(hiPtr, 0, dataBytes)),
      free() {
        libc.symbols.munmap(raw, BigInt(total));
      },
    };
  }

  const schedGuard = allocGuarded(SCHED_BYTES); // exact 4096 B: flush against BOTH lo AND hi PROT_NONE!
  const ioGuard = allocGuarded(IO_BYTES); // alternate flush against lo PROT_NONE and hi PROT_NONE!

  const refSched = new BigUint64Array(SCHED_BYTES / 8);
  const refIo = new BigUint64Array(IO_BYTES / 8);
  const preSchedSnap = new BigUint64Array(SCHED_BYTES / 8);
  const preIoSnap = new BigUint64Array(IO_BYTES / 8);

  const stats = {
    total_calls: 0,
    lo_guard_io_calls: 0,
    hi_guard_io_calls: 0,
    spawn_ok: 0,
    tick_ok: 0,
    preemptions_observed: 0,
    exhaustions_observed: 0,
    send_ok: 0,
    waiting_wakeups_observed: 0,
    recv_ok: 0,
    migrate_ok: 0,
    err_cap_denied_30: 0,
    err_bad_arg_50: 0,
    err_slot_busy_51: 0,
    err_mailbox_full_52: 0,
    err_no_msg_53: 0,
    err_actor_running_54: 0,
    mismatches: 0,
    invariant_violations: 0,
    fail_closed_mutations: 0,
    double_deliveries_blocked: 0,
    cross_core_shard_checks: 0,
    rr_fairness_checks: 0,
  };

  function syncToDut(useHiIo) {
    schedGuard.loView.set(refSched);
    const ioView = useHiIo ? ioGuard.hiView : ioGuard.loView;
    ioView.set(refIo);
    return ioView;
  }

  function resetWorld(numCores = 4n) {
    refInitSched(refSched, numCores);
    refIo.fill(0n);
    schedGuard.loView.set(refSched);
    ioGuard.loView.fill(0n);
    ioGuard.hiView.fill(0n);
  }

  function checkSmpInvariants() {
    const numCores = Number(refSched[0]);
    if (numCores < 1 || numCores > 4) return;

    // 1. Disjoint core W^X shards + strict core-shard actor ownership + zero multi-core aliasing
    const runningSet = new Set();
    const shards = [];
    for (let c = 0; c < numCores; c++) {
      const base = refSched[coreWord(c, 4)];
      const pages = refSched[coreWord(c, 5)];
      if (pages > 0n) {
        for (const [sb, sp] of shards) {
          if (!(base + pages <= sb || sb + sp <= base)) {
            stats.invariant_violations++;
            throw new Error(`Overlapping W^X core shards on core ${c}`);
          }
        }
        shards.push([base, pages]);
      }
      const cur = refSched[coreWord(c, 0)];
      if (cur !== IDLE) {
        assert.ok(cur < 16n, `Invalid current_actor_id ${cur} on core ${c}`);
        assert.equal(refSched[actorWord(cur, 0)], ST_RUNNING, `Core ${c} actor ${cur} not RUNNING`);
        assert.equal(refSched[actorWord(cur, 1)], BigInt(c), `SHARD ISOLATION VIOLATION: core ${c} running actor ${cur} owned by core ${refSched[actorWord(cur, 1)]}`);
        assert.ok(!runningSet.has(cur), `MULTI-CORE ALIASING: actor ${cur} running on two cores!`);
        runningSet.add(cur);
        stats.cross_core_shard_checks++;
      }
    }

    // 2. Every RUNNING actor is on its home core
    for (let a = 0; a < 16; a++) {
      if (refSched[actorWord(a, 0)] === ST_RUNNING) {
        const hc = Number(refSched[actorWord(a, 1)]);
        assert.equal(refSched[coreWord(hc, 0)], BigInt(a), `RUNNING actor ${a} missing from core ${hc}`);
      }
    }

    // 3. Linear message conservation & strict capability attenuation
    let inTransitCount = 0n;
    for (let m = 0; m < 16; m++) {
      if (refSched[msgWord(m, 0)] === 1n) {
        inTransitCount++;
        const src = refSched[msgWord(m, 1)];
        const mCap = refSched[msgWord(m, 7)];
        const sCap = refSched[actorWord(src, 7)];
        assert.ok(mCap <= 0x1fn && (mCap & sCap) === mCap, `CAP ATTENUATION VIOLATION in msg slot ${m}`);
      }
    }
    let inboxSum = 0n;
    for (let a = 0; a < 16; a++) inboxSum += refSched[actorWord(a, 6)];
    assert.equal(inTransitCount, inboxSum, `LINEAR MSG CONSERVATION VIOLATION: inTransit=${inTransitCount} != inboxSum=${inboxSum}`);
  }

  function execChecked(op, arg, ioWords = []) {
    const useHiIo = (stats.total_calls & 1) === 1;
    refIo.fill(0n);
    for (let i = 0; i < ioWords.length; i++) refIo[i] = BigInt(ioWords[i]);

    preSchedSnap.set(refSched);
    preIoSnap.set(refIo);

    const dutIoView = syncToDut(useHiIo);
    const dutIoPtr = useHiIo ? ioGuard.hiPtr : ioGuard.loPtr;

    const prePreempts = refSched[2];
    const dutRc = kernelLib.symbols.os_smp_sched_exec(schedGuard.loPtr, dutIoPtr, op, arg);
    const expRc = refStep(refSched, refIo, op, arg);

    stats.total_calls++;
    if (useHiIo) stats.hi_guard_io_calls++;
    else stats.lo_guard_io_calls++;

    if (dutRc !== expRc) {
      stats.mismatches++;
      throw new Error(`RC mismatch at call #${stats.total_calls} op=${op} arg=${arg}: dut=${dutRc} exp=${expRc}`);
    }

    // Bit-exact comparison of ALL 512 u64 words (4,096 B) of %sched and ALL 8 u64 words (64 B) of %io
    for (let i = 0; i < SCHED_BYTES / 8; i++) {
      if (schedGuard.loView[i] !== refSched[i]) {
        stats.mismatches++;
        throw new Error(
          `%sched mismatch at word ${i} (byte ${i * 8}) call #${stats.total_calls} op=${op}: dut=${schedGuard.loView[i]} exp=${refSched[i]}`,
        );
      }
    }
    for (let i = 0; i < IO_BYTES / 8; i++) {
      if (dutIoView[i] !== refIo[i]) {
        stats.mismatches++;
        throw new Error(
          `%io mismatch at word ${i} call #${stats.total_calls} op=${op}: dut=${dutIoView[i]} exp=${refIo[i]}`,
        );
      }
    }

    // Fail-closed immutability check on every negative return
    if (dutRc < 0n) {
      for (let i = 0; i < SCHED_BYTES / 8; i++) {
        if (schedGuard.loView[i] !== preSchedSnap[i]) {
          stats.fail_closed_mutations++;
          throw new Error(`Fail-closed mutation in %sched word ${i} on rc=${dutRc}`);
        }
      }
      for (let i = 0; i < IO_BYTES / 8; i++) {
        if (dutIoView[i] !== preIoSnap[i]) {
          stats.fail_closed_mutations++;
          throw new Error(`Fail-closed mutation in %io word ${i} on rc=${dutRc}`);
        }
      }
      if (dutRc === ERR_CAP_DENIED) stats.err_cap_denied_30++;
      else if (dutRc === ERR_SMP_BAD_ARG) stats.err_bad_arg_50++;
      else if (dutRc === ERR_SMP_SLOT_BUSY) stats.err_slot_busy_51++;
      else if (dutRc === ERR_SMP_MAILBOX_FULL) stats.err_mailbox_full_52++;
      else if (dutRc === ERR_SMP_NO_MSG) stats.err_no_msg_53++;
      else if (dutRc === ERR_SMP_ACTOR_RUNNING) stats.err_actor_running_54++;
    } else {
      if (op === OP_SPAWN) stats.spawn_ok++;
      else if (op === OP_TICK) {
        stats.tick_ok++;
        if (refSched[2] > prePreempts) stats.preemptions_observed++;
      } else if (op === OP_SEND) stats.send_ok++;
      else if (op === OP_RECV) stats.recv_ok++;
      else if (op === OP_MIGRATE) stats.migrate_ok++;
    }

    checkSmpInvariants();
    return { rc: dutRc, io: BigUint64Array.from(refIo) };
  }

  const t0 = performance.now();
  try {
    // =========================================================================
    // Phase A: Directed Verification of Every SMP Actor Scheduler Invariant
    // =========================================================================

    // A1: Corrupted num_cores (0 and 5) fail closed with -50
    for (const badNc of [0n, 5n, 999n]) {
      resetWorld(badNc);
      assert.equal(execChecked(OP_SPAWN, 0n, [0, 0, 1, 5, 100, 0x1f]).rc, ERR_SMP_BAD_ARG);
      assert.equal(execChecked(OP_TICK, 0n).rc, ERR_SMP_BAD_ARG);
      assert.equal(execChecked(OP_MIGRATE, 0n, [0, 0]).rc, ERR_SMP_BAD_ARG);
    }

    // A2: 4-core setup + SPAWN_ACTOR bounds & slot-busy negative controls
    resetWorld(4n);
    assert.equal(execChecked(0n, 0n).rc, ERR_SMP_BAD_ARG);
    assert.equal(execChecked(6n, 0n).rc, ERR_SMP_BAD_ARG);
    assert.equal(execChecked(OP_SPAWN, 0n, [16, 0, 1, 5, 100, 0x1f]).rc, ERR_SMP_BAD_ARG); // actor >= 16
    assert.equal(execChecked(OP_SPAWN, 0n, [0, 4, 1, 5, 100, 0x1f]).rc, ERR_SMP_BAD_ARG); // core >= 4
    assert.equal(execChecked(OP_SPAWN, 0n, [0, 0, 4, 5, 100, 0x1f]).rc, ERR_SMP_BAD_ARG); // prio >= 4
    assert.equal(execChecked(OP_SPAWN, 0n, [0, 0, 1, 0, 100, 0x1f]).rc, ERR_SMP_BAD_ARG); // qb == 0
    assert.equal(execChecked(OP_SPAWN, 0n, [0, 0, 1, 1001, 100, 0x1f]).rc, ERR_SMP_BAD_ARG); // qb > 1000
    assert.equal(execChecked(OP_SPAWN, 0n, [0, 0, 1, 5, 0, 0x1f]).rc, ERR_SMP_BAD_ARG); // limit == 0
    assert.equal(execChecked(OP_SPAWN, 0n, [0, 0, 1, 5, 1000001, 0x1f]).rc, ERR_SMP_BAD_ARG); // limit > 1M
    assert.equal(execChecked(OP_SPAWN, 0n, [0, 0, 1, 5, 100, 0x20]).rc, ERR_SMP_BAD_ARG); // cap > 0x1F

    // Spawn 12 actors across 4 cores (3 actors per core, quantum=2, distinct cap masks)
    const capsByActor = [
      0x1fn, 0x0fn, 0x07n, // core 0: actors 0,1,2
      0x15n, 0x0an, 0x03n, // core 1: actors 3,4,5
      0x1cn, 0x11n, 0x05n, // core 2: actors 6,7,8
      0x1fn, 0x08n, 0x01n, // core 3: actors 9,10,11
    ];
    for (let a = 0; a < 12; a++) {
      const c = Math.floor(a / 3);
      assert.equal(execChecked(OP_SPAWN, 0n, [a, c, a % 4, 2, 1000, capsByActor[a]]).rc, 0n);
    }
    assert.equal(refSched[5], 12n);
    // Duplicate spawn into occupied slot -> -51
    assert.equal(execChecked(OP_SPAWN, 0n, [0, 0, 0, 2, 100, 0x01]).rc, ERR_SMP_SLOT_BUSY);

    // A3: 4-Core Simultaneous APIC Timer Preemption & Round-Robin Fairness
    // Run 12 ticks on each core simultaneously (interleaved 0,1,2,3):
    // With 3 actors per core and quantum=2, each actor must be picked cleanly in round-robin order!
    const coreHistory = [[], [], [], []];
    for (let round = 0; round < 13; round++) {
      for (let c = 0; c < 4; c++) {
        const res = execChecked(OP_TICK, BigInt(c));
        assert.equal(res.rc, 0n);
        const sel = Number(res.io[4]);
        // Strict per-core shard isolation: core c ONLY runs actors in [3c, 3c+2]
        assert.ok(sel >= 3 * c && sel < 3 * c + 3, `Core ${c} ran foreign actor ${sel}!`);
        coreHistory[c].push(sel);
      }
    }
    // Verify exact round-robin fairness on every core:
    // Tick 0: a0 (q=2), Tick 1: a0 (q=1), Tick 2: preempt a0 -> a1 (q=2), Tick 3: a1 (q=1),
    // Tick 4: preempt a1 -> a2 (q=2), Tick 5: a2 (q=1), Tick 6: preempt a2 -> a0 (q=2)...
    for (let c = 0; c < 4; c++) {
      const b = 3 * c;
      assert.deepEqual(coreHistory[c], [b, b, b + 1, b + 1, b + 2, b + 2, b, b, b + 1, b + 1, b + 2, b + 2, b]);
      stats.rr_fairness_checks++;
    }
    // Currently RUNNING: core 0 -> 0, core 1 -> 3, core 2 -> 6, core 3 -> 9

    // A4: Cross-Core Linear Message Send/Receive + Cap Attenuation + Zero Double-Delivery
    // Capability escalation rejection (-30): actor 2 has caps=0x07, try delegating 0x08 (bit 3 missing)
    assert.equal(execChecked(OP_SEND, 0n, [2, 3, 0xaa, 111, 222, 0x08]).rc, ERR_CAP_DENIED);
    assert.equal(execChecked(OP_SEND, 0n, [0, 3, 0xaa, 111, 222, 0x20]).rc, ERR_CAP_DENIED);
    // Valid attenuated cross-core send: actor 0 (core 0, caps 0x1F) -> actor 3 (core 1, RUNNING), caps=0x05
    assert.equal(execChecked(OP_SEND, 0n, [0, 3, 0x1337, 0xdeadbeefn, 0xcafebaben, 0x05]).rc, 0n);
    // Actor 3 (RUNNING on core 1) receives linearly
    const rcv1 = execChecked(OP_RECV, 3n);
    assert.equal(rcv1.rc, 0n);
    assert.equal(rcv1.io[4], 0n); // src_actor
    assert.equal(rcv1.io[5], 0x1337n); // msg_tag
    assert.equal(rcv1.io[6], 0xdeadbeefn); // w0
    assert.equal(rcv1.io[7], 0xcafebaben); // w1
    // Zero double-delivery: second RECV MUST return -53 (ERR_SMP_NO_MSG)
    assert.equal(execChecked(OP_RECV, 3n).rc, ERR_SMP_NO_MSG);
    stats.double_deliveries_blocked++;
    // RECV on non-RUNNING actor (actor 1 is READY) -> -50
    assert.equal(execChecked(OP_RECV, 1n).rc, ERR_SMP_BAD_ARG);

    // WAITING_MSG -> READY wake-up test: place actor 12 in WAITING_MSG, send it a message
    assert.equal(execChecked(OP_SPAWN, 0n, [12, 2, 0, 2, 100, 0x03]).rc, 0n);
    refSched[actorWord(12, 0)] = ST_WAITING_MSG;
    assert.equal(execChecked(OP_SEND, 0n, [0, 12, 0x99, 1, 2, 0x01]).rc, 0n);
    assert.equal(refSched[actorWord(12, 0)], ST_READY, 'SEND must wake WAITING_MSG -> READY');
    stats.waiting_wakeups_observed++;

    // Fill all remaining 15 message slots (16 total) -> 17th send fails closed with -52
    for (let k = 0; k < 15; k++) {
      assert.equal(execChecked(OP_SEND, 0n, [0, 3, 100 + k, k, k * 7, 0x01]).rc, 0n);
    }
    assert.equal(execChecked(OP_SEND, 0n, [0, 3, 999, 0, 0, 0x01]).rc, ERR_SMP_MAILBOX_FULL);
    // Drain the 15 messages to actor 3 (FIFO order by lowest slot!)
    for (let k = 0; k < 15; k++) {
      const r = execChecked(OP_RECV, 3n);
      assert.equal(r.rc, 0n);
      assert.equal(r.io[5], BigInt(100 + k));
    }
    assert.equal(execChecked(OP_RECV, 3n).rc, ERR_SMP_NO_MSG);

    // A5: Live Actor-While-Running Migration Rejection (-54) & Safe READY Migration
    // Actor 0 is currently RUNNING on Core 0 -> migrate to Core 3 MUST fail with -54!
    assert.equal(execChecked(OP_MIGRATE, 0n, [0, 3]).rc, ERR_SMP_ACTOR_RUNNING);
    // Actor 1 is READY on Core 0 -> migrate to Core 3 MUST succeed (0)!
    assert.equal(execChecked(OP_MIGRATE, 0n, [1, 3]).rc, 0n);
    assert.equal(refSched[actorWord(1, 1)], 3n);
    // Verify Core 0 never picks migrated actor 1, while Core 3 picks actor 1!
    let core3SawActor1 = false;
    for (let t = 0; t < 16; t++) {
      const r0 = execChecked(OP_TICK, 0n);
      assert.notEqual(r0.io[4], 1n, 'Core 0 must NEVER run actor 1 after migration to Core 3!');
      const r3 = execChecked(OP_TICK, 3n);
      if (r3.io[4] === 1n) core3SawActor1 = true;
    }
    assert.ok(core3SawActor1, 'Core 3 must schedule migrated actor 1');

    // A6: Step-Limit Exhaustion
    resetWorld(4n);
    assert.equal(execChecked(OP_SPAWN, 0n, [0, 0, 0, 10, 4, 0x0f]).rc, 0n); // step_limit=4, qb=10
    assert.equal(execChecked(OP_TICK, 0n).io[4], 0n); // idle -> pick 0 (steps=0)
    assert.equal(execChecked(OP_TICK, 0n).io[4], 0n); // step 1
    assert.equal(execChecked(OP_TICK, 0n).io[4], 0n); // step 2
    assert.equal(execChecked(OP_TICK, 0n).io[4], 0n); // step 3
    const exhTick = execChecked(OP_TICK, 0n); // step 4 >= 4 -> EXHAUSTED, core goes IDLE!
    assert.equal(exhTick.rc, 0n);
    assert.equal(exhTick.io[4], IDLE);
    assert.equal(exhTick.io[5], 0n); // exhausted, not preempted
    assert.equal(refSched[actorWord(0, 0)], ST_EXHAUSTED);
    assert.equal(refSched[actorWord(0, 4)], 4n);
    stats.exhaustions_observed++;
    // Exhausted actor cannot be migrated (-50) and is never re-scheduled
    assert.equal(execChecked(OP_MIGRATE, 0n, [0, 1]).rc, ERR_SMP_BAD_ARG);
    assert.equal(execChecked(OP_TICK, 0n).io[4], IDLE);

    // =========================================================================
    // Phase B: Randomized 4-Core SMP Stress Fuzzing (Up to >= 10,000 Live Calls)
    // =========================================================================
    let rng = 0x534d50365f4e4f53n;
    const MASK64 = 0xffffffffffffffffn;
    function nextRand() {
      rng ^= (rng >> 12n) & MASK64;
      rng ^= (rng << 25n) & MASK64;
      rng ^= (rng >> 27n) & MASK64;
      return (rng * 0x2545f4914f6cdd1dn) & MASK64;
    }

    const TARGET_TOTAL_CALLS = 10000;
    let epoch = 0;
    while (stats.total_calls < TARGET_TOTAL_CALLS) {
      // Fresh 4-core scheduler epoch every ~500 calls to exercise spawn/exhaustion/migration lifecycles deeply
      const numCores = BigInt(1 + Number(nextRand() % 4n));
      resetWorld(numCores);
      epoch++;

      const epochBudget = Math.min(500, TARGET_TOTAL_CALLS - stats.total_calls);
      for (let step = 0; step < epochBudget && stats.total_calls < TARGET_TOTAL_CALLS; step++) {
        const pick = Number(nextRand() % 100n);
        if (pick < 14) {
          // SPAWN_ACTOR (mix valid & out-of-range)
          const aid = Number(nextRand() % 18n);
          const hc = Number(nextRand() % 5n);
          const prio = Number(nextRand() % 5n);
          const qb = Number(nextRand() % 6n); // includes 0 (invalid) and 1..5
          const slim = 3 + Number(nextRand() % 40n);
          const cap = Number(nextRand() % 35n); // includes 32..34 (invalid)
          execChecked(OP_SPAWN, 0n, [aid, hc, prio, qb, slim, cap]);
        } else if (pick < 52) {
          // APIC_TICK_PREEMPT across cores (plus occasional invalid core)
          const c = nextRand() % 20n === 0n ? numCores : nextRand() % numCores;
          const prevExh = countExhausted(refSched);
          execChecked(OP_TICK, c);
          if (countExhausted(refSched) > prevExh) stats.exhaustions_observed++;
        } else if (pick < 72) {
          // SEND_LINEAR_MSG (including valid attenuated + cap escalation attempts + WAITING_MSG wakeups)
          const src = Number(nextRand() % 17n);
          const dst = Number(nextRand() % 17n);
          const tag = nextRand() & 0xffffn;
          const w0 = nextRand();
          const w1 = nextRand();
          let dcap = nextRand() & 0x1fn;
          if (src < 16 && refSched[actorWord(src, 0)] !== ST_EMPTY && nextRand() % 3n !== 0n) {
            // 2/3 of sends pick a valid attenuated subset of src.cap_mask; 1/3 test potential escalation
            dcap = dcap & refSched[actorWord(src, 7)];
          }
          // Occasionally put a READY dst into WAITING_MSG to fuzz wake-ups
          if (dst < 16 && refSched[actorWord(dst, 0)] === ST_READY && nextRand() % 16n === 0n) {
            refSched[actorWord(dst, 0)] = ST_WAITING_MSG;
          }
          const wasWaiting = dst < 16 && refSched[actorWord(dst, 0)] === ST_WAITING_MSG;
          const r = execChecked(OP_SEND, 0n, [src, dst, tag, w0, w1, dcap]);
          if (r.rc === 0n && wasWaiting) stats.waiting_wakeups_observed++;
        } else if (pick < 88) {
          // RECV_LINEAR_MSG (prefer currently RUNNING actors, plus occasional non-running/invalid)
          let dst = nextRand() % 17n;
          if (nextRand() % 4n !== 0n) {
            const c = Number(nextRand() % numCores);
            const cur = refSched[coreWord(c, 0)];
            if (cur < 16n) dst = cur;
          }
          const r = execChecked(OP_RECV, dst);
          if (r.rc === 0n && nextRand() % 8n === 0n) {
            // Immediate second recv when inbox is now empty proves zero double-delivery
            if (refSched[actorWord(dst, 6)] === 0n && stats.total_calls < TARGET_TOTAL_CALLS) {
              assert.equal(execChecked(OP_RECV, dst).rc, ERR_SMP_NO_MSG);
              stats.double_deliveries_blocked++;
            }
          }
        } else {
          // MIGRATE_ACTOR_CORE (hits both READY migrations and RUNNING -54 rejections)
          const aid = Number(nextRand() % 17n);
          const newCore = Number(nextRand() % 5n);
          execChecked(OP_MIGRATE, 0n, [aid, newCore]);
        }
      }
    }

    // Sanity assertions that EVERY path was exercised thoroughly
    assert.equal(stats.total_calls, TARGET_TOTAL_CALLS);
    assert.equal(stats.mismatches, 0);
    assert.equal(stats.invariant_violations, 0);
    assert.equal(stats.fail_closed_mutations, 0);
    assert.ok(stats.spawn_ok >= 100, `Expected >=100 spawns, got ${stats.spawn_ok}`);
    assert.ok(stats.tick_ok >= 2000, `Expected >=2000 ticks, got ${stats.tick_ok}`);
    assert.ok(stats.preemptions_observed >= 200, `Expected >=200 preemptions, got ${stats.preemptions_observed}`);
    assert.ok(stats.exhaustions_observed >= 10, `Expected >=10 exhaustions, got ${stats.exhaustions_observed}`);
    assert.ok(stats.send_ok >= 200, `Expected >=200 sends, got ${stats.send_ok}`);
    assert.ok(stats.recv_ok >= 100, `Expected >=100 recvs, got ${stats.recv_ok}`);
    assert.ok(stats.migrate_ok >= 50, `Expected >=50 migrations, got ${stats.migrate_ok}`);
    assert.ok(stats.err_cap_denied_30 >= 20, `Expected >=20 cap rejections (-30), got ${stats.err_cap_denied_30}`);
    assert.ok(stats.err_actor_running_54 >= 20, `Expected >=20 running-migrate rejections (-54), got ${stats.err_actor_running_54}`);
    assert.ok(stats.err_mailbox_full_52 >= 1, `Expected >=1 mailbox-full (-52)`);
    assert.ok(stats.err_no_msg_53 >= 50, `Expected >=50 no-msg (-53)`);
    assert.ok(stats.err_slot_busy_51 >= 10, `Expected >=10 slot-busy (-51)`);
    assert.ok(stats.err_bad_arg_50 >= 50, `Expected >=50 bad-arg (-50)`);
    assert.ok(stats.waiting_wakeups_observed >= 5, `Expected >=5 WAITING_MSG wakeups`);
    assert.ok(stats.double_deliveries_blocked >= 10, `Expected >=10 zero-double-delivery checks`);

    const wallMs = Number((performance.now() - t0).toFixed(3));
    return {
      ...stats,
      epochs_executed: epoch,
      guard_pages_prot_none: true,
      sched_bytes: SCHED_BYTES,
      io_bytes: IO_BYTES,
      wall_ms: wallMs,
      ns_per_call_with_oracle: Number(((wallMs * 1e6) / stats.total_calls).toFixed(1)),
    };
  } finally {
    schedGuard.free();
    ioGuard.free();
    kernelLib.close();
    libc.close();
  }
}

function countExhausted(sched) {
  let n = 0;
  for (let a = 0; a < 16; a++) {
    if (sched[actorWord(a, 0)] === ST_EXHAUSTED) n++;
  }
  return n;
}

// ---------------------------------------------------------------------------
// Main Driver
// ---------------------------------------------------------------------------
function main() {
  const tStart = performance.now();
  assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `noble-lower not found at ${NOBLE_LOWER_BIN}`);
  assert.ok(fs.existsSync(NOBLE_PCC_BIN), `noble-pcc not found at ${NOBLE_PCC_BIN}`);
  assert.ok(fs.existsSync(SSA_PATH), `Missing ${SSA_PATH}`);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-nos6-run-'));
  try {
    // =========================================================================
    // Stage 1: Compile `kernels/os/os_smp_sched.nssa` via `noble-lower`
    // =========================================================================
    console.log('=== [Stage 1/3] Compile kernels/os/os_smp_sched.nssa via noble-lower compile-store-world ===');
    const elfPath = path.join(tmpDir, 'os_smp_sched.so');
    const witPath = path.join(tmpDir, 'os_smp_sched.witness.json');
    const binPath = path.join(tmpDir, 'os_smp_sched.bin');
    const compJsonPath = path.join(tmpDir, 'os_smp_sched.compile.json');

    const compRes = runCmd(NOBLE_LOWER_BIN, [
      'compile-store-world',
      '--ssa',
      SSA_PATH,
      '--out-elf',
      elfPath,
      '--out-witness',
      witPath,
      '--out-bin',
      binPath,
      '--out-json',
      compJsonPath,
    ]);
    assert.equal(compRes.status, 0, `compile-store-world failed:\n${compRes.stderr}\n${compRes.stdout}`);
    const comp = parseJsonStrict(fs.readFileSync(compJsonPath, 'utf8'), 'compile-store-world');
    assert.equal(comp.status, 'ok');
    assert.equal(comp.artifact.fn_name, 'os_smp_sched_exec');
    assert.equal(comp.artifact.call_site_count, 0);
    assert.ok(
      comp.artifact.linked_text_len <= MAX_CODE_BYTES,
      `linked_text_len ${comp.artifact.linked_text_len} > ${MAX_CODE_BYTES}`,
    );
    const binBytes = fs.readFileSync(binPath);
    assert.equal(binBytes.length, comp.artifact.linked_text_len);

    console.log(
      `  [PASS] os_smp_sched_exec: ${comp.artifact.linked_text_len} B .text (${comp.artifact.stmt_count} stmts, ${comp.artifact.num_slots} slots, stack=${comp.artifact.static_stack_bound_bytes} B) | raw_blake3=${comp.artifact.raw_linked_text_blake3} (${compRes.wall_ms} ms)`,
    );

    // =========================================================================
    // Stage 2: Formal PCC Verification + 1-Bit ELF Tamper Negative Control
    // =========================================================================
    let pccSummary = null;
    let tamperSummary = null;
    if (!SKIP_PCC) {
      console.log('=== [Stage 2/3] Formal PCC Proof (Lean 4.35 + nanoda_bin 8 MiB + leanchecker-paranoid --fresh) ===');
      const oleanDir = path.join(tmpDir, 'oleans');
      fs.mkdirSync(oleanDir, { recursive: true });
      const env = {
        ...process.env,
        PATH: `${LEAN_BIN_DIR}:${process.env.PATH || ''}`,
      };
      const pccRes = runCmd(
        NOBLE_PCC_BIN,
        [
          'verify-store-world-pcc',
          '--ssa',
          SSA_PATH,
          '--elf',
          elfPath,
          '--witness',
          witPath,
          '--proof-dir',
          PROOF_DIR,
          '--olean-dir',
          oleanDir,
          '--independent-kernel',
        ],
        { env },
      );
      assert.equal(pccRes.status, 0, `verify-store-world-pcc failed:\n${pccRes.stderr}\n${pccRes.stdout}`);
      const pcc = parseJsonStrict(pccRes.stdout, 'verify-store-world-pcc');
      assert.equal(pcc.verified, true);
      assert.equal(pcc.status, 'verified');
      assert.equal(pcc.linked_text_len, comp.artifact.linked_text_len);
      assert.equal(pcc.raw_linked_text_blake3, comp.artifact.raw_linked_text_blake3);
      assert.equal(pcc.verified_linked_text_hex, binBytes.toString('hex'));
      assert.equal(pcc.entry_pre_nonvacuous_verified, true);
      assert.equal(pcc.inclusive_resource_verified, true);
      for (const ax of pcc.axioms) {
        assert.ok(ALLOWED_AXIOMS.has(ax), `Forbidden axiom in PCC theorem: ${ax}`);
      }
      const ik = pcc.independent_kernel_recheck;
      assert.ok(ik, 'Missing independent_kernel_recheck');
      assert.equal(ik.nanoda_passed, true);
      assert.equal(ik.nanoda_stack_size_bytes, 8388608);
      assert.equal(ik.leanchecker_paranoid_passed, true);
      for (const ax of ik.axioms) {
        assert.ok(ALLOWED_AXIOMS.has(ax), `Forbidden axiom in independent kernel export: ${ax}`);
      }
      const baseOleanPins = pcc.authenticated_base_olean_pins || pcc.base_olean_pins || {};
      const baseOleanPinsCsv = Object.entries(baseOleanPins)
        .map(([k, v]) => `${k}=${v}`)
        .join(',');
      assert.ok(baseOleanPinsCsv.length > 0, 'Missing authenticated_base_olean_pins from PCC output');

      pccSummary = {
        verified: true,
        trust_model: pcc.trust_model,
        axioms: pcc.axioms,
        lean_ms: pcc.lean_ms,
        leanexport_ms: ik.leanexport_ms,
        nanoda_ms: ik.nanoda_ms,
        nanoda_declarations_checked: ik.nanoda_declarations_checked,
        nanoda_stack_size_bytes: ik.nanoda_stack_size_bytes,
        leanchecker_paranoid_ms: ik.leanchecker_paranoid_ms,
        exported_theorem_roots: ik.exported_theorem_roots,
        semantics_blake3: pcc.semantics_blake3,
        stmt_blake3: pcc.stmt_blake3,
        export_blake3: ik.export_blake3,
        elf_blake3: pcc.elf_blake3,
        wall_ms: pccRes.wall_ms,
      };
      console.log(
        `  [PASS] Lean=${pcc.lean_ms}ms | nanoda_bin=${ik.nanoda_ms}ms (${ik.nanoda_declarations_checked} decls, 8 MiB) | leanchecker-paranoid=${ik.leanchecker_paranoid_ms}ms | axioms=[${pcc.axioms.join(', ')}]`,
      );

      // Negative control: 1-bit tamper inside verified .text of ELF -> MUST fail closed with E_PCC_SW_BYTES_MISMATCH
      console.log('  [NC-1] Testing 1-bit ELF tamper negative control (expect E_PCC_SW_BYTES_MISMATCH)...');
      const elfBuf = Buffer.from(fs.readFileSync(elfPath));
      const textOff = elfBuf.indexOf(binBytes);
      assert.ok(textOff >= 0, 'Could not locate verified .text inside ELF');
      const tamperOff = textOff + 16;
      elfBuf[tamperOff] ^= 0x01;
      const badElfPath = path.join(tmpDir, 'os_smp_sched_tampered.so');
      fs.writeFileSync(badElfPath, elfBuf);

      const badRes = runCmd(
        NOBLE_PCC_BIN,
        [
          'verify-store-world-pcc',
          '--ssa',
          SSA_PATH,
          '--elf',
          badElfPath,
          '--witness',
          witPath,
          '--proof-dir',
          PROOF_DIR,
          '--olean-dir',
          oleanDir,
          '--require-pinned-oleans',
          '--expected-olean-blake3',
          baseOleanPinsCsv,
        ],
        { env },
      );
      assert.notEqual(badRes.status, 0, '1-bit tampered ELF MUST be rejected');
      const badJson = parseJsonStrict(badRes.stdout, 'NC-1 tampered ELF');
      assert.equal(badJson.verified, false);
      assert.equal(badJson.error_code, 'E_PCC_SW_BYTES_MISMATCH');
      tamperSummary = {
        id: 'nc1_elf_1bit_text_tamper',
        tampered_elf_offset: tamperOff,
        rejected: true,
        error_code: badJson.error_code,
        wall_ms: badRes.wall_ms,
      };
      console.log(`  [PASS] NC-1 rejected 1-bit ELF tamper with ${badJson.error_code} (${badRes.wall_ms} ms)`);
      assertNoOleansInProofDir();
    } else {
      console.log('=== [Stage 2/3] Skipped (--skip-pcc) ===');
    }

    // =========================================================================
    // Stage 3: Live AMD Zen 5 `bun:ffi` + `PROT_NONE` 10,000-Call Execution
    // =========================================================================
    console.log('=== [Stage 3/3] Live AMD Zen 5 bun:ffi PROT_NONE Execution (10,000 live calls) ===');
    const live = runZen5ProtNoneSuite(elfPath);
    console.log(
      `  [PASS] ${live.total_calls} live Zen 5 calls (0 mismatches, 0 SIGSEGV, 0 invariant violations) in ${live.wall_ms} ms | ` +
        `spawn=${live.spawn_ok} tick=${live.tick_ok} preempts=${live.preemptions_observed} exh=${live.exhaustions_observed} ` +
        `send=${live.send_ok} recv=${live.recv_ok} mig=${live.migrate_ok} | ` +
        `err[-30=${live.err_cap_denied_30}, -50=${live.err_bad_arg_50}, -51=${live.err_slot_busy_51}, -52=${live.err_mailbox_full_52}, -53=${live.err_no_msg_53}, -54=${live.err_actor_running_54}]`,
    );

    const receipt = {
      schema: 'noble-nos6-smp-actors-receipt/v1',
      milestone: 'NOS-6',
      status: 'passed',
      wall_ms: Number((performance.now() - tStart).toFixed(3)),
      kernel: {
        ssa_relpath: 'kernels/os/os_smp_sched.nssa',
        fn_name: comp.artifact.fn_name,
        c_lines: 0,
        clang_invocations: 0,
        linked_text_len: comp.artifact.linked_text_len,
        wx_rx_pages_4kib: Math.ceil(comp.artifact.linked_text_len / 4096),
        stmt_count: comp.artifact.stmt_count,
        num_slots: comp.artifact.num_slots,
        frame_bytes: comp.artifact.frame_bytes,
        static_stack_bound_bytes: comp.artifact.static_stack_bound_bytes,
        ssa_blake3: comp.artifact.ssa_blake3,
        raw_linked_text_blake3: comp.artifact.raw_linked_text_blake3,
        linked_text_blake3: comp.artifact.linked_text_blake3,
        compile_wall_ms: compRes.wall_ms,
      },
      formal_pcc: pccSummary,
      negative_controls: tamperSummary ? [tamperSummary] : [],
      live_zen5_prot_none: live,
    };

    if (!NO_WRITE_RECEIPT && !SKIP_PCC) {
      const serialized = JSON.stringify(receipt, null, 2) + '\n';
      for (const forbidden of ['/home/', '/Users/', '/tmp/']) {
        assert.ok(
          !serialized.includes(forbidden),
          `Receipt hygiene violation: found host-local path fragment "${forbidden}"`,
        );
      }
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, serialized);
      console.log(`Wrote verified receipt: ${path.relative(REPO_ROOT, RECEIPT_PATH)}`);
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
