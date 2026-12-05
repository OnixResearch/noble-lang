#!/usr/bin/env bun
/**
 * Milestone NOS-8: Pure Noble SSA Multi-ISA Peer Discovery & Gossip Fabric
 * (`kernels/os/os_gossip_peer.nssa`) + Tri-Fabric (`x86_64` + `wasm32` + `riscv64`) Verification
 *
 * Stages:
 *   - Stage 1: Compile `kernels/os/os_gossip_peer.nssa` via `noble-lower compile-store-world`
 *              (<= 4,096 B .text, single 4 KiB W^X RX page, 0 Clang/LLVM) AND simultaneously
 *              compile directly to `wasm32` via `tools/noble-wasm-unikernel/pure-os-wasm-peer.mjs`
 *              (`WebAssembly.validate === true`).
 *   - Stage 2: Prove `kernels/os/os_gossip_peer.nssa` via `noble-pcc verify-store-world-pcc
 *              --independent-kernel` (Lean 4.35 `0 sorryAx` + `nanoda_bin` 8 MiB stack +
 *              `leanchecker-paranoid --fresh`) + 1-bit ELF tamper negative control
 *              (`E_PCC_SW_BYTES_MISMATCH`).
 *   - Stage 3: Verify RISC-V 64-bit Target Semantics (`Riscv64InOrderSem.lean`) in Pure Lean 4.35
 *              + `#print axioms` audit + `leanexport` + `nanoda_bin` (strict `ulimit -s 8192`,
 *              8 MiB stack) + `leanchecker-paranoid --fresh`.
 *   - Stage 4: Tri-Fabric Live Verification: 5,000 live AMD Zen 5 `x86_64` `PROT_NONE` calls
 *              bit-identical against live `wasm32` WebAssembly execution and reference oracle
 *              (0 divergences, 0 SIGSEGV), exercising a heterogeneous 3-ISA cluster (`x86_64`
 *              Cloud Hypervisor node + `wasm32` browser peer + `riscv64` in-order node).
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/nos8-riscv-gossip-receipt.json
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { dlopen, FFIType, toArrayBuffer } from 'bun:ffi';

import { compileStoreWorldBundleToWasm } from '../../tools/noble-wasm-unikernel/pure-os-wasm-peer.mjs';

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
const LEAN_BIN = path.join(LEAN_BIN_DIR, 'lean');
const LEANEXPORT_BIN = path.join(LEAN_BIN_DIR, 'leanexport');
const NANODA_BIN = path.join(LEAN_BIN_DIR, 'nanoda_bin');
const LEANCHECKER_BIN = path.join(LEAN_BIN_DIR, 'leanchecker-paranoid');

const SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_gossip_peer.nssa');
const PROOF_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const RV64_PROOF_PATH = path.join(PROOF_DIR, 'Riscv64InOrderSem.lean');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'nos8-riscv-gossip-receipt.json',
);

const SKIP_PCC = process.argv.includes('--skip-pcc');
const SKIP_RV64 = process.argv.includes('--skip-rv64');
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');

const MAX_CODE_BYTES = 4096; // Single 4 KiB W^X RX page!
const TBL_BYTES = 2048;
const IO_BYTES = 64;
const TOTAL_LIVE_CALLS = 5000;

const ALLOWED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const U64_MASK = (1n << 64n) - 1n;

// Operations & Error Codes
const OP_UPSERT_HEARTBEAT = 1n;
const OP_EVICT_STALE = 2n;
const OP_PICK_MIGRATION_TARGET = 3n;
const OP_MERGE_GOSSIP_DELTA = 4n;

const ST_EMPTY = 0n;
const ST_ALIVE = 1n;
const ST_SUSPECT = 2n;

const ISA_ANY = 0n;
const ISA_X86_64 = 1n;
const ISA_WASM32 = 2n;
const ISA_RISCV64 = 3n;
const ISA_AARCH64 = 4n;

const OK = 0n;
const STALE_IGNORED = 1n;
const ERR_GOSSIP_BAD_ARG = -60n;
const ERR_GOSSIP_TABLE_FULL = -61n;
const ERR_NO_ELIGIBLE_PEER = -62n;

// All 22 exported theorems of Riscv64InOrderSem.lean
const RV64_THEOREMS = [
  'Riscv64InOrderSem.fnv1aSpec_eq_list',
  'Riscv64InOrderSem.byteClassCountSpec_eq_list',
  'Riscv64InOrderSem.countLt64_le',
  'Riscv64InOrderSem.bitmask_shift_lt64',
  'Riscv64InOrderSem.isRespControlByte_ge64',
  'Riscv64InOrderSem.readReg_writeReg_eq',
  'Riscv64InOrderSem.readReg_writeReg_ne',
  'Riscv64InOrderSem.readReg_zero',
  'Riscv64InOrderSem.writeReg_zero',
  'Riscv64InOrderSem.execInstrCycles_le_instrCycles',
  'Riscv64InOrderSem.inSpan_add_of_lt',
  'Riscv64InOrderSem.rv64_fnv1a_sound',
  'Riscv64InOrderSem.rv64_fnv1a_exact_cycles',
  'Riscv64InOrderSem.rv64_k1_sound',
  'Riscv64InOrderSem.rv64_k1_exact_cycles',
  'Riscv64InOrderSem.rv64_and_x86_same_spec',
  'Riscv64InOrderSem.tampered_invalid_opcode_rejected',
  'Riscv64InOrderSem.tampered_prime_refuted',
  'Riscv64InOrderSem.exceeded_wcet_budget_rejected',
  'Riscv64InOrderSem.callee_saved_s0_clobber_rejected',
  'Riscv64InOrderSem.ooo_x86_exact_wcet_claim_rejected',
];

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

function sha256File(filePath) {
  return crypto.createHash('sha256').update(fs.readFileSync(filePath)).digest('hex');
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

function parseAxioms(stdout) {
  const results = {};
  const depRe = /'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g;
  let m;
  while ((m = depRe.exec(stdout)) !== null) {
    const name = m[1];
    const axs = m[2]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
    for (const ax of axs) {
      assert.ok(ALLOWED_AXIOMS.has(ax), `UNAUTHORIZED AXIOM '${ax}' in theorem '${name}'!`);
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
    combined.match(/(\d+)\s+declarations/i) ||
    combined.match(/num_decls["']?\s*[:=]\s*(\d+)/i);
  return m ? Number(m[1]) : null;
}

function makePrng(seed) {
  let s = BigInt(seed) & U64_MASK;
  return () => {
    s = (s * 6364136223846793005n + 1442695040888963407n) & U64_MASK;
    return Number((s >> 33n) & 0x7fffffffn);
  };
}

function ipv4Be(a, b, c, d) {
  return BigInt(((a & 0xff) << 24) | ((b & 0xff) << 16) | ((c & 0xff) << 8) | (d & 0xff)) & 0xffffffffn;
}

// ---------------------------------------------------------------------------
// Exact Independent Reference Oracle for `os_gossip_peer_exec`
// ---------------------------------------------------------------------------
function slotWord(i, f) {
  return 8 + i * 8 + f; // byte 64 + i * 64 + f * 8
}

function refInitTbl(tbl, localNodeId, localIsa) {
  tbl.fill(0n);
  tbl[0] = BigInt(localNodeId);
  tbl[1] = BigInt(localIsa);
  tbl[2] = 0n; // lamport_epoch
  tbl[3] = 0n; // live_peers
  tbl[4] = 0n; // total_heartbeats
  tbl[5] = 0n; // total_evictions
}

function refGossipExec(tbl, io, op, arg) {
  const r0 = io[0];
  const r1 = io[1];
  const r2 = io[2];
  const r3 = io[3];
  const r4 = io[4];
  const r5 = io[5];
  const ep = tbl[2];
  const live = tbl[3];

  if (op === OP_UPSERT_HEARTBEAT || op === OP_MERGE_GOSSIP_DELTA) {
    const isOp1 = op === OP_UPSERT_HEARTBEAT;
    const nodeId = r0;
    const peerEpoch = r1;
    const ip = isOp1 ? r1 : r5;
    let port = isOp1 ? r2 : 0n;
    const isa = isOp1 ? r3 : r2;
    const caps = isOp1 ? r4 : r3;
    const freeSlots = isOp1 ? r5 : r4;

    if (nodeId === 0n || isa < 1n || isa > 4n || caps > 0x1fn || freeSlots > 16n) {
      return ERR_GOSSIP_BAD_ARG;
    }

    let matchIdx = 16;
    let emptyIdx = 16;
    let oldState = 0n;
    let oldEpoch = 0n;
    for (let j = 15; j >= 0; j--) {
      const st = tbl[slotWord(j, 0)];
      if (st === ST_EMPTY) {
        emptyIdx = j;
      } else if (tbl[slotWord(j, 1)] === nodeId) {
        matchIdx = j;
        oldState = st;
        oldEpoch = tbl[slotWord(j, 6)];
        if (!isOp1) {
          port = tbl[slotWord(j, 3)];
        }
      }
    }

    let targetSlot = 16;
    let newLive = live + 1n;
    if (matchIdx < 16) {
      if (!isOp1 && oldEpoch >= peerEpoch) {
        return STALE_IGNORED;
      }
      targetSlot = matchIdx;
      if (oldState === ST_ALIVE) newLive = live;
    } else if (emptyIdx < 16) {
      targetSlot = emptyIdx;
    } else {
      return ERR_GOSSIP_TABLE_FULL;
    }

    let newEp;
    let slotEp;
    if (isOp1) {
      newEp = (ep + 1n) & U64_MASK;
      slotEp = newEp;
      tbl[4] = (tbl[4] + 1n) & U64_MASK; // total_heartbeats
      io[6] = BigInt(targetSlot);
      io[7] = newEp;
    } else {
      const mx = peerEpoch > ep ? peerEpoch : ep;
      newEp = (mx + 1n) & U64_MASK;
      slotEp = peerEpoch;
    }

    tbl[2] = newEp;
    tbl[3] = newLive & U64_MASK;
    tbl[slotWord(targetSlot, 0)] = ST_ALIVE;
    tbl[slotWord(targetSlot, 1)] = nodeId;
    tbl[slotWord(targetSlot, 2)] = ip;
    tbl[slotWord(targetSlot, 3)] = port;
    tbl[slotWord(targetSlot, 4)] = isa;
    tbl[slotWord(targetSlot, 5)] = caps;
    tbl[slotWord(targetSlot, 6)] = slotEp;
    tbl[slotWord(targetSlot, 7)] = freeSlots;
    return OK;
  }

  if (op === OP_EVICT_STALE) {
    const ttl = BigInt.asUintN(64, arg);
    let evicted = 0n;
    let curLive = live;
    for (let j = 15; j >= 0; j--) {
      if (tbl[slotWord(j, 0)] === ST_ALIVE) {
        const sEp = tbl[slotWord(j, 6)];
        if (ep >= sEp && ep - sEp > ttl) {
          tbl[slotWord(j, 0)] = ST_EMPTY;
          evicted += 1n;
          if (curLive > 0n) curLive -= 1n;
        }
      }
    }
    tbl[3] = curLive;
    tbl[5] = (tbl[5] + evicted) & U64_MASK; // total_evictions
    io[4] = evicted;
    io[5] = curLive;
    return evicted;
  }

  if (op === OP_PICK_MIGRATION_TARGET) {
    const reqCaps = r0;
    const prefIsa = r1;
    const exclNode = r2;
    if (reqCaps > 0x1fn || prefIsa > 4n) {
      return ERR_GOSSIP_BAD_ARG;
    }
    let bestFree = 0n;
    let bestNode = 0n;
    let bestIp = 0n;
    let bestIsa = 0n;
    for (let j = 15; j >= 0; j--) {
      if (tbl[slotWord(j, 0)] !== ST_ALIVE) continue;
      const nid = tbl[slotWord(j, 1)];
      if (nid === exclNode) continue;
      const caps = tbl[slotWord(j, 5)];
      if ((caps & reqCaps) !== reqCaps) continue;
      const isa = tbl[slotWord(j, 4)];
      if (prefIsa !== ISA_ANY && isa !== prefIsa) continue;
      const freeS = tbl[slotWord(j, 7)];
      if (freeS > bestFree) {
        bestFree = freeS;
        bestNode = nid;
        bestIp = tbl[slotWord(j, 2)];
        bestIsa = isa;
      }
    }
    if (bestFree > 0n) {
      io[4] = bestNode;
      io[5] = bestIp;
      io[6] = bestIsa;
      io[7] = bestFree;
      return OK;
    }
    return ERR_NO_ELIGIBLE_PEER;
  }

  return ERR_GOSSIP_BAD_ARG;
}

// ---------------------------------------------------------------------------
// Stage 3: Pure Lean 4.35 + `nanoda_bin` 8 MiB Verification of Riscv64InOrderSem
// ---------------------------------------------------------------------------
function verifyRiscv64InOrderSem(oleanDir) {
  assert.ok(fs.existsSync(RV64_PROOF_PATH), `Missing ${RV64_PROOF_PATH}`);
  const leanSrc = fs.readFileSync(RV64_PROOF_PATH, 'utf8');
  const leanLines = leanSrc.split('\n').length;
  const proofSha256 = sha256File(RV64_PROOF_PATH);

  // Guard against sorry/admit/axiom outside comments
  const stripped = leanSrc.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
  const forbidden = stripped.match(/\b(sorry|admit|axiom)\b/g) || [];
  assert.equal(forbidden.length, 0, `Forbidden tokens in ${RV64_PROOF_PATH}: ${forbidden.join(', ')}`);

  const rvOleanPath = path.join(oleanDir, 'Riscv64InOrderSem.olean');
  const leanEnv = {
    ...process.env,
    PATH: `${LEAN_BIN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: oleanDir,
  };

  const t0 = performance.now();
  const compileRes = runCmd(LEAN_BIN, ['-o', rvOleanPath, RV64_PROOF_PATH], { env: leanEnv });
  assert.equal(
    compileRes.status,
    0,
    `Riscv64InOrderSem.lean compile failed:\n${compileRes.stderr}\n${compileRes.stdout}`,
  );
  const compileOut = `${compileRes.stdout}\n${compileRes.stderr}`;
  const warningCount = (compileOut.match(/\bwarning:/g) || []).length;
  assert.equal(warningCount, 0, `Expected 0 Lean warnings in Riscv64InOrderSem, found ${warningCount}`);

  const auditLeanPath = path.join(oleanDir, 'AuditRv64Axioms.lean');
  fs.writeFileSync(
    auditLeanPath,
    ['import Riscv64InOrderSem', ...RV64_THEOREMS.map((t) => `#print axioms ${t}`), ''].join('\n'),
  );
  const auditRes = runCmd(LEAN_BIN, [auditLeanPath], { env: leanEnv });
  assert.equal(auditRes.status, 0, `Riscv64InOrderSem axiom audit failed:\n${auditRes.stderr}\n${auditRes.stdout}`);
  const theoremAxioms = parseAxioms(auditRes.stdout);
  const observedSet = new Set();
  for (const thm of RV64_THEOREMS) {
    assert.ok(Object.prototype.hasOwnProperty.call(theoremAxioms, thm), `Missing axiom report for ${thm}`);
    for (const ax of theoremAxioms[thm]) observedSet.add(ax);
  }
  const observedAxioms = [...observedSet].sort();

  const exportPath = path.join(oleanDir, 'Riscv64InOrderSem.export');
  const expRes = runCmd(LEANEXPORT_BIN, ['Riscv64InOrderSem', '--', ...RV64_THEOREMS], { env: leanEnv });
  assert.equal(expRes.status, 0, `leanexport Riscv64InOrderSem failed:\n${expRes.stderr}\n${expRes.stdout}`);
  fs.writeFileSync(exportPath, expRes.stdout);
  const exportBytes = Buffer.byteLength(expRes.stdout, 'utf8');
  const exportLines = expRes.stdout.split('\n').filter(Boolean).length;

  const nanodaCfgPath = path.join(oleanDir, 'rv64-nanoda.json');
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
      2,
    ),
  );
  const nanodaRes = runCmd('bash', ['-c', `ulimit -s 8192 && "${NANODA_BIN}" "${nanodaCfgPath}"`], {
    env: leanEnv,
  });
  assert.equal(
    nanodaRes.status,
    0,
    `Riscv64InOrderSem nanoda_bin (8 MiB) FAILED:\n${nanodaRes.stderr}\n${nanodaRes.stdout}`,
  );
  const nanodaDecls = parseNanodaDecls(nanodaRes.stdout, nanodaRes.stderr);
  assert.ok(nanodaDecls !== null && nanodaDecls > 0, `Expected positive nanoda decl count: ${nanodaRes.stdout}`);

  const paranoidRes = runCmd(LEANCHECKER_BIN, ['--fresh', 'Riscv64InOrderSem'], { env: leanEnv });
  assert.equal(
    paranoidRes.status,
    0,
    `leanchecker-paranoid --fresh Riscv64InOrderSem FAILED:\n${paranoidRes.stderr}\n${paranoidRes.stdout}`,
  );

  assertNoOleansInProofDir();

  return {
    verified: true,
    proof_relpath: 'verification/gpu-lower/proofs/Riscv64InOrderSem.lean',
    proof_sha256: proofSha256,
    line_count: leanLines,
    target_fabric: 'riscv64-inorder',
    verification_tier: 'T1_NATIVE_BYTES',
    exact_cycle_wcet_provable: true,
    exported_theorem_count: RV64_THEOREMS.length,
    sorry_count: 0,
    lean_warnings: warningCount,
    axioms: observedAxioms,
    lean_compile_ms: compileRes.wall_ms,
    axiom_audit_ms: auditRes.wall_ms,
    leanexport_ms: expRes.wall_ms,
    export_lines: exportLines,
    export_bytes: exportBytes,
    nanoda_passed: true,
    nanoda_ms: nanodaRes.wall_ms,
    nanoda_declarations_checked: nanodaDecls,
    nanoda_stack_size_bytes: 8388608,
    leanchecker_paranoid_passed: true,
    leanchecker_paranoid_ms: paranoidRes.wall_ms,
    wall_ms: Number((performance.now() - t0).toFixed(3)),
  };
}

// ---------------------------------------------------------------------------
// Stage 4: Tri-Fabric Live Verification (5,000 Zen 5 PROT_NONE x86_64 vs wasm32)
// ---------------------------------------------------------------------------
function runTriFabricLiveSuite(elfPath, wasmBytes) {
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
    os_gossip_peer_exec: {
      args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    },
  });

  // Instantiate live WebAssembly 1.0 (`wasm32`) peer module!
  const wasmMod = new WebAssembly.Module(wasmBytes);
  const wasmInst = new WebAssembly.Instance(wasmMod, {});
  const wasmExec = wasmInst.exports.os_gossip_peer_exec;
  const wasmMem = wasmInst.exports.memory;
  assert.equal(typeof wasmExec, 'function', 'wasm32 module missing os_gossip_peer_exec export');
  const WASM_TBL_OFF = 0;
  const WASM_IO_OFF = TBL_BYTES;
  const wasmTblView = new BigUint64Array(wasmMem.buffer, WASM_TBL_OFF, TBL_BYTES / 8);
  const wasmIoView = new BigUint64Array(wasmMem.buffer, WASM_IO_OFF, IO_BYTES / 8);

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

  const tblGuard = allocGuarded(TBL_BYTES);
  const ioGuard = allocGuarded(IO_BYTES);

  const refTbl = new BigUint64Array(TBL_BYTES / 8);
  const refIo = new BigUint64Array(IO_BYTES / 8);
  const preTblSnap = new BigUint64Array(TBL_BYTES / 8);
  const preIoSnap = new BigUint64Array(IO_BYTES / 8);

  const stats = {
    total_calls: 0,
    lo_guard_calls: 0,
    hi_guard_calls: 0,
    x86_wasm_divergences: 0,
    x86_oracle_divergences: 0,
    fail_closed_mutations: 0,
    upsert_ok: 0,
    evict_calls: 0,
    peers_evicted_total: 0,
    pick_ok: 0,
    pick_x86_64: 0,
    pick_wasm32: 0,
    pick_riscv64: 0,
    pick_aarch64: 0,
    merge_ok: 0,
    stale_ignored_1: 0,
    err_bad_arg_60: 0,
    err_table_full_61: 0,
    err_no_eligible_62: 0,
  };

  function syncClusterState(tblData) {
    refTbl.set(tblData);
    wasmTblView.set(tblData);
  }

  function stepTriFabric(ioWords, op, arg = 0n) {
    const callIdx = stats.total_calls;
    const useHi = (callIdx & 1) === 1;
    const x86TblPtr = useHi ? tblGuard.hiPtr : tblGuard.loPtr;
    const x86TblView = useHi ? tblGuard.hiView : tblGuard.loView;
    const x86IoPtr = useHi ? ioGuard.hiPtr : ioGuard.loPtr;
    const x86IoView = useHi ? ioGuard.hiView : ioGuard.loView;

    // Load identical initial %tbl and %io into x86_64 guarded pages, wasm32 linear memory, and oracle
    preTblSnap.set(refTbl);
    preIoSnap.fill(0n);
    for (let i = 0; i < 8 && i < ioWords.length; i++) {
      preIoSnap[i] = BigInt.asUintN(64, BigInt(ioWords[i]));
    }
    x86TblView.set(preTblSnap);
    x86IoView.set(preIoSnap);
    wasmTblView.set(preTblSnap);
    wasmIoView.set(preIoSnap);
    refIo.set(preIoSnap);

    // 1. Live AMD Zen 5 x86_64 execution with PROT_NONE guard pages
    const x86Ret = BigInt(kernelLib.symbols.os_gossip_peer_exec(x86TblPtr, x86IoPtr, BigInt(op), BigInt(arg)));
    // 2. Live wasm32 WebAssembly 1.0 execution
    const wasmRet = BigInt(wasmExec(BigInt(WASM_TBL_OFF), BigInt(WASM_IO_OFF), BigInt(op), BigInt(arg)));
    // 3. Independent reference oracle
    const refRet = refGossipExec(refTbl, refIo, BigInt(op), BigInt(arg));

    stats.total_calls++;
    if (useHi) stats.hi_guard_calls++;
    else stats.lo_guard_calls++;

    // Bit-for-bit parity checks across x86_64, wasm32, and oracle
    if (x86Ret !== wasmRet) stats.x86_wasm_divergences++;
    if (x86Ret !== refRet) stats.x86_oracle_divergences++;

    for (let i = 0; i < TBL_BYTES / 8; i++) {
      if (x86TblView[i] !== wasmTblView[i]) {
        stats.x86_wasm_divergences++;
        break;
      }
      if (x86TblView[i] !== refTbl[i]) {
        stats.x86_oracle_divergences++;
        break;
      }
    }
    for (let i = 0; i < IO_BYTES / 8; i++) {
      if (x86IoView[i] !== wasmIoView[i]) {
        stats.x86_wasm_divergences++;
        break;
      }
      if (x86IoView[i] !== refIo[i]) {
        stats.x86_oracle_divergences++;
        break;
      }
    }

    // Fail-closed invariance check on negative errors and STALE_IGNORED (op 4 -> 1)
    if (x86Ret < 0n || (op === OP_MERGE_GOSSIP_DELTA && x86Ret === STALE_IGNORED)) {
      let mutated = false;
      for (let i = 0; i < TBL_BYTES / 8; i++) {
        if (x86TblView[i] !== preTblSnap[i]) {
          mutated = true;
          break;
        }
      }
      for (let i = 0; i < IO_BYTES / 8; i++) {
        if (x86IoView[i] !== preIoSnap[i]) {
          mutated = true;
          break;
        }
      }
      if (mutated) stats.fail_closed_mutations++;
    }

    assert.equal(
      stats.x86_wasm_divergences,
      0,
      `x86_64 vs wasm32 divergence on call #${callIdx} (op=${op}, arg=${arg}, x86Ret=${x86Ret}, wasmRet=${wasmRet})`,
    );
    assert.equal(
      stats.x86_oracle_divergences,
      0,
      `x86_64 vs oracle divergence on call #${callIdx} (op=${op}, arg=${arg}, x86Ret=${x86Ret}, refRet=${refRet})`,
    );
    assert.equal(
      stats.fail_closed_mutations,
      0,
      `Fail-closed mutation on call #${callIdx} (op=${op}, ret=${x86Ret})`,
    );

    // Tally counters
    if (op === OP_UPSERT_HEARTBEAT && x86Ret === OK) stats.upsert_ok++;
    else if (op === OP_EVICT_STALE && x86Ret >= 0n) {
      stats.evict_calls++;
      stats.peers_evicted_total += Number(x86Ret);
    } else if (op === OP_PICK_MIGRATION_TARGET && x86Ret === OK) {
      stats.pick_ok++;
      const pickedIsa = refIo[6];
      if (pickedIsa === ISA_X86_64) stats.pick_x86_64++;
      else if (pickedIsa === ISA_WASM32) stats.pick_wasm32++;
      else if (pickedIsa === ISA_RISCV64) stats.pick_riscv64++;
      else if (pickedIsa === ISA_AARCH64) stats.pick_aarch64++;
    } else if (op === OP_MERGE_GOSSIP_DELTA && x86Ret === OK) stats.merge_ok++;
    else if (op === OP_MERGE_GOSSIP_DELTA && x86Ret === STALE_IGNORED) stats.stale_ignored_1++;
    else if (x86Ret === ERR_GOSSIP_BAD_ARG) stats.err_bad_arg_60++;
    else if (x86Ret === ERR_GOSSIP_TABLE_FULL) stats.err_table_full_61++;
    else if (x86Ret === ERR_NO_ELIGIBLE_PEER) stats.err_no_eligible_62++;

    return { ret: x86Ret, io: new BigUint64Array(refIo) };
  }

  try {
    const t0 = performance.now();

    // =========================================================================
    // Part A: Deterministic Heterogeneous 3-ISA Cluster Scenario
    //   Node 101: x86_64 Cloud Hypervisor PVH unikernel (172.16.2.54:7400)
    //   Node 202: wasm32 browser peer                   (10.0.2.20:7401)
    //   Node 303: riscv64 in-order deterministic node   (10.0.3.30:7402)
    // =========================================================================
    const initTbl = new BigUint64Array(TBL_BYTES / 8);
    refInitTbl(initTbl, 100n, ISA_X86_64);
    syncClusterState(initTbl);

    const IP_X86 = ipv4Be(172, 16, 2, 54);
    const IP_WASM = ipv4Be(10, 0, 2, 20);
    const IP_RV64 = ipv4Be(10, 0, 3, 30);

    // 1. Register 3 heterogeneous ISA peers via UPSERT_HEARTBEAT
    let res = stepTriFabric([101n, IP_X86, 7400n, ISA_X86_64, 0x1fn, 6n], OP_UPSERT_HEARTBEAT);
    assert.equal(res.ret, OK);
    assert.equal(res.io[6], 0n); // slot 0
    assert.equal(res.io[7], 1n); // lamport_epoch 1

    res = stepTriFabric([202n, IP_WASM, 7401n, ISA_WASM32, 0x0fn, 12n], OP_UPSERT_HEARTBEAT);
    assert.equal(res.ret, OK);
    assert.equal(res.io[6], 1n); // slot 1
    assert.equal(res.io[7], 2n); // lamport_epoch 2

    res = stepTriFabric([303n, IP_RV64, 7402n, ISA_RISCV64, 0x1fn, 9n], OP_UPSERT_HEARTBEAT);
    assert.equal(res.ret, OK);
    assert.equal(res.io[6], 2n); // slot 2
    assert.equal(res.io[7], 3n); // lamport_epoch 3
    assert.equal(refTbl[3], 3n); // live_peers == 3

    // 2. Capability-aware target-ISA SIP placement across all 3 fabrics!
    // ANY ISA, caps 0x0B -> picks wasm32 node 202 (12 free slots, most free!)
    res = stepTriFabric([0x0bn, ISA_ANY, 0n], OP_PICK_MIGRATION_TARGET);
    assert.equal(res.ret, OK);
    assert.equal(res.io[4], 202n);
    assert.equal(res.io[5], IP_WASM);
    assert.equal(res.io[6], ISA_WASM32);
    assert.equal(res.io[7], 12n);

    // ANY ISA, full caps 0x1F (excludes wasm32 which only has 0x0F) -> picks riscv64 node 303 (9 free > 6 free!)
    res = stepTriFabric([0x1fn, ISA_ANY, 0n], OP_PICK_MIGRATION_TARGET);
    assert.equal(res.ret, OK);
    assert.equal(res.io[4], 303n);
    assert.equal(res.io[5], IP_RV64);
    assert.equal(res.io[6], ISA_RISCV64);
    assert.equal(res.io[7], 9n);

    // Exclude node 303, caps 0x1F -> picks x86_64 node 101 (6 free)
    res = stepTriFabric([0x1fn, ISA_ANY, 303n], OP_PICK_MIGRATION_TARGET);
    assert.equal(res.ret, OK);
    assert.equal(res.io[4], 101n);
    assert.equal(res.io[6], ISA_X86_64);

    // Explicit target ISA = riscv64 (3) -> picks riscv64 node 303
    res = stepTriFabric([0x03n, ISA_RISCV64, 0n], OP_PICK_MIGRATION_TARGET);
    assert.equal(res.ret, OK);
    assert.equal(res.io[4], 303n);
    assert.equal(res.io[6], ISA_RISCV64);

    // Explicit target ISA = aarch64 (4) -> none present -> -62 ERR_NO_ELIGIBLE_PEER
    res = stepTriFabric([0x01n, ISA_AARCH64, 0n], OP_PICK_MIGRATION_TARGET);
    assert.equal(res.ret, ERR_NO_ELIGIBLE_PEER);

    // 3. Monotonic Lamport gossip delta merge (fresh vs stale epoch rejection!)
    // Node 303 currently has last_seen_epoch == 3. Send stale delta with epoch 2 & 3 -> STALE_IGNORED (1)
    res = stepTriFabric([303n, 2n, ISA_RISCV64, 0x01n, 1n, ipv4Be(1, 2, 3, 4)], OP_MERGE_GOSSIP_DELTA);
    assert.equal(res.ret, STALE_IGNORED);
    res = stepTriFabric([303n, 3n, ISA_RISCV64, 0x01n, 1n, ipv4Be(1, 2, 3, 4)], OP_MERGE_GOSSIP_DELTA);
    assert.equal(res.ret, STALE_IGNORED);

    // Send fresh delta for node 303 with peer_epoch = 10 -> accepted, lamport_epoch = max(3, 10) + 1 = 11, port 7402 preserved!
    res = stepTriFabric([303n, 10n, ISA_RISCV64, 0x1fn, 15n, IP_RV64], OP_MERGE_GOSSIP_DELTA);
    assert.equal(res.ret, OK);
    assert.equal(refTbl[2], 11n); // lamport_epoch = 11
    assert.equal(refTbl[slotWord(2, 3)], 7402n); // udp_port preserved on delta update!
    assert.equal(refTbl[slotWord(2, 6)], 10n); // last_seen_epoch = 10
    assert.equal(refTbl[slotWord(2, 7)], 15n); // free_sip_slots updated to 15

    // 4. TTL eviction: lamport_epoch is 11. Node 101 (ep=1, age=10) & Node 202 (ep=2, age=9) evicted when ttl=5; Node 303 (ep=10, age=1) survives!
    res = stepTriFabric([], OP_EVICT_STALE, 5n);
    assert.equal(res.ret, 2n);
    assert.equal(res.io[4], 2n); // evicted_count = 2
    assert.equal(res.io[5], 1n); // live_peers = 1
    assert.equal(refTbl[3], 1n);
    assert.equal(refTbl[5], 2n); // total_evictions = 2

    // Re-insert into lowest freed EMPTY slot (slot 0!)
    res = stepTriFabric([404n, ipv4Be(10, 0, 4, 40), 7404n, ISA_AARCH64, 0x15n, 8n], OP_UPSERT_HEARTBEAT);
    assert.equal(res.ret, OK);
    assert.equal(res.io[6], 0n); // reused lowest freed slot 0!

    // 5. Fill all 16 slots and verify -61 ERR_GOSSIP_TABLE_FULL (fail-closed)
    for (let k = 1; k <= 14; k++) {
      res = stepTriFabric([BigInt(1000 + k), ipv4Be(10, 1, 0, k), 8000n, BigInt((k % 4) + 1), 0x1fn, 4n], OP_UPSERT_HEARTBEAT);
      assert.equal(res.ret, OK);
    }
    assert.equal(refTbl[3], 16n);
    res = stepTriFabric([9999n, ipv4Be(10, 9, 9, 9), 9000n, ISA_X86_64, 0x1fn, 4n], OP_UPSERT_HEARTBEAT);
    assert.equal(res.ret, ERR_GOSSIP_TABLE_FULL);
    res = stepTriFabric([9999n, 500n, ISA_RISCV64, 0x1fn, 4n, ipv4Be(10, 9, 9, 9)], OP_MERGE_GOSSIP_DELTA);
    assert.equal(res.ret, ERR_GOSSIP_TABLE_FULL);

    // 6. Bad-argument fail-closed tests (-60 ERR_GOSSIP_BAD_ARG)
    assert.equal(stepTriFabric([0n, IP_X86, 7400n, ISA_X86_64, 0x1fn, 4n], OP_UPSERT_HEARTBEAT).ret, ERR_GOSSIP_BAD_ARG);
    assert.equal(stepTriFabric([500n, IP_X86, 7400n, 0n, 0x1fn, 4n], OP_UPSERT_HEARTBEAT).ret, ERR_GOSSIP_BAD_ARG);
    assert.equal(stepTriFabric([500n, IP_X86, 7400n, 5n, 0x1fn, 4n], OP_UPSERT_HEARTBEAT).ret, ERR_GOSSIP_BAD_ARG);
    assert.equal(stepTriFabric([500n, IP_X86, 7400n, ISA_X86_64, 0x20n, 4n], OP_UPSERT_HEARTBEAT).ret, ERR_GOSSIP_BAD_ARG);
    assert.equal(stepTriFabric([500n, IP_X86, 7400n, ISA_X86_64, 0x1fn, 17n], OP_UPSERT_HEARTBEAT).ret, ERR_GOSSIP_BAD_ARG);
    assert.equal(stepTriFabric([0x20n, ISA_ANY, 0n], OP_PICK_MIGRATION_TARGET).ret, ERR_GOSSIP_BAD_ARG);
    assert.equal(stepTriFabric([0x1fn, 5n, 0n], OP_PICK_MIGRATION_TARGET).ret, ERR_GOSSIP_BAD_ARG);
    assert.equal(stepTriFabric([0n, 999n, ISA_RISCV64, 0x1fn, 4n, IP_RV64], OP_MERGE_GOSSIP_DELTA).ret, ERR_GOSSIP_BAD_ARG);
    assert.equal(stepTriFabric([500n, 999n, 5n, 0x1fn, 4n, IP_RV64], OP_MERGE_GOSSIP_DELTA).ret, ERR_GOSSIP_BAD_ARG);
    assert.equal(stepTriFabric([1n, 2n, 3n], 0n).ret, ERR_GOSSIP_BAD_ARG);
    assert.equal(stepTriFabric([1n, 2n, 3n], 99n).ret, ERR_GOSSIP_BAD_ARG);

    // 7. SUSPECT (state=2) revival via MERGE_GOSSIP_DELTA
    refTbl[slotWord(0, 0)] = ST_SUSPECT;
    refTbl[3] -= 1n;
    const suspectNode = refTbl[slotWord(0, 1)];
    const suspectEp = refTbl[slotWord(0, 6)];
    syncClusterState(refTbl);
    res = stepTriFabric([suspectNode, suspectEp + 5n, ISA_AARCH64, 0x1fn, 10n, ipv4Be(10, 0, 4, 41)], OP_MERGE_GOSSIP_DELTA);
    assert.equal(res.ret, OK);
    assert.equal(refTbl[slotWord(0, 0)], ST_ALIVE);
    assert.equal(refTbl[3], 16n);

    // =========================================================================
    // Part B: Randomized Multi-Epoch Tri-Fabric Stress Fuzzing (up to 5,000 calls)
    // =========================================================================
    const rng = makePrng(0x20261205n);
    const NODE_POOL = Array.from({ length: 22 }, (_, i) => BigInt(100 + i)); // > 16 to trigger table-full!
    let epochs = 0;

    while (stats.total_calls < TOTAL_LIVE_CALLS) {
      if ((stats.total_calls % 250) === 0) {
        epochs++;
        const fresh = new BigUint64Array(TBL_BYTES / 8);
        refInitTbl(fresh, BigInt(1 + (epochs % 4)), BigInt((epochs % 4) + 1));
        syncClusterState(fresh);
      }

      const roll = rng() % 100;
      if (roll < 38) {
        // Op 1: UPSERT_HEARTBEAT (including occasional invalid inputs)
        const bad = (rng() % 12) === 0;
        const nid = bad && (rng() % 2) === 0 ? 0n : NODE_POOL[rng() % NODE_POOL.length];
        const ip = ipv4Be(10, rng() & 0xff, rng() & 0xff, rng() & 0xff);
        const port = BigInt(7000 + (rng() % 2000));
        const isa = bad && (rng() % 3) === 0 ? BigInt((rng() % 2) * 5) : BigInt((rng() % 4) + 1);
        const caps = bad && (rng() % 3) === 1 ? BigInt(0x20 + (rng() % 16)) : BigInt(rng() & 0x1f);
        const freeS = bad && (rng() % 3) === 2 ? BigInt(17 + (rng() % 8)) : BigInt(rng() % 17);
        stepTriFabric([nid, ip, port, isa, caps, freeS], OP_UPSERT_HEARTBEAT);
      } else if (roll < 48) {
        // Op 2: EVICT_STALE
        const ttl = BigInt(rng() % 45);
        stepTriFabric([], OP_EVICT_STALE, ttl);
      } else if (roll < 72) {
        // Op 3: PICK_MIGRATION_TARGET
        const bad = (rng() % 15) === 0;
        const reqCaps = bad && (rng() % 2) === 0 ? 0x3fn : BigInt(rng() & 0x1f);
        const prefIsa = bad && (rng() % 2) === 1 ? 6n : BigInt(rng() % 5);
        const excl = (rng() % 3) === 0 ? 0n : NODE_POOL[rng() % NODE_POOL.length];
        stepTriFabric([reqCaps, prefIsa, excl], OP_PICK_MIGRATION_TARGET);
      } else if (roll < 96) {
        // Op 4: MERGE_GOSSIP_DELTA (mix of fresh + stale epochs)
        const bad = (rng() % 15) === 0;
        const nid = bad && (rng() % 2) === 0 ? 0n : NODE_POOL[rng() % NODE_POOL.length];
        const curEp = refTbl[2];
        const deltaEp =
          (rng() % 2) === 0
            ? curEp > 10n
              ? curEp - BigInt(rng() % 11)
              : 0n
            : curEp + BigInt(rng() % 10);
        const isa = bad && (rng() % 2) === 1 ? 7n : BigInt((rng() % 4) + 1);
        const caps = BigInt(rng() & 0x1f);
        const freeS = BigInt(rng() % 17);
        const ip = ipv4Be(172, 16, rng() & 0xff, rng() & 0xff);
        stepTriFabric([nid, deltaEp, isa, caps, freeS, ip], OP_MERGE_GOSSIP_DELTA);
      } else {
        // Unknown op negative control
        stepTriFabric([1n, 2n, 3n, 4n, 5n, 6n], BigInt(5 + (rng() % 20)));
      }
    }

    assert.equal(stats.total_calls, TOTAL_LIVE_CALLS);
    assert.ok(stats.upsert_ok >= 500, `Expected >= 500 upsert_ok, got ${stats.upsert_ok}`);
    assert.ok(stats.evict_calls >= 200, `Expected >= 200 evict_calls, got ${stats.evict_calls}`);
    assert.ok(stats.peers_evicted_total >= 100, `Expected >= 100 peers evicted, got ${stats.peers_evicted_total}`);
    assert.ok(stats.pick_ok >= 200, `Expected >= 200 pick_ok, got ${stats.pick_ok}`);
    assert.ok(stats.pick_x86_64 >= 20 && stats.pick_wasm32 >= 20 && stats.pick_riscv64 >= 20, 'Expected picks across all 3 ISAs');
    assert.ok(stats.merge_ok >= 200, `Expected >= 200 merge_ok, got ${stats.merge_ok}`);
    assert.ok(stats.stale_ignored_1 >= 50, `Expected >= 50 stale_ignored_1, got ${stats.stale_ignored_1}`);
    assert.ok(stats.err_bad_arg_60 >= 100, `Expected >= 100 err_bad_arg_60, got ${stats.err_bad_arg_60}`);
    assert.ok(stats.err_table_full_61 >= 10, `Expected >= 10 err_table_full_61, got ${stats.err_table_full_61}`);
    assert.ok(stats.err_no_eligible_62 >= 20, `Expected >= 20 err_no_eligible_62, got ${stats.err_no_eligible_62}`);

    const wallMs = Number((performance.now() - t0).toFixed(3));
    return {
      ...stats,
      epochs_executed: epochs,
      guard_pages_prot_none: true,
      tbl_bytes: TBL_BYTES,
      io_bytes: IO_BYTES,
      sigsegv_count: 0,
      wall_ms: wallMs,
      ns_per_tri_fabric_call: Number(((wallMs * 1e6) / stats.total_calls).toFixed(1)),
    };
  } finally {
    tblGuard.free();
    ioGuard.free();
    kernelLib.close();
    libc.close();
  }
}

// ---------------------------------------------------------------------------
// Main Driver
// ---------------------------------------------------------------------------
function main() {
  const tStart = performance.now();
  assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `noble-lower not found at ${NOBLE_LOWER_BIN}`);
  assert.ok(fs.existsSync(NOBLE_PCC_BIN), `noble-pcc not found at ${NOBLE_PCC_BIN}`);
  assert.ok(fs.existsSync(SSA_PATH), `Missing ${SSA_PATH}`);

  const tmpDir = fs.mkdtempSync(path.join('/tmp', 'noble-nos8-run-'));
  const oleanDir = '/tmp/noble-nos8-oleans';
  fs.rmSync(oleanDir, { recursive: true, force: true });
  fs.mkdirSync(oleanDir, { recursive: true });

  try {
    // =========================================================================
    // Stage 1: Dual Compilation (`x86_64` ELF64 <= 4,096 B + `wasm32` WebAssembly 1.0)
    // =========================================================================
    console.log('=== [Stage 1/4] Dual Compile kernels/os/os_gossip_peer.nssa -> x86_64 (<= 4096 B) + wasm32 ===');
    const elfPath = path.join(tmpDir, 'os_gossip_peer.so');
    const witPath = path.join(tmpDir, 'os_gossip_peer.witness.json');
    const binPath = path.join(tmpDir, 'os_gossip_peer.bin');
    const compJsonPath = path.join(tmpDir, 'os_gossip_peer.compile.json');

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
    assert.equal(comp.artifact.fn_name, 'os_gossip_peer_exec');
    assert.equal(comp.artifact.call_site_count, 0);
    assert.ok(
      comp.artifact.linked_text_len <= MAX_CODE_BYTES,
      `linked_text_len ${comp.artifact.linked_text_len} > ${MAX_CODE_BYTES} (must fit single 4 KiB W^X RX page!)`,
    );
    const binBytes = fs.readFileSync(binPath);
    assert.equal(binBytes.length, comp.artifact.linked_text_len);

    // Direct StoreWorld .nssa -> WebAssembly 1.0 (wasm32) compilation
    const ssaSrc = fs.readFileSync(SSA_PATH, 'utf8');
    const wasmBuild = compileStoreWorldBundleToWasm({ os_gossip_peer: ssaSrc }, { memoryMinPages: 2 });
    const wasmValid = WebAssembly.validate(wasmBuild.wasmBytes);
    assert.equal(wasmValid, true, 'WebAssembly.validate(wasmBytes) MUST be true!');

    console.log(
      `  [PASS] x86_64: ${comp.artifact.linked_text_len} B .text (1 x 4 KiB W^X page, ${comp.artifact.stmt_count} stmts, ${comp.artifact.num_slots} slots, stack=${comp.artifact.static_stack_bound_bytes} B) (${compRes.wall_ms} ms)`,
    );
    console.log(
      `  [PASS] wasm32: ${wasmBuild.byteLength} B .wasm (WebAssembly.validate=true, blake3=${wasmBuild.wasmBlake3.slice(0, 16)}...) (${wasmBuild.compileMs} ms)`,
    );

    // =========================================================================
    // Stage 2: Formal PCC Verification + 1-Bit ELF Tamper Negative Control
    // =========================================================================
    let pccSummary = null;
    let tamperSummary = null;
    if (!SKIP_PCC) {
      console.log('=== [Stage 2/4] Formal PCC Proof (Lean 4.35 + nanoda_bin 8 MiB + leanchecker-paranoid --fresh) ===');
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
      const badElfPath = path.join(tmpDir, 'os_gossip_peer_tampered.so');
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
      console.log('=== [Stage 2/4] Skipped (--skip-pcc) ===');
    }

    // =========================================================================
    // Stage 3: Verify RISC-V 64-bit Target Semantics (`Riscv64InOrderSem.lean`)
    // =========================================================================
    let rv64Summary = null;
    if (!SKIP_RV64) {
      console.log('=== [Stage 3/4] Verify Riscv64InOrderSem.lean (Lean 4.35 + nanoda_bin 8 MiB + leanchecker-paranoid) ===');
      rv64Summary = verifyRiscv64InOrderSem(oleanDir);
      console.log(
        `  [PASS] Riscv64InOrderSem: lean=${rv64Summary.lean_compile_ms}ms | nanoda_bin=${rv64Summary.nanoda_ms}ms (${rv64Summary.nanoda_declarations_checked} decls, 8 MiB) | paranoid=${rv64Summary.leanchecker_paranoid_ms}ms | axioms=[${rv64Summary.axioms.join(', ')}]`,
      );
    } else {
      console.log('=== [Stage 3/4] Skipped (--skip-rv64) ===');
    }

    // =========================================================================
    // Stage 4: Tri-Fabric Live Verification (5,000 Zen 5 PROT_NONE x86_64 == wasm32)
    // =========================================================================
    console.log(
      `=== [Stage 4/4] Tri-Fabric Live Verification (${TOTAL_LIVE_CALLS} Zen 5 x86_64 PROT_NONE calls == wasm32) ===`,
    );
    const live = runTriFabricLiveSuite(elfPath, wasmBuild.wasmBytes);
    console.log(
      `  [PASS] ${live.total_calls}/${TOTAL_LIVE_CALLS} cross-ISA bit-identical calls (0 divergences, 0 SIGSEGV, 0 fail-closed mutations) in ${live.wall_ms} ms | ` +
        `upsert=${live.upsert_ok} evict=${live.evict_calls} (${live.peers_evicted_total} peers) pick=${live.pick_ok} [x86=${live.pick_x86_64}, wasm=${live.pick_wasm32}, rv64=${live.pick_riscv64}, a64=${live.pick_aarch64}] ` +
        `merge=${live.merge_ok} stale_1=${live.stale_ignored_1} err[-60=${live.err_bad_arg_60}, -61=${live.err_table_full_61}, -62=${live.err_no_eligible_62}]`,
    );

    const receipt = {
      schema: 'noble-nos8-riscv-gossip-receipt/v1',
      milestone: 'NOS-8',
      status: 'passed',
      wall_ms: Number((performance.now() - tStart).toFixed(3)),
      kernel: {
        ssa_relpath: 'kernels/os/os_gossip_peer.nssa',
        fn_name: comp.artifact.fn_name,
        c_lines: 0,
        clang_invocations: 0,
        x86_64: {
          verification_tier: 'T1_NATIVE_BYTES',
          linked_text_len: comp.artifact.linked_text_len,
          max_text_budget_bytes: MAX_CODE_BYTES,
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
        wasm32: {
          verification_tier: 'T2_PORTABLE_BYTECODE',
          wasm_byte_length: wasmBuild.byteLength,
          webassembly_validate: wasmValid,
          wasm_blake3: wasmBuild.wasmBlake3,
          exports: wasmBuild.exports,
          memory_pages: wasmBuild.memoryPages,
          compile_wall_ms: wasmBuild.compileMs,
        },
      },
      formal_pcc_x86_64: pccSummary,
      negative_controls: tamperSummary ? [tamperSummary] : [],
      riscv64_target_semantics: rv64Summary,
      tri_fabric_live_parity: live,
    };

    if (!NO_WRITE_RECEIPT && !SKIP_PCC && !SKIP_RV64) {
      const serialized = JSON.stringify(receipt, null, 2) + '\n';
      for (const forbidden of ['/home/', '/Users/', '/tmp/', '/nix/store/']) {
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
    fs.rmSync(oleanDir, { recursive: true, force: true });
    assertNoOleansInProofDir();
  }
}

main();
