#!/usr/bin/env bun
/**
 * Round 6 Track 2: Proof-Carrying Runtime Specialization (`tools/noble-specialize/specialize.mjs`)
 *
 * Partially evaluates a declarative firewall / HTTP-port-ACL policy into a tight, zero-loop,
 * literal-immediate-constant Pure Noble SSA (`StoreWorld`) `.nssa` kernel (`spec_firewall_exec`),
 * compiles it directly to x86-64 ELF64 (`<= 4,096 B`, single 4 KiB hardware W^X RX page — zero C11,
 * zero Clang, zero `.ncore`), proves it end-to-end via `noble-pcc verify-store-world-pcc --independent-kernel`
 * (Lean 4.35 `0 sorryAx` + `nanoda_bin` 8 MiB stack + `leanchecker-paranoid --fresh`), and supports
 * atomic zero-restart W^X RX policy hot-swapping on live AMD Zen 5 silicon.
 *
 * Also generates an apples-to-apples unspecialized table-driven baseline (`generic_firewall_exec`)
 * sharing the exact same 4-argument System V AMD64 StoreWorld ABI for bit-identical differential
 * equivalence verification and live ns/packet speedup benchmarking.
 */

import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { CFunction, FFIType, dlopen, toArrayBuffer } from 'bun:ffi';

import { blake3Hex } from '../noble-spec-dossier/blake3.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

export const REPO_ROOT = path.resolve(__dirname, '..', '..');
export const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
export const PINNED_LEAN_BIN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';

export const PERMITTED_AXIOMS = Object.freeze(['propext', 'Classical.choice', 'Quot.sound']);
const PERMITTED_AXIOM_SET = new Set(PERMITTED_AXIOMS);
const TEXT_ENCODER = new TextEncoder();

export const ACTION = Object.freeze({
  ALLOW: 1,
  DROP: -30,
  RATE_LIMIT: -42,
});

export const PROTO = Object.freeze({
  ANY: 0,
  ICMP: 1,
  TCP: 6,
  UDP: 17,
});

export const TBL_BYTE_LEN = 1024;
export const PKT_BYTE_LEN = 64;
export const MAX_RULES = 8;
const U64_MASK = (1n << 64n) - 1n;

/**
 * Policy v1: 8-rule enterprise edge firewall / HTTP-port ACL policy.
 */
export const POLICY_V1 = Object.freeze({
  name: 'edge-http-acl-v1',
  version: 1,
  default_action: ACTION.DROP,
  rules: Object.freeze([
    {
      id: 1,
      name: 'allow_public_https',
      proto: PROTO.TCP,
      dst_port: 443,
      src_prefix: 0x00000000,
      src_mask: 0x00000000,
      action: ACTION.ALLOW,
    },
    {
      id: 2,
      name: 'allow_internal_http',
      proto: PROTO.TCP,
      dst_port: 80,
      src_prefix: 0x0a000000, // 10.0.0.0/8
      src_mask: 0xff000000,
      action: ACTION.ALLOW,
    },
    {
      id: 3,
      name: 'ratelimit_external_http',
      proto: PROTO.TCP,
      dst_port: 80,
      src_prefix: 0x00000000,
      src_mask: 0x00000000,
      action: ACTION.RATE_LIMIT,
    },
    {
      id: 4,
      name: 'allow_admin_ssh',
      proto: PROTO.TCP,
      dst_port: 22,
      src_prefix: 0xc0a80100, // 192.168.1.0/24
      src_mask: 0xffffff00,
      action: ACTION.ALLOW,
    },
    {
      id: 5,
      name: 'drop_external_ssh',
      proto: PROTO.TCP,
      dst_port: 22,
      src_prefix: 0x00000000,
      src_mask: 0x00000000,
      action: ACTION.DROP,
    },
    {
      id: 6,
      name: 'allow_internal_dns',
      proto: PROTO.UDP,
      dst_port: 53,
      src_prefix: 0x0a000000, // 10.0.0.0/8
      src_mask: 0xff000000,
      action: ACTION.ALLOW,
    },
    {
      id: 7,
      name: 'drop_redis_exposure',
      proto: PROTO.TCP,
      dst_port: 6379,
      src_prefix: 0x00000000,
      src_mask: 0x00000000,
      action: ACTION.DROP,
    },
    {
      id: 8,
      name: 'ratelimit_dmz_icmp',
      proto: PROTO.ICMP,
      dst_port: 0, // wildcard port
      src_prefix: 0xac100000, // 172.16.0.0/16
      src_mask: 0xffff0000,
      action: ACTION.RATE_LIMIT,
    },
  ]),
});

/**
 * Policy v2 (Live Hot-Swap Update):
 * - Rule 1: Emergency DDoS block on 203.0.113.0/24 (any proto, any port -> DROP)
 * - Rule 2: Allow internal TCP:8080 (10.0.0.0/8 -> ALLOW) — previously dropped by default in v1
 * - Rule 3: Allow public HTTPS (TCP:443 -> ALLOW)
 * - Rule 4: Allow internal HTTP (TCP:80 from 10.0.0.0/8 -> ALLOW)
 * - Rule 5: Hard-block external HTTP (TCP:80 -> DROP; upgraded from RATE_LIMIT in v1)
 * - Rule 6: Allow admin SSH (TCP:22 from 192.168.1.0/24 -> ALLOW)
 * - Rule 7: Allow internal DNS (UDP:53 from 10.0.0.0/8 -> ALLOW)
 * - Rule 8: Rate-limit internal Redis diagnostics (TCP:6379 from 10.0.0.0/8 -> RATE_LIMIT)
 */
export const POLICY_V2 = Object.freeze({
  name: 'edge-http-acl-v2-hotswap',
  version: 2,
  default_action: ACTION.DROP,
  rules: Object.freeze([
    {
      id: 1,
      name: 'emergency_block_203_0_113_24',
      proto: PROTO.ANY,
      dst_port: 0,
      src_prefix: 0xcb007100, // 203.0.113.0/24
      src_mask: 0xffffff00,
      action: ACTION.DROP,
    },
    {
      id: 2,
      name: 'allow_internal_http_alt_8080',
      proto: PROTO.TCP,
      dst_port: 8080,
      src_prefix: 0x0a000000, // 10.0.0.0/8
      src_mask: 0xff000000,
      action: ACTION.ALLOW,
    },
    {
      id: 3,
      name: 'allow_public_https',
      proto: PROTO.TCP,
      dst_port: 443,
      src_prefix: 0x00000000,
      src_mask: 0x00000000,
      action: ACTION.ALLOW,
    },
    {
      id: 4,
      name: 'allow_internal_http',
      proto: PROTO.TCP,
      dst_port: 80,
      src_prefix: 0x0a000000,
      src_mask: 0xff000000,
      action: ACTION.ALLOW,
    },
    {
      id: 5,
      name: 'drop_external_http',
      proto: PROTO.TCP,
      dst_port: 80,
      src_prefix: 0x00000000,
      src_mask: 0x00000000,
      action: ACTION.DROP,
    },
    {
      id: 6,
      name: 'allow_admin_ssh',
      proto: PROTO.TCP,
      dst_port: 22,
      src_prefix: 0xc0a80100,
      src_mask: 0xffffff00,
      action: ACTION.ALLOW,
    },
    {
      id: 7,
      name: 'allow_internal_dns',
      proto: PROTO.UDP,
      dst_port: 53,
      src_prefix: 0x0a000000,
      src_mask: 0xff000000,
      action: ACTION.ALLOW,
    },
    {
      id: 8,
      name: 'ratelimit_internal_redis_diag',
      proto: PROTO.TCP,
      dst_port: 6379,
      src_prefix: 0x0a000000,
      src_mask: 0xff000000,
      action: ACTION.RATE_LIMIT,
    },
  ]),
});

/* =========================================================================
 * Utilities: Toolchain Resolution, Hashing, Axiom Checking
 * ========================================================================= */

export function resolveNobleBin(name) {
  const envKey = `${name.toUpperCase().replace(/-/g, '_')}_BIN`;
  const candidates = [
    process.env[envKey],
    process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', name) : null,
    path.join(REPO_ROOT, 'target', 'release', name),
    path.join(os.homedir(), '.cargo-target', 'release', name),
  ].filter(Boolean);
  for (const p of candidates) {
    if (fs.existsSync(p)) return p;
  }
  throw new Error(`Missing release binary \`${name}\` (checked ${candidates.join(', ')})`);
}

export function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    cwd: opts.cwd || REPO_ROOT,
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 900_000,
    env: {
      ...process.env,
      PATH: `${PINNED_LEAN_BIN_DIR}:${process.env.PATH || ''}`,
      ...(opts.extraEnv || {}),
    },
  });
  return {
    status: res.status ?? -1,
    signal: res.signal || null,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    wall_ms: Number((performance.now() - t0).toFixed(3)),
  };
}

export function assertPureAxioms(axioms, label = 'pcc') {
  assert.ok(Array.isArray(axioms), `${label}: axioms must be an array`);
  for (const ax of axioms) {
    assert.ok(PERMITTED_AXIOM_SET.has(ax), `${label}: forbidden axiom '${ax}'`);
  }
}

export function canonicalJson(value) {
  if (value === null || typeof value !== 'object') {
    return JSON.stringify(value);
  }
  if (Array.isArray(value)) {
    return `[${value.map((v) => canonicalJson(v)).join(',')}]`;
  }
  const keys = Object.keys(value).sort();
  return `{${keys.map((k) => `${JSON.stringify(k)}:${canonicalJson(value[k])}`).join(',')}}`;
}

export function computePolicyBlake3(policy) {
  return blake3Hex(TEXT_ENCODER.encode(`noble-firewall-policy/v1\0${canonicalJson(policy)}`));
}

export function computeNssaBlake3(nssaSource) {
  return blake3Hex(TEXT_ENCODER.encode(nssaSource));
}

function fmtHexU32(val) {
  const u = val >>> 0;
  return `0x${u.toString(16).toUpperCase()}`;
}

/* =========================================================================
 * StoreWorld Memory Layout & JS Reference Oracle
 * ========================================================================= */

/**
 * Initialize `%tbl` (1024 B) with policy header and rule table slots [64..576).
 * Header:
 *   [0..8)   policy_version
 *   [8..16)  rule_count
 *   [16..24) default_action (i64)
 *   [24..32) pkts_processed
 *   [32..40) pkts_allowed
 *   [40..48) pkts_dropped
 *   [48..56) pkts_ratelim
 *   [56..64) last_matched_id
 * Rules [64..576): 8 x 64 B (`base = 64 + i * 64`):
 *   +0  proto
 *   +8  dst_port
 *   +16 src_prefix
 *   +24 src_mask
 *   +32 action (i64)
 *   +40 rule_id
 */
export function initRuleTableBuffer(tblU8, policy) {
  assert.equal(tblU8.length, TBL_BYTE_LEN);
  assert.ok(policy.rules.length <= MAX_RULES, `policy exceeds MAX_RULES=${MAX_RULES}`);
  tblU8.fill(0);
  const dv = new DataView(tblU8.buffer, tblU8.byteOffset, tblU8.byteLength);
  dv.setBigUint64(0, BigInt(policy.version), true);
  dv.setBigUint64(8, BigInt(policy.rules.length), true);
  dv.setBigInt64(16, BigInt(policy.default_action), true);
  for (let i = 0; i < policy.rules.length; i++) {
    const r = policy.rules[i];
    const base = 64 + i * 64;
    dv.setBigUint64(base + 0, BigInt(r.proto >>> 0), true);
    dv.setBigUint64(base + 8, BigInt(r.dst_port >>> 0), true);
    dv.setBigUint64(base + 16, BigInt((r.src_prefix & r.src_mask) >>> 0), true);
    dv.setBigUint64(base + 24, BigInt(r.src_mask >>> 0), true);
    dv.setBigInt64(base + 32, BigInt(r.action), true);
    dv.setBigUint64(base + 40, BigInt(r.id >>> 0), true);
  }
}

export function writePacketBuffer(pktU8, { proto, dst_port, src_ip, pkt_len = 64 }) {
  assert.equal(pktU8.length, PKT_BYTE_LEN);
  pktU8.fill(0);
  const dv = new DataView(pktU8.buffer, pktU8.byteOffset, pktU8.byteLength);
  dv.setBigUint64(0, BigInt(proto >>> 0), true);
  dv.setBigUint64(8, BigInt(dst_port >>> 0), true);
  dv.setBigUint64(16, BigInt(src_ip >>> 0), true);
  dv.setBigUint64(24, BigInt(pkt_len >>> 0), true);
}

/**
 * Pure JS Reference Oracle matching both `spec_firewall_exec` and `generic_firewall_exec`
 * bit-for-bit across return value, `%tbl` stats, and `%pkt` outputs.
 */
export function evalPolicyOracle(policy, tblU8, pktU8) {
  const tblDv = new DataView(tblU8.buffer, tblU8.byteOffset, tblU8.byteLength);
  const pktDv = new DataView(pktU8.buffer, pktU8.byteOffset, pktU8.byteLength);

  const proto = pktDv.getBigUint64(0, true);
  const dstPort = pktDv.getBigUint64(8, true);
  const srcIp = pktDv.getBigUint64(16, true);

  let verdict = BigInt(policy.default_action);
  let matchedId = 0n;

  for (const r of policy.rules) {
    const pOk = r.proto === 0 || proto === BigInt(r.proto >>> 0);
    const ptOk = r.dst_port === 0 || dstPort === BigInt(r.dst_port >>> 0);
    const mask = BigInt(r.src_mask >>> 0);
    const prefix = BigInt((r.src_prefix & r.src_mask) >>> 0);
    const ipOk = (srcIp & mask) === prefix;
    if (pOk && ptOk && ipOk) {
      verdict = BigInt(r.action);
      matchedId = BigInt(r.id >>> 0);
      break;
    }
  }

  // Update stats in %tbl
  tblDv.setBigUint64(24, (tblDv.getBigUint64(24, true) + 1n) & U64_MASK, true);
  if (verdict === BigInt(ACTION.ALLOW)) {
    tblDv.setBigUint64(32, (tblDv.getBigUint64(32, true) + 1n) & U64_MASK, true);
  } else if (verdict === BigInt(ACTION.RATE_LIMIT)) {
    tblDv.setBigUint64(48, (tblDv.getBigUint64(48, true) + 1n) & U64_MASK, true);
  } else {
    tblDv.setBigUint64(40, (tblDv.getBigUint64(40, true) + 1n) & U64_MASK, true);
  }
  tblDv.setBigUint64(56, matchedId, true);

  // Write outputs in %pkt
  pktDv.setBigInt64(32, verdict, true);
  pktDv.setBigUint64(40, matchedId, true);
  return verdict;
}

/* =========================================================================
 * Partial Evaluator: Declarative Policy -> Specialized Zero-Loop `.nssa`
 * ========================================================================= */

/**
 * Partially evaluates a declarative firewall policy into a zero-loop, literal-immediate-constant
 * StoreWorld `.nssa` kernel (`spec_firewall_exec`).
 *
 * Partial evaluation optimizations applied:
 *   1. Loop unrolling & elimination: 0 `for` loops (vs `for %i in 0..%rule_count` in generic).
 *   2. Rule-table load elimination: 0 memory reads from `%tbl[64..576)` (all 6 fields/rule folded into immediates).
 *   3. Wildcard check elimination: rules with `proto==0`, `dst_port==0`, or `src_mask==0` emit 0 instructions for those fields.
 *   4. Short-circuit decision chain: nested `if/else` returns immediately on first match without evaluating remaining rules.
 */
export function specializePolicyToNssa(policy, fnName = 'spec_firewall_exec') {
  assert.ok(Array.isArray(policy.rules) && policy.rules.length > 0 && policy.rules.length <= MAX_RULES);

  let wildcardChecksEliminated = 0;
  let immediateComparisonsEmitted = 0;
  const tableMemLoadsEliminated = policy.rules.length * 6;

  const lines = [];
  lines.push(`// Proof-Carrying Runtime-Specialized Firewall Kernel: ${fnName}`);
  lines.push(`// Policy: ${policy.name} (version=${policy.version}, rules=${policy.rules.length})`);
  lines.push(`// Zero loops, zero rule-table memory loads, wildcard checks partially evaluated away.`);
  lines.push(`@pre writable_const 0 ${TBL_BYTE_LEN}`);
  lines.push(`@pre writable_const 1 ${PKT_BYTE_LEN}`);
  lines.push(`fn ${fnName}(buf.u8 %tbl, buf.u8 %pkt, %op: i64, %arg: i64) -> i64 {`);
  lines.push(`  %c0 = const 0`);
  lines.push(`  %c1 = const 1`);
  lines.push(`  %c8 = const 8`);
  lines.push(`  %c16 = const 16`);
  lines.push(`  %c24 = const 24`);
  lines.push(`  %c32 = const 32`);
  lines.push(`  %c40 = const 40`);
  lines.push(`  %c48 = const 48`);
  lines.push(`  %c56 = const 56`);
  lines.push(`  %act_allow = const ${ACTION.ALLOW}`);
  lines.push(`  %act_rl = const ${ACTION.RATE_LIMIT}`);
  lines.push(`  %proto = buf.load.u64 %pkt, %c0`);
  lines.push(`  %dst_port = buf.load.u64 %pkt, %c8`);
  lines.push(`  %src_ip = buf.load.u64 %pkt, %c16`);
  lines.push(`  let mut %verdict = const ${policy.default_action}`);
  lines.push(`  let mut %matched_id = copy %c0`);

  function emitRuleChain(idx, indent) {
    if (idx >= policy.rules.length) {
      return;
    }
    const r = policy.rules[idx];
    const condVars = [];

    if (r.proto !== 0) {
      lines.push(`${indent}%r${idx}_p = i64.eq %proto, ${r.proto >>> 0}`);
      condVars.push(`%r${idx}_p`);
      immediateComparisonsEmitted += 1;
    } else {
      wildcardChecksEliminated += 1;
    }

    if (r.dst_port !== 0) {
      lines.push(`${indent}%r${idx}_pt = i64.eq %dst_port, ${r.dst_port >>> 0}`);
      condVars.push(`%r${idx}_pt`);
      immediateComparisonsEmitted += 1;
    } else {
      wildcardChecksEliminated += 1;
    }

    if ((r.src_mask >>> 0) !== 0) {
      const maskHex = fmtHexU32(r.src_mask >>> 0);
      const prefHex = fmtHexU32((r.src_prefix & r.src_mask) >>> 0);
      lines.push(`${indent}%r${idx}_m = const ${maskHex}`);
      lines.push(`${indent}%r${idx}_pf = const ${prefHex}`);
      lines.push(`${indent}%r${idx}_ipm = i64.and %src_ip, %r${idx}_m`);
      lines.push(`${indent}%r${idx}_ip = i64.eq %r${idx}_ipm, %r${idx}_pf`);
      condVars.push(`%r${idx}_ip`);
      immediateComparisonsEmitted += 1;
    } else {
      wildcardChecksEliminated += 1;
    }

    if (condVars.length === 0) {
      // Unconditional match (all wildcards): dead-code eliminate all subsequent rules!
      lines.push(`${indent}%verdict = const ${r.action}`);
      lines.push(`${indent}%matched_id = const ${r.id >>> 0}`);
      return;
    }

    let finalCond = condVars[0];
    for (let k = 1; k < condVars.length; k++) {
      const nextCond = `%r${idx}_c${k}`;
      lines.push(`${indent}${nextCond} = i64.and ${finalCond}, ${condVars[k]}`);
      finalCond = nextCond;
    }

    lines.push(`${indent}if ${finalCond} {`);
    lines.push(`${indent}  %verdict = const ${r.action}`);
    lines.push(`${indent}  %matched_id = const ${r.id >>> 0}`);
    lines.push(`${indent}} else {`);
    emitRuleChain(idx + 1, `${indent}  `);
    lines.push(`${indent}}`);
  }

  emitRuleChain(0, '  ');

  // Update stats in %tbl and write verdict/rule_id to %pkt
  lines.push(`  %tot0 = buf.load.u64 %tbl, %c24`);
  lines.push(`  %tot1 = i64.add %tot0, %c1`);
  lines.push(`  buf.store.u64 %tbl, %c24, %tot1`);
  lines.push(`  %is_al = i64.eq %verdict, %act_allow`);
  lines.push(`  if %is_al {`);
  lines.push(`    %al0 = buf.load.u64 %tbl, %c32`);
  lines.push(`    %al1 = i64.add %al0, %c1`);
  lines.push(`    buf.store.u64 %tbl, %c32, %al1`);
  lines.push(`  } else {`);
  lines.push(`    %is_rl = i64.eq %verdict, %act_rl`);
  lines.push(`    if %is_rl {`);
  lines.push(`      %rl0 = buf.load.u64 %tbl, %c48`);
  lines.push(`      %rl1 = i64.add %rl0, %c1`);
  lines.push(`      buf.store.u64 %tbl, %c48, %rl1`);
  lines.push(`    } else {`);
  lines.push(`      %dr0 = buf.load.u64 %tbl, %c40`);
  lines.push(`      %dr1 = i64.add %dr0, %c1`);
  lines.push(`      buf.store.u64 %tbl, %c40, %dr1`);
  lines.push(`    }`);
  lines.push(`  }`);
  lines.push(`  buf.store.u64 %tbl, %c56, %matched_id`);
  lines.push(`  buf.store.u64 %pkt, %c32, %verdict`);
  lines.push(`  buf.store.u64 %pkt, %c40, %matched_id`);
  lines.push(`  ret %verdict`);
  lines.push(`}`);

  const source = `${lines.join('\n')}\n`;
  return {
    fn_name: fnName,
    source,
    nssa_blake3: computeNssaBlake3(source),
    policy_blake3: computePolicyBlake3(policy),
    metrics: {
      policy_name: policy.name,
      policy_version: policy.version,
      rules_in: policy.rules.length,
      loop_count: 0,
      table_mem_loads_eliminated: tableMemLoadsEliminated,
      wildcard_checks_eliminated: wildcardChecksEliminated,
      immediate_comparisons_emitted: immediateComparisonsEmitted,
    },
  };
}

/* =========================================================================
 * Unspecialized Table-Driven Baseline `.nssa` (`generic_firewall_exec`)
 * ========================================================================= */

/**
 * Generates the unspecialized table-driven baseline `.nssa` kernel that loops over
 * `%tbl[64..576)` dynamically on every packet.
 */
export function generateGenericFirewallNssa(fnName = 'generic_firewall_exec') {
  const source = `// Unspecialized Table-Driven Firewall Baseline: ${fnName}
// Dynamically loops over up to 8 rule entries in %tbl[64..576) on every packet.
@pre writable_const 0 ${TBL_BYTE_LEN}
@pre writable_const 1 ${PKT_BYTE_LEN}
fn ${fnName}(buf.u8 %tbl, buf.u8 %pkt, %op: i64, %arg: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c6 = const 6
  %c8 = const 8
  %c16 = const 16
  %c24 = const 24
  %c32 = const 32
  %c40 = const 40
  %c48 = const 48
  %c56 = const 56
  %c448 = const 448
  %act_allow = const ${ACTION.ALLOW}
  %act_rl = const ${ACTION.RATE_LIMIT}

  %p_proto = i64.add %tbl, 64
  %p_port = i64.add %tbl, 72
  %p_pref = i64.add %tbl, 80
  %p_mask = i64.add %tbl, 88
  %p_act = i64.add %tbl, 96
  %p_id = i64.add %tbl, 104

  %proto = buf.load.u64 %pkt, %c0
  %dst_port = buf.load.u64 %pkt, %c8
  %src_ip = buf.load.u64 %pkt, %c16

  %rc = buf.load.u64 %tbl, %c8
  %def_act = buf.load.u64 %tbl, %c16

  let mut %verdict = copy %def_act
  let mut %matched_id = copy %c0
  let mut %matched = copy %c0

  %rc_ok = i64.ule %rc, %c8
  if %rc_ok {
    for %i in 0..%rc {
      %sh = i64.shl %i, %c6
      %slot = i64.and %sh, %c448
      %r_proto = buf.load.u64 %p_proto, %slot
      %r_port = buf.load.u64 %p_port, %slot
      %r_pref = buf.load.u64 %p_pref, %slot
      %r_mask = buf.load.u64 %p_mask, %slot
      %r_act = buf.load.u64 %p_act, %slot
      %r_id = buf.load.u64 %p_id, %slot

      %not_m = i64.eq %matched, %c0
      if %not_m {
        %p_any = i64.eq %r_proto, %c0
        %p_eq = i64.eq %proto, %r_proto
        %p_ok = i64.or %p_any, %p_eq

        %pt_any = i64.eq %r_port, %c0
        %pt_eq = i64.eq %dst_port, %r_port
        %pt_ok = i64.or %pt_any, %pt_eq

        %ip_masked = i64.and %src_ip, %r_mask
        %ip_ok = i64.eq %ip_masked, %r_pref

        %m0 = i64.and %p_ok, %pt_ok
        %m_all = i64.and %m0, %ip_ok
        if %m_all {
          %verdict = copy %r_act
          %matched_id = copy %r_id
          %matched = copy %c1
        } else {
        }
      } else {
      }
    }
  } else {
  }

  %tot0 = buf.load.u64 %tbl, %c24
  %tot1 = i64.add %tot0, %c1
  buf.store.u64 %tbl, %c24, %tot1
  %is_al = i64.eq %verdict, %act_allow
  if %is_al {
    %al0 = buf.load.u64 %tbl, %c32
    %al1 = i64.add %al0, %c1
    buf.store.u64 %tbl, %c32, %al1
  } else {
    %is_rl = i64.eq %verdict, %act_rl
    if %is_rl {
      %rl0 = buf.load.u64 %tbl, %c48
      %rl1 = i64.add %rl0, %c1
      buf.store.u64 %tbl, %c48, %rl1
    } else {
      %dr0 = buf.load.u64 %tbl, %c40
      %dr1 = i64.add %dr0, %c1
      buf.store.u64 %tbl, %c40, %dr1
    }
  }
  buf.store.u64 %tbl, %c56, %matched_id
  buf.store.u64 %pkt, %c32, %verdict
  buf.store.u64 %pkt, %c40, %matched_id
  ret %verdict
}
`;
  return {
    fn_name: fnName,
    source,
    nssa_blake3: computeNssaBlake3(source),
  };
}

/* =========================================================================
 * Certified Base Cache + Compile & Dual-Kernel PCC Verification
 * ========================================================================= */

export function ensureCertifiedBaseCache({
  baseCacheDir,
  noblePccBin = resolveNobleBin('noble-pcc'),
  proofDir = PROOFS_DIR,
} = {}) {
  const certPath = path.join(baseCacheDir, 'sw-base-cert.json');
  const oleansDir = path.join(baseCacheDir, 'oleans');
  if (fs.existsSync(certPath) && fs.existsSync(oleansDir)) {
    const cached = JSON.parse(fs.readFileSync(certPath, 'utf8'));
    if (
      cached.schema === 'noble-sw-base-cert/v1' &&
      cached.paranoid_verified === true &&
      cached.nanoda_8mb_verified === true
    ) {
      return { reused: true, cert: cached, wall_ms: 0 };
    }
  }
  fs.rmSync(baseCacheDir, { recursive: true, force: true });
  fs.mkdirSync(baseCacheDir, { recursive: true });
  const res = runCmd(noblePccBin, [
    'certify-sw-base',
    '--cache-dir',
    baseCacheDir,
    '--proof-dir',
    proofDir,
  ]);
  assert.equal(res.status, 0, `certify-sw-base failed:\n${res.stderr}\n${res.stdout}`);
  const cert = JSON.parse(res.stdout);
  assert.equal(cert.schema, 'noble-sw-base-cert/v1');
  assert.equal(cert.paranoid_verified, true);
  assert.equal(cert.nanoda_8mb_verified, true);
  assertPureAxioms(cert.axioms, 'certify-sw-base');
  return { reused: false, cert, wall_ms: res.wall_ms };
}

/**
 * Compile `.nssa` -> x86-64 ELF64 (`<= 4,096 B`) via `noble-lower compile-store-world`
 * (plus optional `compile-store-world-regalloc`), prove via `noble-pcc verify-store-world-pcc --independent-kernel`,
 * and optionally run a 1-bit ELF `.text` tamper negative control (`E_PCC_SW_BYTES_MISMATCH`).
 */
export function compileAndProveNssa({
  nssaSource,
  fnName,
  workDir,
  oleanDir = null,
  baseCacheDir = null,
  alsoRegalloc = false,
  testTamper = false,
  nobleLowerBin = resolveNobleBin('noble-lower'),
  noblePccBin = resolveNobleBin('noble-pcc'),
}) {
  fs.mkdirSync(workDir, { recursive: true });
  const ssaPath = path.join(workDir, `${fnName}.nssa`);
  const elfPath = path.join(workDir, `${fnName}.so`);
  const witnessPath = path.join(workDir, `${fnName}.witness.json`);
  const binPath = path.join(workDir, `${fnName}.bin`);
  fs.writeFileSync(ssaPath, nssaSource, 'utf8');

  // 1. Compile canonical StoreWorld x86-64 ELF64 (0 C11, 0 Clang, 0 .ncore)
  const compRes = runCmd(nobleLowerBin, [
    'compile-store-world',
    '--ssa',
    ssaPath,
    '--out-elf',
    elfPath,
    '--out-witness',
    witnessPath,
    '--out-bin',
    binPath,
  ]);
  assert.equal(compRes.status, 0, `compile-store-world failed for ${fnName}:\n${compRes.stderr}\n${compRes.stdout}`);
  const compJson = JSON.parse(compRes.stdout);
  assert.equal(compJson.status, 'ok');
  const art = compJson.artifact;
  assert.equal(art.fn_name, fnName);
  assert.ok(
    art.linked_text_len > 0 && art.linked_text_len <= 4096,
    `${fnName} linked_text_len ${art.linked_text_len} B MUST be <= 4096 B (single 4 KiB W^X RX page)`,
  );
  const rawBin = fs.readFileSync(binPath);
  assert.equal(rawBin.length, art.linked_text_len);

  // 2. Optional regalloc build via `noble-lower compile-store-world-regalloc`
  let regallocInfo = null;
  let regallocBin = null;
  if (alsoRegalloc) {
    const raElfPath = path.join(workDir, `${fnName}.regalloc.so`);
    const raBinPath = path.join(workDir, `${fnName}.regalloc.bin`);
    const raMapPath = path.join(workDir, `${fnName}.regalloc.map.json`);
    const raRes = runCmd(nobleLowerBin, [
      'compile-store-world-regalloc',
      '--ssa',
      ssaPath,
      '--out-elf',
      raElfPath,
      '--out-bin',
      raBinPath,
      '--out-alloc-map',
      raMapPath,
    ]);
    assert.equal(
      raRes.status,
      0,
      `compile-store-world-regalloc failed for ${fnName}:\n${raRes.stderr}\n${raRes.stdout}`,
    );
    const raJson = JSON.parse(raRes.stdout);
    assert.equal(raJson.status, 'ok');
    regallocBin = fs.readFileSync(raBinPath);
    assert.ok(
      regallocBin.length > 0 && regallocBin.length <= 4096,
      `${fnName} regalloc bin ${regallocBin.length} B MUST be <= 4096 B`,
    );
    regallocInfo = {
      compile_wall_ms: raRes.wall_ms,
      text_len_bytes: regallocBin.length,
      text_blake3: blake3Hex(new Uint8Array(regallocBin)),
      fits_single_4kib_wx_page: regallocBin.length <= 4096,
      size_reduction_vs_canonical_bytes: rawBin.length - regallocBin.length,
    };
  }

  // 3. Independent Dual-Kernel PCC Verification (Lean 4.35 + nanoda_bin 8 MiB [+ leanchecker-paranoid --fresh])
  const pccArgs = [
    'verify-store-world-pcc',
    '--ssa',
    ssaPath,
    '--elf',
    elfPath,
    '--witness',
    witnessPath,
    '--proof-dir',
    PROOFS_DIR,
    '--independent-kernel',
  ];
  if (baseCacheDir) {
    pccArgs.push('--certified-base-cache', baseCacheDir);
  } else if (oleanDir) {
    fs.mkdirSync(oleanDir, { recursive: true });
    pccArgs.push('--olean-dir', oleanDir);
  } else {
    throw new Error('compileAndProveNssa requires either oleanDir or baseCacheDir');
  }

  const pccRes = runCmd(noblePccBin, pccArgs, { timeoutMs: 900_000 });
  assert.equal(pccRes.status, 0, `verify-store-world-pcc failed for ${fnName}:\n${pccRes.stderr}\n${pccRes.stdout}`);
  const pccJson = JSON.parse(pccRes.stdout);
  assert.equal(pccJson.status, 'verified');
  assert.equal(pccJson.verified, true);
  assert.equal(pccJson.fn_name, fnName);
  assert.equal(pccJson.ssa_blake3, art.ssa_blake3);
  assert.equal(pccJson.raw_linked_text_blake3, art.raw_linked_text_blake3);
  assert.equal(pccJson.linked_text_len, art.linked_text_len);
  assertPureAxioms(pccJson.axioms, `${fnName} pcc`);
  assert.equal(pccJson.entry_pre_nonvacuous_verified, true);
  assert.equal(pccJson.inclusive_resource_verified, true);

  const recheck = pccJson.independent_kernel_recheck;
  assert.ok(recheck, `${fnName}: missing independent_kernel_recheck`);
  assert.equal(recheck.nanoda_passed, true);
  assert.equal(recheck.nanoda_stack_size_bytes, 8_388_608);
  assertPureAxioms(recheck.axioms, `${fnName} recheck`);

  if (!baseCacheDir) {
    assert.equal(pccJson.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
    assert.equal(recheck.leanchecker_paranoid_passed, true);
  } else {
    assert.equal(pccJson.trust_model, 'lean4.35+nanoda-8MB+pinned-paranoid-base');
  }

  const verifiedCodeBuf = Buffer.from(pccJson.verified_linked_text_hex, 'hex');
  assert.equal(Buffer.compare(verifiedCodeBuf, rawBin), 0, `${fnName}: verified hex != raw .bin`);

  // 4. Optional 1-bit ELF `.text` tamper negative control -> MUST fail closed (`E_PCC_SW_BYTES_MISMATCH`)
  let tamperControl = null;
  if (testTamper) {
    const tamperedElfPath = path.join(workDir, `${fnName}.tampered.so`);
    const origElf = fs.readFileSync(elfPath);
    const textPos = origElf.indexOf(rawBin);
    assert.ok(textPos >= 0, 'could not locate raw linked text bytes in ELF');
    const tamperedElf = Buffer.from(origElf);
    const bitFlipOffset = Math.floor(rawBin.length / 2);
    tamperedElf[textPos + bitFlipOffset] ^= 0x01;
    fs.writeFileSync(tamperedElfPath, tamperedElf);

    const negArgs = [
      'verify-store-world-pcc',
      '--ssa',
      ssaPath,
      '--elf',
      tamperedElfPath,
      '--witness',
      witnessPath,
      '--proof-dir',
      PROOFS_DIR,
      '--independent-kernel',
    ];
    if (baseCacheDir) {
      negArgs.push('--certified-base-cache', baseCacheDir);
    } else {
      const pinsCsv = Object.entries(pccJson.authenticated_base_olean_pins || {})
        .map(([mod, hex]) => `${mod}=${hex}`)
        .join(',');
      assert.ok(pinsCsv.length > 0, 'missing authenticated_base_olean_pins');
      negArgs.push('--olean-dir', oleanDir, '--require-pinned-oleans', '--expected-olean-blake3', pinsCsv);
    }

    const negRes = runCmd(noblePccBin, negArgs, { timeoutMs: 300_000 });
    assert.notEqual(negRes.status, 0, '1-bit tampered ELF MUST fail closed');
    const negJson = JSON.parse(negRes.stdout);
    assert.equal(negJson.verified, false);
    assert.equal(negJson.error_code, 'E_PCC_SW_BYTES_MISMATCH');

    tamperControl = {
      bit_flip_offset_in_text: bitFlipOffset,
      exit_status: negRes.status,
      verified: negJson.verified,
      error_code: negJson.error_code,
      fail_closed: true,
      wall_ms: negRes.wall_ms,
    };
  }

  return {
    fn_name: fnName,
    ssa_blake3: art.ssa_blake3,
    raw_linked_text_blake3: art.raw_linked_text_blake3,
    linked_text_len: art.linked_text_len,
    fits_single_4kib_wx_page: art.linked_text_len <= 4096,
    stmt_count: art.stmt_count,
    frame_bytes: art.frame_bytes,
    static_stack_bound_bytes: art.static_stack_bound_bytes,
    compile_wall_ms: compRes.wall_ms,
    pcc: {
      trust_model: pccJson.trust_model,
      verified: pccJson.verified,
      axioms: pccJson.axioms,
      sorry_count: 0,
      entry_pre_nonvacuous_verified: pccJson.entry_pre_nonvacuous_verified,
      inclusive_resource_verified: pccJson.inclusive_resource_verified,
      lean_ms: pccJson.lean_ms,
      pcc_wall_ms: pccRes.wall_ms,
      nanoda_passed: recheck.nanoda_passed,
      nanoda_stack_size_bytes: recheck.nanoda_stack_size_bytes,
      nanoda_ms: recheck.nanoda_ms,
      nanoda_declarations_checked: recheck.nanoda_declarations_checked,
      leanchecker_paranoid_passed: recheck.leanchecker_paranoid_passed ?? null,
      leanchecker_paranoid_ms: recheck.leanchecker_paranoid_ms ?? null,
      base_cert_blake3: pccJson.base_cert_blake3 ?? null,
      semantics_blake3: pccJson.semantics_blake3 ?? null,
      stmt_blake3: pccJson.stmt_blake3 ?? null,
    },
    regalloc: regallocInfo,
    tamper_control: tamperControl,
    verifiedCodeBuf,
    regallocCodeBuf: regallocBin,
  };
}

/* =========================================================================
 * Hardware W^X RX Runner & PROT_NONE Guarded Memory Manager (`bun:ffi`)
 * ========================================================================= */

export function createWxRunner() {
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

  const mapped = new Map(); // ptrBigInt -> lenBigInt

  function mmapOrThrow(len, prot) {
    const p = libc.symbols.mmap(0, BigInt(len), prot, 0x22 /* MAP_PRIVATE|MAP_ANONYMOUS */, -1, 0n);
    assert.notEqual(p, 0xffffffffffffffffn, `mmap(${len}) failed`);
    mapped.set(p, BigInt(len));
    return p;
  }

  function unmapPtr(ptr) {
    const len = mapped.get(ptr);
    if (len !== undefined) {
      libc.symbols.munmap(ptr, len);
      mapped.delete(ptr);
    }
  }

  function allocGuarded(byteLen, align) {
    assert.ok(byteLen <= 4096, 'guarded buffer exceeds single 4 KiB page');
    const base = mmapOrThrow(3 * 4096, 3 /* PROT_READ|PROT_WRITE */);
    assert.equal(libc.symbols.mprotect(base, 4096n, 0 /* PROT_NONE */), 0, 'mprotect lo guard');
    assert.equal(libc.symbols.mprotect(base + 8192n, 4096n, 0 /* PROT_NONE */), 0, 'mprotect hi guard');
    const dataPtr = align === 'hi' ? base + 4096n + BigInt(4096 - byteLen) : base + 4096n;
    const u8 = new Uint8Array(toArrayBuffer(Number(dataPtr), 0, byteLen));
    return { base, ptr: dataPtr, u8, align };
  }

  /**
   * Maps verified machine code into a strict W^X 4 KiB page (RW -> INT3 pad + copy -> RX).
   * Never uses RWX!
   */
  function mapWxCodePage(codeBuf) {
    assert.ok(codeBuf.length > 0 && codeBuf.length <= 4096, `code size ${codeBuf.length} > 4096 B`);
    const pagePtr = mmapOrThrow(4096, 3 /* PROT_READ|PROT_WRITE */);
    const pageU8 = new Uint8Array(toArrayBuffer(Number(pagePtr), 0, 4096));
    pageU8.fill(0xcc); // INT3 trap padding on unused tail bytes
    pageU8.set(codeBuf, 0);
    assert.equal(libc.symbols.mprotect(pagePtr, 4096n, 5 /* PROT_READ|PROT_EXEC */), 0, 'mprotect RX');
    const fn = new CFunction({
      ptr: Number(pagePtr),
      args: [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    });
    return { pagePtr, fn, codeLen: codeBuf.length };
  }

  /**
   * Atomic W^X RX Hot-Swap Slot:
   * Maps the new verified kernel into a fresh RX page, atomically replaces the active
   * function pointer, and unmaps the retired RX page with zero process restart.
   */
  function createHotSwapSlot(initialCodeBuf) {
    let active = mapWxCodePage(initialCodeBuf);
    let swapCount = 0;
    return {
      call(tblPtr, pktPtr, op = 0n, arg = 0n) {
        return active.fn(tblPtr, pktPtr, op, arg);
      },
      swap(newVerifiedCodeBuf) {
        const t0 = performance.now();
        const next = mapWxCodePage(newVerifiedCodeBuf);
        const prev = active;
        active = next;
        unmapPtr(prev.pagePtr);
        swapCount += 1;
        return {
          swap_count: swapCount,
          prev_code_len: prev.codeLen,
          new_code_len: next.codeLen,
          swap_ms: Number((performance.now() - t0).toFixed(4)),
        };
      },
      getSwapCount() {
        return swapCount;
      },
    };
  }

  function dispose() {
    for (const [ptr, len] of mapped.entries()) {
      libc.symbols.munmap(ptr, len);
    }
    mapped.clear();
  }

  return { allocGuarded, mapWxCodePage, createHotSwapSlot, dispose };
}

/* =========================================================================
 * CLI Mode: `bun tools/noble-specialize/specialize.mjs [--policy v1|v2]`
 * ========================================================================= */

if (import.meta.main) {
  const policyFlagIdx = process.argv.indexOf('--policy');
  const policyKey = policyFlagIdx >= 0 ? process.argv[policyFlagIdx + 1] : 'v1';
  const policy = policyKey === 'v2' ? POLICY_V2 : POLICY_V1;
  const spec = specializePolicyToNssa(policy);
  console.log(
    JSON.stringify(
      {
        schema: 'noble-specialize-preview/v1',
        policy_name: policy.name,
        policy_blake3: spec.policy_blake3,
        nssa_blake3: spec.nssa_blake3,
        metrics: spec.metrics,
        nssa_lines: spec.source.split('\n').length,
      },
      null,
      2,
    ),
  );
}
