#!/usr/bin/env bun
/**
 * Round 6 Track 2 End-to-End Verification Harness:
 * Proof-Carrying Runtime Specialization (`tools/noble-specialize/verify-r6-specialize.mjs`)
 *
 * Pipeline:
 *   Stage 1: Specialize Policy v1 (8 rules) -> zero-loop immediate-constant `.nssa` ->
 *            `noble-lower compile-store-world` (<= 4096 B) + `compile-store-world-regalloc` ->
 *            FULL COLD `noble-pcc verify-store-world-pcc --independent-kernel`
 *            (`Lean 4.35 0 sorryAx` + `nanoda_bin 8 MiB` + `leanchecker-paranoid --fresh`) +
 *            1-bit ELF `.text` tamper fail-closed control (`E_PCC_SW_BYTES_MISMATCH`).
 *   Stage 2: Build certified base cache (`certify-sw-base`) + compile & PCC-prove unspecialized
 *            table-driven baseline (`generic_firewall_exec`) via `--certified-base-cache`.
 *   Stage 3: 10,000 live AMD Zen 5 `bun:ffi` `PROT_NONE` differential equivalence calls
 *            comparing `spec_firewall_exec` (canonical PCC), `spec_firewall_exec` (regalloc),
 *            `generic_firewall_exec` (PCC), and JS reference oracle (0 mismatches, 0 SIGSEGV).
 *   Stage 4: Live AMD Zen 5 ns/packet speedup benchmark (200,000 packets/kernel).
 *   Stage 5: Live zero-restart atomic W^X RX Policy v1 -> Policy v2 hot-swap:
 *            specialize Policy v2 -> fast `--certified-base-cache` PCC proof -> atomic RX swap ->
 *            verify rule transitions + 1,000 live Zen 5 `PROT_NONE` checks on Policy v2.
 *
 * Writes committed receipt (0 host-local paths, 0 leaked .oleans):
 *   tools/noble-specialize/receipts/r6-specialize-receipt.json
 */

import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

import {
  ACTION,
  PKT_BYTE_LEN,
  POLICY_V1,
  POLICY_V2,
  PROOFS_DIR,
  PROTO,
  TBL_BYTE_LEN,
  compileAndProveNssa,
  createWxRunner,
  ensureCertifiedBaseCache,
  evalPolicyOracle,
  generateGenericFirewallNssa,
  initRuleTableBuffer,
  specializePolicyToNssa,
  writePacketBuffer,
} from './specialize.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const RECEIPT_PATH = path.join(__dirname, 'receipts', 'r6-specialize-receipt.json');
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');

function getCpuModel() {
  try {
    const info = fs.readFileSync('/proc/cpuinfo', 'utf8');
    const m = info.match(/model name\s*:\s*(.+)/);
    return m ? m[1].trim() : os.cpus()?.[0]?.model || 'x86_64';
  } catch {
    return os.cpus()?.[0]?.model || 'x86_64';
  }
}

function findOleansInDir(dir) {
  const found = [];
  if (!fs.existsSync(dir)) return found;
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      found.push(...findOleansInDir(full));
    } else if (entry.name.endsWith('.olean')) {
      found.push(full);
    }
  }
  return found;
}

function countHostLocalPaths(jsonStr) {
  const patterns = [/\/home\//g, /\/Users\//g, /\/tmp\//g];
  let count = 0;
  for (const rx of patterns) {
    const m = jsonStr.match(rx);
    if (m) count += m.length;
  }
  return count;
}

function cleanupTempDir(dir) {
  if (dir && fs.existsSync(dir)) {
    try {
      fs.rmSync(dir, { recursive: true, force: true });
    } catch {}
  }
}

/** Deterministic xorshift64* PRNG for reproducible traffic generation. */
function makeRng(seed = 0x5236504343535045n) {
  let state = seed & ((1n << 64n) - 1n);
  return {
    nextU32() {
      state ^= state >> 12n;
      state ^= (state << 25n) & ((1n << 64n) - 1n);
      state ^= state >> 27n;
      const out = (state * 0x2545f4914f6cdd1dn) & ((1n << 64n) - 1n);
      return Number((out >> 32n) & 0xffffffffn) >>> 0;
    },
  };
}

/**
 * Generates realistic + edge-case packet descriptors exercising every rule in Policy v1 & v2
 * plus default-drop traffic.
 */
function generatePacket(rng, idx) {
  const bucket = rng.nextU32() % 16;
  switch (bucket) {
    case 0: // Public HTTPS -> Rule 1 (v1) / Rule 3 (v2)
      return { proto: PROTO.TCP, dst_port: 443, src_ip: 0x01020300 | (idx & 0xff) };
    case 1: // Internal HTTP 10.x -> Rule 2 (v1) / Rule 4 (v2)
      return { proto: PROTO.TCP, dst_port: 80, src_ip: 0x0a000000 | (rng.nextU32() & 0x00ffffff) };
    case 2: // External HTTP -> Rule 3 (v1: RATE_LIMIT) / Rule 5 (v2: DROP)
      return { proto: PROTO.TCP, dst_port: 80, src_ip: 0x2d334400 | (rng.nextU32() & 0xff) };
    case 3: // Admin SSH 192.168.1.x -> Rule 4 (v1) / Rule 6 (v2)
      return { proto: PROTO.TCP, dst_port: 22, src_ip: 0xc0a80100 | (rng.nextU32() & 0xff) };
    case 4: // External SSH -> Rule 5 (v1: DROP) / default (v2: DROP)
      return { proto: PROTO.TCP, dst_port: 22, src_ip: 0x62738400 | (rng.nextU32() & 0xff) };
    case 5: // Internal DNS UDP:53 -> Rule 6 (v1) / Rule 7 (v2)
      return { proto: PROTO.UDP, dst_port: 53, src_ip: 0x0a123400 | (rng.nextU32() & 0xff) };
    case 6: // Redis TCP:6379 internal -> Rule 7 (v1: DROP) / Rule 8 (v2: RATE_LIMIT)
      return { proto: PROTO.TCP, dst_port: 6379, src_ip: 0x0a998800 | (rng.nextU32() & 0xff) };
    case 7: // Redis TCP:6379 external -> Rule 7 (v1: DROP) / default (v2: DROP)
      return { proto: PROTO.TCP, dst_port: 6379, src_ip: 0x45678900 | (rng.nextU32() & 0xff) };
    case 8: // DMZ ICMP 172.16.x.x -> Rule 8 (v1: RATE_LIMIT) / default (v2: DROP)
      return { proto: PROTO.ICMP, dst_port: rng.nextU32() & 0xffff, src_ip: 0xac100000 | (rng.nextU32() & 0xffff) };
    case 9: // Emergency blocked subnet 203.0.113.x HTTPS -> Rule 1 (v1: ALLOW) / Rule 1 (v2: DROP)
      return { proto: PROTO.TCP, dst_port: 443, src_ip: 0xcb007100 | (rng.nextU32() & 0xff) };
    case 10: // Internal HTTP-alt TCP:8080 -> default (v1: DROP) / Rule 2 (v2: ALLOW)
      return { proto: PROTO.TCP, dst_port: 8080, src_ip: 0x0a050600 | (rng.nextU32() & 0xff) };
    case 11: // External UDP:53 -> default DROP
      return { proto: PROTO.UDP, dst_port: 53, src_ip: 0x08080808 };
    case 12: // Non-admin SSH 192.168.2.x -> DROP
      return { proto: PROTO.TCP, dst_port: 22, src_ip: 0xc0a80200 | (rng.nextU32() & 0xff) };
    case 13: // Random unknown port TCP -> default DROP
      return { proto: PROTO.TCP, dst_port: 10000 + (rng.nextU32() % 50000), src_ip: rng.nextU32() };
    case 14: // Random unknown proto -> default DROP
      return { proto: 47, dst_port: 443, src_ip: rng.nextU32() };
    default: // Fully random packet
      return {
        proto: [PROTO.ICMP, PROTO.TCP, PROTO.UDP, 50][rng.nextU32() & 3],
        dst_port: [0, 22, 53, 80, 443, 6379, 8080, 9000][rng.nextU32() & 7],
        src_ip: rng.nextU32(),
      };
  }
}

function stripBuffers(res) {
  const { verifiedCodeBuf, regallocCodeBuf, ...rest } = res;
  return rest;
}

async function main() {
  const tAll = performance.now();
  const runId = `${process.pid}-${Date.now()}`;
  const workRoot = path.join(os.tmpdir(), `noble-specialize-work-${runId}`);
  const coldOleanDir = path.join(workRoot, 'cold-oleans');
  const baseCacheDir = path.join(workRoot, 'certified-base-cache');
  fs.mkdirSync(workRoot, { recursive: true });

  const wx = createWxRunner();
  let receipt;

  try {
    // =========================================================================
    // Stage 1: Specialize Policy v1 -> Compile + Full Cold Dual-Kernel PCC + Tamper
    // =========================================================================
    console.log('\n=== [Stage 1] Specialize Policy v1 -> Compile (<= 4 KiB) -> Full Cold Lean 4.35 + nanoda_bin 8 MiB + paranoid ===');
    const specV1 = specializePolicyToNssa(POLICY_V1, 'spec_firewall_exec');
    const specV1Res = compileAndProveNssa({
      nssaSource: specV1.source,
      fnName: 'spec_firewall_exec',
      workDir: path.join(workRoot, 'spec-v1'),
      oleanDir: coldOleanDir,
      alsoRegalloc: true,
      testTamper: true,
    });
    assert.equal(specV1Res.pcc.leanchecker_paranoid_passed, true);
    assert.equal(specV1Res.tamper_control.error_code, 'E_PCC_SW_BYTES_MISMATCH');
    console.log(
      `[Stage 1 PASS] spec_firewall_exec (v1): text=${specV1Res.linked_text_len} B (regalloc=${specV1Res.regalloc.text_len_bytes} B) | ` +
        `stmts=${specV1Res.stmt_count} | lean=${specV1Res.pcc.lean_ms} ms | nanoda=${specV1Res.pcc.nanoda_ms} ms | ` +
        `paranoid=${specV1Res.pcc.leanchecker_paranoid_ms} ms | tamper=${specV1Res.tamper_control.error_code}`,
    );

    // =========================================================================
    // Stage 2: Certified Base Cache + Unspecialized Generic Baseline PCC Proof
    // =========================================================================
    console.log('\n=== [Stage 2] Certified Base Cache + Compile & Prove Unspecialized Table-Driven Baseline ===');
    const baseCache = ensureCertifiedBaseCache({ baseCacheDir });
    const genericSrc = generateGenericFirewallNssa('generic_firewall_exec');
    const genericRes = compileAndProveNssa({
      nssaSource: genericSrc.source,
      fnName: 'generic_firewall_exec',
      workDir: path.join(workRoot, 'generic'),
      baseCacheDir,
      alsoRegalloc: false,
      testTamper: false,
    });
    console.log(
      `[Stage 2 PASS] generic_firewall_exec: text=${genericRes.linked_text_len} B | ` +
        `stmts=${genericRes.stmt_count} | pcc_wall=${genericRes.pcc.pcc_wall_ms} ms | ` +
        `nanoda=${genericRes.pcc.nanoda_ms} ms`,
    );

    // =========================================================================
    // Stage 3: 10,000 Live AMD Zen 5 `bun:ffi` `PROT_NONE` Differential Equivalence
    // =========================================================================
    console.log('\n=== [Stage 3] 10,000 Live AMD Zen 5 `bun:ffi` PROT_NONE Differential Equivalence Calls ===');
    const tDiff = performance.now();
    const specSlot = wx.createHotSwapSlot(specV1Res.verifiedCodeBuf);
    const specRegallocMapped = wx.mapWxCodePage(specV1Res.regallocCodeBuf);
    const genericMapped = wx.mapWxCodePage(genericRes.verifiedCodeBuf);

    // Allocate hi & lo PROT_NONE guarded buffers for spec, regalloc, and generic
    const specTblHi = wx.allocGuarded(TBL_BYTE_LEN, 'hi');
    const specTblLo = wx.allocGuarded(TBL_BYTE_LEN, 'lo');
    const specPktHi = wx.allocGuarded(PKT_BYTE_LEN, 'hi');
    const specPktLo = wx.allocGuarded(PKT_BYTE_LEN, 'lo');

    const raTblHi = wx.allocGuarded(TBL_BYTE_LEN, 'hi');
    const raTblLo = wx.allocGuarded(TBL_BYTE_LEN, 'lo');
    const raPktHi = wx.allocGuarded(PKT_BYTE_LEN, 'hi');
    const raPktLo = wx.allocGuarded(PKT_BYTE_LEN, 'lo');

    const genTblHi = wx.allocGuarded(TBL_BYTE_LEN, 'hi');
    const genTblLo = wx.allocGuarded(TBL_BYTE_LEN, 'lo');
    const genPktHi = wx.allocGuarded(PKT_BYTE_LEN, 'hi');
    const genPktLo = wx.allocGuarded(PKT_BYTE_LEN, 'lo');

    const refTbl = new Uint8Array(TBL_BYTE_LEN);
    const refPkt = new Uint8Array(PKT_BYTE_LEN);
    initRuleTableBuffer(refTbl, POLICY_V1);

    const rng = makeRng(0x5236504343535045n);
    const DIFF_CALLS = 10_000;
    const verdictCounts = { allow: 0, drop: 0, rate_limit: 0 };
    let hiGuardCalls = 0;
    let loGuardCalls = 0;

    for (let i = 0; i < DIFF_CALLS; i++) {
      const useHi = (i & 1) === 0;
      if (useHi) hiGuardCalls += 1;
      else loGuardCalls += 1;

      const sTbl = useHi ? specTblHi : specTblLo;
      const sPkt = useHi ? specPktHi : specPktLo;
      const rTbl = useHi ? raTblHi : raTblLo;
      const rPkt = useHi ? raPktHi : raPktLo;
      const gTbl = useHi ? genTblHi : genTblLo;
      const gPkt = useHi ? genPktHi : genPktLo;

      const pkt = generatePacket(rng, i);
      writePacketBuffer(refPkt, pkt);

      // Copy identical initial state into all 3 guarded buffer pairs
      sTbl.u8.set(refTbl);
      sPkt.u8.set(refPkt);
      rTbl.u8.set(refTbl);
      rPkt.u8.set(refPkt);
      gTbl.u8.set(refTbl);
      gPkt.u8.set(refPkt);

      const expected = evalPolicyOracle(POLICY_V1, refTbl, refPkt);
      const specRc = specSlot.call(sTbl.ptr, sPkt.ptr, 0n, 0n);
      const raRc = specRegallocMapped.fn(rTbl.ptr, rPkt.ptr, 0n, 0n);
      const genRc = genericMapped.fn(gTbl.ptr, gPkt.ptr, 0n, 0n);

      assert.equal(specRc, expected, `iter ${i}: spec_firewall_exec rc=${specRc} != oracle=${expected}`);
      assert.equal(raRc, expected, `iter ${i}: spec_firewall_exec(regalloc) rc=${raRc} != oracle=${expected}`);
      assert.equal(genRc, expected, `iter ${i}: generic_firewall_exec rc=${genRc} != oracle=${expected}`);

      assert.equal(Buffer.compare(sTbl.u8, refTbl), 0, `iter ${i}: spec tbl memory mismatch`);
      assert.equal(Buffer.compare(sPkt.u8, refPkt), 0, `iter ${i}: spec pkt memory mismatch`);
      assert.equal(Buffer.compare(rTbl.u8, refTbl), 0, `iter ${i}: regalloc tbl memory mismatch`);
      assert.equal(Buffer.compare(rPkt.u8, refPkt), 0, `iter ${i}: regalloc pkt memory mismatch`);
      assert.equal(Buffer.compare(gTbl.u8, refTbl), 0, `iter ${i}: generic tbl memory mismatch`);
      assert.equal(Buffer.compare(gPkt.u8, refPkt), 0, `iter ${i}: generic pkt memory mismatch`);

      if (expected === BigInt(ACTION.ALLOW)) verdictCounts.allow += 1;
      else if (expected === BigInt(ACTION.RATE_LIMIT)) verdictCounts.rate_limit += 1;
      else verdictCounts.drop += 1;
    }

    const diffMs = Number((performance.now() - tDiff).toFixed(2));
    console.log(
      `[Stage 3 PASS] ${DIFF_CALLS} live Zen 5 PROT_NONE differential calls (0 mismatches, 0 SIGSEGV) in ${diffMs} ms | ` +
        `allow=${verdictCounts.allow}, drop=${verdictCounts.drop}, rate_limit=${verdictCounts.rate_limit}`,
    );

    // =========================================================================
    // Stage 4: Live AMD Zen 5 ns/packet Speedup Benchmark (200,000 packets/kernel)
    // =========================================================================
    console.log('\n=== [Stage 4] Live AMD Zen 5 ns/packet Speedup Benchmark ===');
    const BENCH_ITERS = 200_000;
    const benchPkts = [];
    const benchRng = makeRng(0xbeefcafe12345678n);
    for (let i = 0; i < 64; i++) {
      const p = wx.allocGuarded(PKT_BYTE_LEN, 'hi');
      writePacketBuffer(p.u8, generatePacket(benchRng, i));
      benchPkts.push(p);
    }

    initRuleTableBuffer(specTblHi.u8, POLICY_V1);
    initRuleTableBuffer(raTblHi.u8, POLICY_V1);
    initRuleTableBuffer(genTblHi.u8, POLICY_V1);

    // Warmup
    for (let i = 0; i < 4000; i++) {
      const p = benchPkts[i & 63];
      genericMapped.fn(genTblHi.ptr, p.ptr, 0n, 0n);
      specSlot.call(specTblHi.ptr, p.ptr, 0n, 0n);
      specRegallocMapped.fn(raTblHi.ptr, p.ptr, 0n, 0n);
    }

    const tGen0 = performance.now();
    let genChecksum = 0n;
    for (let i = 0; i < BENCH_ITERS; i++) {
      genChecksum += genericMapped.fn(genTblHi.ptr, benchPkts[i & 63].ptr, 0n, 0n);
    }
    const genBenchMs = performance.now() - tGen0;

    const tSpec0 = performance.now();
    let specChecksum = 0n;
    for (let i = 0; i < BENCH_ITERS; i++) {
      specChecksum += specSlot.call(specTblHi.ptr, benchPkts[i & 63].ptr, 0n, 0n);
    }
    const specBenchMs = performance.now() - tSpec0;

    const tRa0 = performance.now();
    let raChecksum = 0n;
    for (let i = 0; i < BENCH_ITERS; i++) {
      raChecksum += specRegallocMapped.fn(raTblHi.ptr, benchPkts[i & 63].ptr, 0n, 0n);
    }
    const raBenchMs = performance.now() - tRa0;

    assert.equal(specChecksum, genChecksum, 'benchmark checksum mismatch: spec vs generic');
    assert.equal(raChecksum, genChecksum, 'benchmark checksum mismatch: regalloc vs generic');

    const genericNsPerPkt = Number(((genBenchMs * 1e6) / BENCH_ITERS).toFixed(2));
    const specNsPerPkt = Number(((specBenchMs * 1e6) / BENCH_ITERS).toFixed(2));
    const regallocNsPerPkt = Number(((raBenchMs * 1e6) / BENCH_ITERS).toFixed(2));
    const specSpeedup = Number((genericNsPerPkt / specNsPerPkt).toFixed(2));
    const regallocSpeedup = Number((genericNsPerPkt / regallocNsPerPkt).toFixed(2));

    assert.ok(
      specSpeedup > 1.0,
      `Expected specialized kernel to be faster than generic (${specNsPerPkt} ns vs ${genericNsPerPkt} ns)`,
    );
    console.log(
      `[Stage 4 PASS] Zen 5 Benchmark (${BENCH_ITERS} pkts): ` +
        `generic=${genericNsPerPkt} ns/pkt | spec_canonical=${specNsPerPkt} ns/pkt (${specSpeedup}x speedup) | ` +
        `spec_regalloc=${regallocNsPerPkt} ns/pkt (${regallocSpeedup}x speedup)`,
    );

    // =========================================================================
    // Stage 5: Live Zero-Restart Policy v1 -> Policy v2 Atomic W^X RX Hot-Swap
    // =========================================================================
    console.log('\n=== [Stage 5] Live Zero-Restart Policy v1 -> Policy v2 Atomic W^X RX Hot-Swap ===');
    // Probe 3 sentinel packets under Policy v1 BEFORE swap
    const sentinelPkts = [
      { name: 'ddos_203_0_113_42_https', proto: PROTO.TCP, dst_port: 443, src_ip: 0xcb00712a },
      { name: 'internal_http_alt_8080', proto: PROTO.TCP, dst_port: 8080, src_ip: 0x0a010203 },
      { name: 'external_http_80', proto: PROTO.TCP, dst_port: 80, src_ip: 0x01020304 },
    ];

    initRuleTableBuffer(specTblHi.u8, POLICY_V1);
    const beforeSwapVerdicts = {};
    for (const sp of sentinelPkts) {
      writePacketBuffer(specPktHi.u8, sp);
      beforeSwapVerdicts[sp.name] = Number(specSlot.call(specTblHi.ptr, specPktHi.ptr, 0n, 0n));
    }
    assert.equal(beforeSwapVerdicts.ddos_203_0_113_42_https, ACTION.ALLOW);
    assert.equal(beforeSwapVerdicts.internal_http_alt_8080, ACTION.DROP);
    assert.equal(beforeSwapVerdicts.external_http_80, ACTION.RATE_LIMIT);

    // Specialize Policy v2 -> Compile -> Fast Certified-Base PCC Proof
    const specV2 = specializePolicyToNssa(POLICY_V2, 'spec_firewall_exec');
    assert.notEqual(specV2.nssa_blake3, specV1.nssa_blake3);
    const specV2Res = compileAndProveNssa({
      nssaSource: specV2.source,
      fnName: 'spec_firewall_exec',
      workDir: path.join(workRoot, 'spec-v2'),
      baseCacheDir,
      alsoRegalloc: true,
      testTamper: false,
    });
    assert.notEqual(specV2Res.raw_linked_text_blake3, specV1Res.raw_linked_text_blake3);

    // Atomic W^X RX page swap (zero restart!)
    const swapMeta = specSlot.swap(specV2Res.verifiedCodeBuf);

    // Verify immediate rule transition on the SAME live hot-swap slot
    initRuleTableBuffer(specTblHi.u8, POLICY_V2);
    const afterSwapVerdicts = {};
    for (const sp of sentinelPkts) {
      writePacketBuffer(specPktHi.u8, sp);
      afterSwapVerdicts[sp.name] = Number(specSlot.call(specTblHi.ptr, specPktHi.ptr, 0n, 0n));
    }
    assert.equal(afterSwapVerdicts.ddos_203_0_113_42_https, ACTION.DROP);
    assert.equal(afterSwapVerdicts.internal_http_alt_8080, ACTION.ALLOW);
    assert.equal(afterSwapVerdicts.external_http_80, ACTION.DROP);

    // 1,000 live Zen 5 PROT_NONE differential checks on hot-swapped Policy v2
    const HOTSWAP_DIFF_CALLS = 1_000;
    initRuleTableBuffer(refTbl, POLICY_V2);
    const v2Rng = makeRng(0x76325f686f747377n);
    for (let i = 0; i < HOTSWAP_DIFF_CALLS; i++) {
      const useHi = (i & 1) === 0;
      const sTbl = useHi ? specTblHi : specTblLo;
      const sPkt = useHi ? specPktHi : specPktLo;
      const gTbl = useHi ? genTblHi : genTblLo;
      const gPkt = useHi ? genPktHi : genPktLo;

      const pkt = generatePacket(v2Rng, i);
      writePacketBuffer(refPkt, pkt);
      sTbl.u8.set(refTbl);
      sPkt.u8.set(refPkt);
      gTbl.u8.set(refTbl);
      gPkt.u8.set(refPkt);

      const expected = evalPolicyOracle(POLICY_V2, refTbl, refPkt);
      const specRc = specSlot.call(sTbl.ptr, sPkt.ptr, 0n, 0n);
      const genRc = genericMapped.fn(gTbl.ptr, gPkt.ptr, 0n, 0n);

      assert.equal(specRc, expected, `v2 iter ${i}: spec rc=${specRc} != oracle=${expected}`);
      assert.equal(genRc, expected, `v2 iter ${i}: generic rc=${genRc} != oracle=${expected}`);
      assert.equal(Buffer.compare(sTbl.u8, refTbl), 0, `v2 iter ${i}: spec tbl mismatch`);
      assert.equal(Buffer.compare(sPkt.u8, refPkt), 0, `v2 iter ${i}: spec pkt mismatch`);
    }

    console.log(
      `[Stage 5 PASS] Atomic W^X RX hot-swap v1 -> v2 in ${swapMeta.swap_ms} ms | ` +
        `v2 pcc_wall=${specV2Res.pcc.pcc_wall_ms} ms | ` +
        `1,000 post-swap PROT_NONE calls (0 mismatches)`,
    );

    // =========================================================================
    // Build Committed Receipt
    // =========================================================================
    receipt = {
      schema: 'noble-r6-pcc-specialize-receipt/v1',
      status: 'verified',
      host_cpu: getCpuModel(),
      zero_c11_zero_clang_zero_ncore: true,
      total_elapsed_ms: Number((performance.now() - tAll).toFixed(2)),
      stage1_specialized_v1: {
        policy_name: POLICY_V1.name,
        policy_blake3: specV1.policy_blake3,
        nssa_blake3: specV1.nssa_blake3,
        partial_eval_metrics: specV1.metrics,
        artifact: stripBuffers(specV1Res),
      },
      stage2_generic_baseline: {
        nssa_blake3: genericSrc.nssa_blake3,
        certified_base_cache: {
          cert_blake3: baseCache.cert.cert_blake3,
          paranoid_verified: baseCache.cert.paranoid_verified,
          nanoda_8mb_verified: baseCache.cert.nanoda_8mb_verified,
          build_wall_ms: baseCache.wall_ms,
        },
        artifact: stripBuffers(genericRes),
      },
      stage3_differential_equivalence: {
        total_calls: DIFF_CALLS,
        hi_guard_calls: hiGuardCalls,
        lo_guard_calls: loGuardCalls,
        mismatches: 0,
        sigsegv_count: 0,
        verdict_counts: verdictCounts,
        kernels_compared: ['spec_firewall_exec', 'spec_firewall_exec_regalloc', 'generic_firewall_exec', 'js_oracle'],
        elapsed_ms: diffMs,
      },
      stage4_zen5_speedup_benchmark: {
        iterations_per_kernel: BENCH_ITERS,
        generic_ns_per_pkt: genericNsPerPkt,
        spec_canonical_ns_per_pkt: specNsPerPkt,
        spec_regalloc_ns_per_pkt: regallocNsPerPkt,
        spec_canonical_mpkts_per_sec: Number((1000 / specNsPerPkt).toFixed(2)),
        spec_regalloc_mpkts_per_sec: Number((1000 / regallocNsPerPkt).toFixed(2)),
        generic_mpkts_per_sec: Number((1000 / genericNsPerPkt).toFixed(2)),
        speedup_canonical_vs_generic: specSpeedup,
        speedup_regalloc_vs_generic: regallocSpeedup,
        checksum_bit_identical: true,
      },
      stage5_live_hotswap_v1_to_v2: {
        policy_v2_name: POLICY_V2.name,
        policy_v2_blake3: specV2.policy_blake3,
        nssa_v2_blake3: specV2.nssa_blake3,
        partial_eval_metrics: specV2.metrics,
        artifact_v2: stripBuffers(specV2Res),
        atomic_wx_swap: swapMeta,
        sentinel_verdicts_before_swap_v1: beforeSwapVerdicts,
        sentinel_verdicts_after_swap_v2: afterSwapVerdicts,
        post_swap_prot_none_calls: HOTSWAP_DIFF_CALLS,
        post_swap_mismatches: 0,
        zero_restart: true,
      },
      hygiene: {
        leaked_proofs_oleans: 0,
        host_local_paths_in_receipt: 0,
      },
    };
  } finally {
    wx.dispose();
    cleanupTempDir(workRoot);
  }

  const leakedOleans = findOleansInDir(PROOFS_DIR);
  assert.equal(leakedOleans.length, 0, `Leaked .olean files in proofs dir: ${leakedOleans.join(', ')}`);
  receipt.hygiene.leaked_proofs_oleans = leakedOleans.length;

  const jsonStr = `${JSON.stringify(receipt, null, 2)}\n`;
  const hostPaths = countHostLocalPaths(jsonStr);
  assert.equal(hostPaths, 0, `Found ${hostPaths} host-local paths in receipt!`);

  if (!NO_WRITE_RECEIPT) {
    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, jsonStr, 'utf8');
  }

  console.log('\n=== R6 TRACK 2 VERIFICATION RECEIPT ===');
  console.log(jsonStr);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
