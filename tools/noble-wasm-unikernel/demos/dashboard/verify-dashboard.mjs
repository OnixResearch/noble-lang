#!/usr/bin/env bun
/**
 * Automated Headless Verification Harness for Noble Multi-Target Live Dashboard
 *
 * Verifies:
 *   1. Zero external CDN / HTTP(S) URLs across dashboard HTML & ESM files (100% offline).
 *   2. Exact numeric agreement between embedded dashboard scaling/bare-metal constants
 *      and committed repo receipts (`nssa15-scaling-perf-receipt.json`, `hw54-loadbearing-virtio1-receipt.json`).
 *   3. Live WASM benchmark suite in `dashboard.mjs`:
 *      - All 5 `.nssa` kernels (`resp_index_lf`, `bytes_eq`, `rfc1071_cksum_u8`, `fnv1a_hash_u8`, `k1_resp_ctrl_scan`)
 *      - `pure_unikernel.nssa` (ARP + ICMP + TCP PING req/s + KV + FIN-ACK)
 *      - `rwkv_tiny.nssa` (live tok/s + exact sample completion)
 *      - `noble_snake.nssa` (live FPS / us-per-frame + 64x64 RGBA pixels + autopilot step)
 *   4. Offline pure-SVG chart generation (linear scaling + throughput comparison).
 *   5. `serve.mjs` serves `/demos/dashboard/`, `/demos/dashboard/index.html`,
 *      `/demos/dashboard/dashboard.mjs`, and all 5 sibling demo links with HTTP 200 OK,
 *      AND `runAllLiveBenchmarks()` passes live over HTTP from `serve.mjs`.
 *   6. Writes `tools/noble-wasm-unikernel/demos/dashboard/receipt.json`.
 */

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

import {
  RECEIPT_PROVENANCE,
  NSSA15_SCALING_POINTS,
  NSSA15_SCALING_SUMMARY,
  BARE_METAL_SCORECARD,
  createDefaultLoader,
  runAllLiveBenchmarks,
  renderScalingChartSvg,
  renderThroughputCompareSvg,
  chooseSnakeAutopilotDir,
  SNAKE_STATE_PTR,
  SNAKE_FB_PTR,
} from './dashboard.mjs';
import { blake3Bytes, bytesToHex } from '../../nssa-to-wasm.mjs';
import { startDevServer } from '../../serve.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const wasmRoot = path.resolve(__dirname, '..', '..');
const repoRoot = path.resolve(wasmRoot, '..', '..');
const textEncoder = new TextEncoder();

function assert(cond, msg) {
  if (!cond) {
    throw new Error(`VERIFICATION FAILED: ${msg}`);
  }
}

function shaBlake3File(filePath) {
  const bytes = fs.readFileSync(filePath);
  return {
    bytes: bytes.byteLength,
    blake3: bytesToHex(blake3Bytes(bytes)),
  };
}

async function main() {
  const tStart = performance.now();
  const checks = [];

  // -------------------------------------------------------------------------
  // 1. Offline Zero-CDN Audit & Honest Trust-Boundary Badge Audit
  // -------------------------------------------------------------------------
  const auditedFiles = ['index.html', 'dashboard.mjs'];
  const externalUrlRegex = /\b(?:https?:\/\/|wss?:\/\/|\/\/cdn\.|fonts\.googleapis\.com|unpkg\.com|jsdelivr\.net|cdnjs\.)/gi;

  const htmlSrc = fs.readFileSync(path.join(__dirname, 'index.html'), 'utf8');
  const mjsSrc = fs.readFileSync(path.join(__dirname, 'dashboard.mjs'), 'utf8');

  for (const [name, content] of [
    ['index.html', htmlSrc],
    ['dashboard.mjs', mjsSrc],
  ]) {
    const matches = content.match(externalUrlRegex);
    assert(!matches || matches.length === 0, `External URL(s) found in ${name}: ${JSON.stringify(matches)}`);
  }

  // Verify honest separation badges & all 5 required 1-click navigation links
  assert(
    htmlSrc.includes('Lean + nanoda_bin Formally Proved (x86_64)'),
    'index.html missing formal x86_64 proved trust badge',
  );
  assert(
    htmlSrc.includes('Runtime-Tested Pure Noble (Browser WASM)'),
    'index.html missing runtime-tested WASM trust badge',
  );
  assert(
    htmlSrc.includes('T1_NATIVE_BYTES') && htmlSrc.includes('T2_PORTABLE_BYTECODE'),
    'index.html missing honest T1_NATIVE_BYTES / T2_PORTABLE_BYTECODE tier badges',
  );
  const expectedLinks = [
    '../../index.html',
    '../../pure-noble-mvp/index.html',
    '../rwkv/index.html',
    '../game/index.html',
    '../../unikernel.html',
  ];
  for (const href of expectedLinks) {
    assert(htmlSrc.includes(`href="${href}"`), `index.html missing required nav link ${href}`);
    const resolved = path.resolve(__dirname, href);
    assert(fs.existsSync(resolved), `Nav link target does not exist on disk: ${href} -> ${resolved}`);
  }

  checks.push({
    name: 'offline_zero_cdn_and_nav_audit',
    ok: true,
    files_audited: auditedFiles,
    external_urls_found: 0,
    nav_links_verified: expectedLinks.length,
    honest_trust_badges_present: true,
  });
  console.log('[PASS 1/6] Offline zero-CDN audit + honest T1/T2 trust badges + 5 nav links verified');

  // -------------------------------------------------------------------------
  // 2. Real Repo Receipt Parity Check (Zero Fabricated Numbers)
  // -------------------------------------------------------------------------
  const scalingReceiptPath = path.join(repoRoot, RECEIPT_PROVENANCE.sources.scaling);
  const hw54ReceiptPath = path.join(repoRoot, RECEIPT_PROVENANCE.sources.bareMetal);
  assert(fs.existsSync(scalingReceiptPath), `Missing scaling receipt: ${scalingReceiptPath}`);
  assert(fs.existsSync(hw54ReceiptPath), `Missing hw54 receipt: ${hw54ReceiptPath}`);

  const scalingReceipt = JSON.parse(fs.readFileSync(scalingReceiptPath, 'utf8'));
  const hw54Receipt = JSON.parse(fs.readFileSync(hw54ReceiptPath, 'utf8'));

  const receiptById = new Map(scalingReceipt.scaling_sweep_0b_to_64kb.table.map((r) => [r.id, r]));
  assert(NSSA15_SCALING_POINTS.length === 5, 'Expected 5 scaling points (512B..64KB)');
  for (const pt of NSSA15_SCALING_POINTS) {
    const ref = receiptById.get(pt.id);
    assert(ref, `Scaling point ${pt.id} missing from repo receipt`);
    assert(pt.callerBytes === ref.caller_bytes, `${pt.id} callerBytes mismatch`);
    assert(pt.linkedImageBytes === ref.linked_image_bytes, `${pt.id} linkedImageBytes mismatch`);
    assert(pt.leanMs === ref.lean_ms, `${pt.id} leanMs mismatch`);
    assert(pt.nanoda8mbMs === ref.nanoda_8mb_ms, `${pt.id} nanoda8mbMs mismatch`);
  }

  const chv = hw54Receipt.live_cloud_hypervisor_modern_virtio1;
  assert(
    BARE_METAL_SCORECARD.coldBootToReadyMs === chv.boot.cold_boot_to_ready_ms,
    'Cloud Hypervisor coldBootToReadyMs mismatch vs hw54 receipt',
  );
  assert(
    BARE_METAL_SCORECARD.pingMinUs === chv.benchmark.ping_single.min_us,
    'Cloud Hypervisor pingMinUs mismatch vs hw54 receipt',
  );
  assert(
    BARE_METAL_SCORECARD.pingP50UsReceipt === chv.benchmark.ping_single.p50_us,
    'Cloud Hypervisor pingP50UsReceipt mismatch vs hw54 receipt',
  );
  assert(
    BARE_METAL_SCORECARD.elfBytes === hw54Receipt.unikernel_elf.cloud_hypervisor_elf_size_bytes,
    'Cloud Hypervisor ELF bytes mismatch vs hw54 receipt',
  );

  checks.push({
    name: 'real_receipt_numeric_parity',
    ok: true,
    scaling_points_matched: NSSA15_SCALING_POINTS.length,
    slope_512b_to_64kb_ms_per_kb: NSSA15_SCALING_SUMMARY.slope512bTo64kbMsPerKb,
    hw54_cold_boot_ms: BARE_METAL_SCORECARD.coldBootToReadyMs,
    hw54_elf_bytes: BARE_METAL_SCORECARD.elfBytes,
  });
  const firstPtS = (NSSA15_SCALING_POINTS[0].nanoda8mbMs / 1000).toFixed(2);
  const lastPtS = (NSSA15_SCALING_POINTS[NSSA15_SCALING_POINTS.length - 1].nanoda8mbMs / 1000).toFixed(2);
  console.log(
    `[PASS 2/6] Real repo receipt parity verified (512B->64KB: ${firstPtS}s->${lastPtS}s, ~${NSSA15_SCALING_SUMMARY.slope512bTo64kbMsPerKb} ms/KB)`,
  );

  // -------------------------------------------------------------------------
  // 2B. Newly Landed 7-Milestone Real Disk Receipt Parity Audit
  // -------------------------------------------------------------------------
  const milestoneReceiptPaths = {
    nssa16: 'verification/gpu-lower/receipts/nssa16-contract-swap-receipt.json',
    nssa3a: 'verification/gpu-lower/receipts/nssa3a-virtio-dma-receipt.json',
    hw55: 'verification/gpu-lower/receipts/hw55-4kernel-unikernel-receipt.json',
    nobleCore: 'tools/noble-core/receipts/noble-core-hourglass-receipt.json',
    omniActors: 'verification/gpu-lower/receipts/omni-actors-receipt.json',
    specDossier: 'tools/noble-spec-dossier/receipts/spec-dossier-receipt.json',
    checkEnv: 'verification/gpu-lower/receipts/check-env-receipt.json',
  };

  const loadedMilestones = {};
  const milestoneReceiptMeta = {};
  for (const [key, rel] of Object.entries(milestoneReceiptPaths)) {
    const abs = path.join(repoRoot, rel);
    assert(fs.existsSync(abs), `Missing newly landed receipt on disk: ${rel}`);
    loadedMilestones[key] = JSON.parse(fs.readFileSync(abs, 'utf8'));
    milestoneReceiptMeta[key] = { path: rel, ...shaBlake3File(abs) };
  }

  // NSSA-1.6 parity
  const r16 = loadedMilestones.nssa16;
  assert(r16.status === 'PASS', 'nssa16 receipt status != PASS');
  const sp64 = `${r16.zen5_silicon_verification.benchmark_65536b.speedup_avx2_over_base}×`;
  assert(htmlSrc.includes(sp64), `index.html missing NSSA-1.6 speedup ${sp64}`);
  assert(
    htmlSrc.includes(r16.caller_invariance.caller_ssa_blake3.slice(0, 12)),
    'index.html missing NSSA-1.6 caller_ssa_blake3 prefix',
  );
  assert(
    htmlSrc.includes(r16.contract.contract_blake3.slice(0, 12)),
    'index.html missing NSSA-1.6 contract_blake3 prefix',
  );
  assert(
    htmlSrc.includes('E_PCC_CONTRACT_ISA_UNSUPPORTED'),
    'index.html missing NSSA-1.6 InstallOK baseline rejection code',
  );

  // NSSA-3A parity
  const r3a = loadedMilestones.nssa3a;
  assert(r3a.status === 'PASS', 'nssa3a receipt status != PASS');
  const mCycles = `${r3a.silicon_fuzz.million_cycles_per_sec.toFixed(2)}M cycles/s`;
  const nsCycle = `${r3a.silicon_fuzz.ns_per_cycle.toFixed(2)} ns/cycle`;
  assert(htmlSrc.includes(mCycles), `index.html missing NSSA-3A ${mCycles}`);
  assert(htmlSrc.includes(nsCycle), `index.html missing NSSA-3A ${nsCycle}`);
  assert(
    htmlSrc.includes(r3a.silicon_fuzz.full_cycles.toLocaleString('en-US')),
    'index.html missing NSSA-3A Zen 5 PROT_NONE full cycles',
  );

  // HW-55 parity
  const r55 = loadedMilestones.hw55;
  assert(r55.status === 'PASS', 'hw55 receipt status != PASS');
  const hw55Req = `${(r55.live_cloud_hypervisor_4kernel.benchmark.set_pipe64.ops_per_sec / 1000).toFixed(1)}k req/s`;
  const hw55P50 = `${r55.live_cloud_hypervisor_4kernel.benchmark.ping_single.p50_us} µs p50`;
  assert(htmlSrc.includes(hw55Req), `index.html missing HW-55 ${hw55Req}`);
  assert(htmlSrc.includes(hw55P50), `index.html missing HW-55 ${hw55P50}`);
  assert(
    r55.live_security_and_loadbearing_controls.in_guest_4slot_rx_blake3_tamper_controls.length === 4 &&
      htmlSrc.includes('4/4 TAMPER HALTS'),
    'index.html missing HW-55 4/4 slot tamper halts',
  );

  // Noble Core + T2 WASM parity
  const rCore = loadedMilestones.nobleCore;
  assert(rCore.verdict === 'PASS', 'noble-core receipt verdict != PASS');
  const matchStr = `${rCore.lean_wasm_byte_crosscheck.functions_matched}/${rCore.lean_wasm_byte_crosscheck.total_functions}`;
  const bunStr = `${rCore.live_bun_wasm_execution.total_differential_checks.toLocaleString('en-US')}/${rCore.live_bun_wasm_execution.total_differential_checks.toLocaleString('en-US')}`;
  assert(htmlSrc.includes(`${matchStr} Match`), `index.html missing Noble Core ${matchStr}`);
  assert(htmlSrc.includes(bunStr), `index.html missing Noble Core ${bunStr}`);
  assert(
    htmlSrc.includes(`${rCore.lean_kernel_verification.nanoda_ms} ms nanoda_bin`),
    'index.html missing Noble Core nanoda_bin timing',
  );

  // NobleOmniActorsSem parity
  const rOmni = loadedMilestones.omniActors;
  assert(rOmni.status === 'PASS', 'omni-actors receipt status != PASS');
  const omniThms = `${rOmni.proof_module.exported_theorem_count}/${rOmni.proof_module.exported_theorem_count} Theorems`;
  assert(htmlSrc.includes(omniThms), `index.html missing NobleOmniActorsSem ${omniThms}`);
  assert(
    htmlSrc.includes(`${rOmni.formal_verification.nanoda_bin.wall_ms} ms nanoda_bin`),
    'index.html missing NobleOmniActorsSem nanoda_bin timing',
  );
  assert(htmlSrc.includes('OnixResearch/inets'), 'index.html missing OnixResearch/inets bridge reference');

  // 4-Layer Spec Dossier parity
  const rSpec = loadedMilestones.specDossier;
  assert(rSpec.status === 'PASS', 'spec-dossier receipt status != PASS');
  assert(
    htmlSrc.includes(`${rSpec.checks_passed}/${rSpec.checks_total} PASS`),
    'index.html missing Spec Dossier 7/7 PASS',
  );
  assert(
    htmlSrc.includes(`${rSpec.checks[4].killed_count}/${rSpec.checks[4].total_mutants} (100%) mutation kill rate`),
    'index.html missing Spec Dossier 5/5 (100%) mutation kill rate',
  );
  assert(
    htmlSrc.includes(`${Object.keys(rSpec.identity_layers.abi_ids).length} target fabrics`),
    'index.html missing Spec Dossier 6 target fabrics',
  );

  // Verified check_env ISA Guard parity
  const rEnv = loadedMilestones.checkEnv;
  assert(rEnv.status === 'PASS', 'check-env receipt status != PASS');
  const envThms = `${rEnv.proof_module.exported_theorem_count}/${rEnv.proof_module.exported_theorem_count} Theorems`;
  const envChecks = `${rEnv.silicon_verification.total_silicon_checks.toLocaleString('en-US')} Zen 5 Checks`;
  assert(htmlSrc.includes(envThms), `index.html missing check_env ${envThms}`);
  assert(htmlSrc.includes(envChecks), `index.html missing check_env ${envChecks}`);
  assert(
    htmlSrc.includes(`${rEnv.kernels.noble_check_env_x86.bytes} B live`),
    'index.html missing check_env 225 B live size',
  );
  assert(
    htmlSrc.includes(rEnv.silicon_verification.host_xcr0_lo_hex),
    'index.html missing check_env live Zen 5 XCR0 hex',
  );
  assert(
    htmlSrc.includes('check_env_establishes_InstallOK'),
    'index.html missing check_env_establishes_InstallOK theorem reference',
  );

  checks.push({
    name: 'newly_landed_7_receipts_parity_and_tier_badges',
    ok: true,
    receipts_verified: Object.keys(milestoneReceiptPaths).length,
    honest_tier_badges: ['T1_NATIVE_BYTES', 'T2_PORTABLE_BYTECODE', '4-LAYER CA IDENTITY'],
    nssa16_speedup_64kb: r16.zen5_silicon_verification.benchmark_65536b.speedup_avx2_over_base,
    nssa3a_million_cycles_per_sec: r3a.silicon_fuzz.million_cycles_per_sec,
    hw55_set_pipe64_ops_per_sec: r55.live_cloud_hypervisor_4kernel.benchmark.set_pipe64.ops_per_sec,
    noble_core_bun_checks: rCore.live_bun_wasm_execution.total_differential_checks,
    omni_actors_theorems: rOmni.proof_module.exported_theorem_count,
    spec_dossier_checks: `${rSpec.checks_passed}/${rSpec.checks_total}`,
    check_env_theorems: rEnv.proof_module.exported_theorem_count,
    check_env_silicon_checks: rEnv.silicon_verification.total_silicon_checks,
  });
  console.log(
    `[PASS 3/6] Newly landed 7-milestone real disk receipt parity verified (NSSA-1.6 ${sp64}, NSSA-3A ${mCycles}, HW-55 ${hw55Req}, Core ${matchStr}, Omni ${omniThms}, Dossier 7/7, check_env ${envThms})`,
  );

  // -------------------------------------------------------------------------
  // 3. Run dashboard.mjs Live WASM Benchmark Suite in Bun (All 8 Artifacts!)
  // -------------------------------------------------------------------------
  const dashboardUrl = pathToFileURL(path.join(__dirname, 'dashboard.mjs'));
  const fsReadText = async (relPath) => {
    const fileUrl = new URL(relPath, dashboardUrl);
    return fs.readFileSync(fileURLToPath(fileUrl), 'utf8');
  };

  const liveBench = await runAllLiveBenchmarks({
    readText: fsReadText,
    kernelIters: 10000,
    tcpIters: 1500,
    rwkvSteps: 1500,
    snakeFrames: 1000,
  });

  assert(liveBench.allPassed, 'Not all live WASM benchmarks passed');
  assert(liveBench.totalArtifacts === 8 && liveBench.passedArtifacts === 8, 'Expected 8/8 pure-Noble artifacts');
  assert(liveBench.kernels.length === 5, 'Expected 5 core kernels');

  for (const k of liveBench.kernels) {
    assert(k.checkPassed, `Kernel ${k.id} failed check`);
    assert(k.wasmBytes > 0 && k.opsPerSec > 0, `Kernel ${k.id} invalid telemetry`);
    assert(/^[0-9a-f]{64}$/.test(k.canonicalBlake3), `Kernel ${k.id} invalid canonical BLAKE3`);
  }

  // Pure unikernel assertions
  const u = liveBench.unikernel;
  assert(u.pass && u.cLines === 0 && u.wasmBytes === 13820, `Unexpected pure_unikernel size: ${u.wasmBytes}`);
  assert(u.arp.ok && u.icmp.ok && u.tcpKvOk && u.finAckVerified, 'pure_unikernel protocol checks failed');
  assert(u.tcpPingReqPerSec > 10000, `pure_unikernel TCP PING req/s unexpectedly low: ${u.tcpPingReqPerSec}`);

  // RWKV assertions
  const r = liveBench.rwkv;
  assert(r.pass && r.cLines === 0 && r.wasmBytes === 2697, `Unexpected rwkv_tiny size: ${r.wasmBytes}`);
  assert(r.sampleExactMatch, `RWKV sample mismatch: ${r.sampleCompletion}`);
  assert(r.tokensPerSec > 10000, `RWKV tok/s unexpectedly low: ${r.tokensPerSec}`);
  // Test interactive secondary prompt via returned runner
  const secondGen = r._runner.generate('ping ');
  assert(
    secondGen.fullText === 'ping pong verified by nanoda.',
    `RWKV secondary prompt mismatch: ${secondGen.fullText}`,
  );

  // Snake assertions + autopilot preview smoke test
  const s = liveBench.snake;
  assert(s.pass && s.cLines === 0 && s.wasmBytes === 5114, `Unexpected noble_snake size: ${s.wasmBytes}`);
  assert(s.opaquePixels === 4096, `Snake framebuffer pixel count mismatch: ${s.opaquePixels}`);
  assert(s.theoreticalFps > 1000, `Snake FPS unexpectedly low: ${s.theoreticalFps}`);
  for (let step = 0; step < 12; step++) {
    const d = chooseSnakeAutopilotDir(s._live.stateView);
    s._live.snake_tick(SNAKE_STATE_PTR, SNAKE_FB_PTR, d);
  }
  assert(Number(s._live.stateView[4]) >= 12, 'Snake autopilot ticks did not advance');

  checks.push({
    name: 'live_wasm_benchmark_suite_8_of_8',
    ok: true,
    total_artifacts: liveBench.totalArtifacts,
    passed_artifacts: liveBench.passedArtifacts,
    total_wasm_bytes: liveBench.totalWasmBytes,
    total_suite_ms: liveBench.totalSuiteMs,
    kernels_passed: liveBench.kernels.length,
    pure_unikernel_tcp_ping_req_s: u.tcpPingReqPerSec,
    rwkv_tok_s: r.tokensPerSec,
    snake_fps: s.theoreticalFps,
    snake_us_per_frame: s.usPerFrame,
  });
  console.log(
    `[PASS 4/6] 8/8 Live Pure-Noble WASM benchmarks PASS in ${liveBench.totalSuiteMs} ms ` +
      `(unikernel=${u.tcpPingReqPerSec.toLocaleString()} req/s, rwkv=${r.tokensPerSec.toLocaleString()} tok/s, snake=${s.theoreticalFps.toLocaleString()} FPS)`,
  );

  // -------------------------------------------------------------------------
  // 4. Offline SVG Charts Verification
  // -------------------------------------------------------------------------
  const scalingSvg = renderScalingChartSvg();
  const throughputSvg = renderThroughputCompareSvg(u.tcpPingReqPerSec);
  assert(scalingSvg.startsWith('<svg ') && scalingSvg.endsWith('</svg>'), 'Invalid scaling SVG');
  assert(throughputSvg.startsWith('<svg ') && throughputSvg.endsWith('</svg>'), 'Invalid throughput SVG');
  assert(
    scalingSvg.includes(`${firstPtS}s`) && scalingSvg.includes(`${lastPtS}s`),
    `Scaling SVG missing endpoint labels (${firstPtS}s / ${lastPtS}s)`,
  );
  assert(
    scalingSvg.includes(`${NSSA15_SCALING_SUMMARY.slope512bTo64kbMsPerKb} ms / KB`),
    `Scaling SVG missing linear slope callout (${NSSA15_SCALING_SUMMARY.slope512bTo64kbMsPerKb} ms / KB)`,
  );
  assert(!externalUrlRegex.test(scalingSvg) && !externalUrlRegex.test(throughputSvg), 'External URL found in SVG');

  checks.push({
    name: 'offline_svg_charts_generation',
    ok: true,
    scaling_svg_bytes: textEncoder.encode(scalingSvg).byteLength,
    throughput_svg_bytes: textEncoder.encode(throughputSvg).byteLength,
  });
  console.log('[PASS 5/6] Offline SVG linear-scaling & throughput charts verified');

  // -------------------------------------------------------------------------
  // 5. `serve.mjs` HTTP 200 Serving + Live Over-HTTP Benchmark Check
  // -------------------------------------------------------------------------
  const server = startDevServer({ host: '127.0.0.1', port: 0, rootDir: wasmRoot });
  const baseUrl = `http://${server.hostname}:${server.port}`;
  const httpEndpoints = [];

  try {
    const endpointsToCheck = [
      ['/demos/dashboard/', 'text/html'],
      ['/demos/dashboard/index.html', 'text/html'],
      ['/demos/dashboard/dashboard.mjs', 'text/javascript'],
      ['/index.html', 'text/html'],
      ['/pure-noble-mvp/index.html', 'text/html'],
      ['/demos/rwkv/index.html', 'text/html'],
      ['/demos/game/index.html', 'text/html'],
      ['/unikernel.html', 'text/html'],
      ['/nssa-to-wasm.mjs', 'text/javascript'],
      ['/studio.mjs', 'text/javascript'],
      ['/pure-noble-mvp/pure-vm.mjs', 'text/javascript'],
      ['/pure-noble-mvp/pure_unikernel.nssa', 'text/plain'],
      ['/demos/rwkv/rwkv_tiny.nssa', 'text/plain'],
      ['/demos/rwkv/rwkv-weights.json', 'application/json'],
      ['/demos/game/noble_snake.nssa', 'text/plain'],
    ];

    for (const [ep, expectedMime] of endpointsToCheck) {
      const resp = await fetch(`${baseUrl}${ep}`);
      const ct = resp.headers.get('content-type') || '';
      const buf = await resp.arrayBuffer();
      assert(
        resp.status === 200 && ct.includes(expectedMime) && buf.byteLength > 0,
        `HTTP check failed for ${ep}: status=${resp.status}, ct=${ct}, bytes=${buf.byteLength}`,
      );
      httpEndpoints.push({
        path: ep,
        status: resp.status,
        content_type: ct,
        bytes: buf.byteLength,
      });
    }

    // Also run the live benchmark suite fetching every asset over HTTP just like a browser!
    const httpBench = await runAllLiveBenchmarks({
      readText: createDefaultLoader(`${baseUrl}/demos/dashboard/dashboard.mjs`),
      kernelIters: 2000,
      tcpIters: 300,
      rwkvSteps: 300,
      snakeFrames: 200,
    });
    assert(httpBench.allPassed && httpBench.passedArtifacts === 8, 'Over-HTTP benchmark run did not pass 8/8');

    checks.push({
      name: 'serve_mjs_http_200_and_live_fetch',
      ok: true,
      endpoints_verified: httpEndpoints.length,
      over_http_live_benchmarks_passed: `${httpBench.passedArtifacts}/${httpBench.totalArtifacts}`,
    });
    console.log(
      `[PASS 6/6] serve.mjs HTTP 200 verified (${httpEndpoints.length} endpoints) + live over-HTTP 8/8 suite PASS`,
    );
  } finally {
    server.stop(true);
  }

  // -------------------------------------------------------------------------
  // Write Deterministic Verification Receipt (`receipt.json`)
  // -------------------------------------------------------------------------
  const totalWallMs = Number((performance.now() - tStart).toFixed(2));
  const receipt = {
    schema: 'noble-multi-target-live-dashboard-receipt/v1',
    timestamp_utc: new Date().toISOString(),
    status: 'PASS',
    all_passed: true,
    total_checks: checks.length,
    passed_checks: checks.filter((c) => c.ok).length,
    total_wall_ms: totalWallMs,
    zero_external_deps: true,
    zero_cdn_urls: true,
    files: {
      'index.html': shaBlake3File(path.join(__dirname, 'index.html')),
      'dashboard.mjs': shaBlake3File(path.join(__dirname, 'dashboard.mjs')),
    },
    receipt_provenance: RECEIPT_PROVENANCE,
    newly_landed_milestone_receipts: milestoneReceiptMeta,
    live_wasm_benchmarks: {
      total_artifacts: liveBench.totalArtifacts,
      passed_artifacts: liveBench.passedArtifacts,
      total_wasm_bytes: liveBench.totalWasmBytes,
      total_suite_ms: liveBench.totalSuiteMs,
      kernels: liveBench.kernels.map((k) => ({
        id: k.id,
        export_name: k.exportName,
        wasm_bytes: k.wasmBytes,
        compile_ms: k.compileMs,
        canonical_blake3: k.canonicalBlake3,
        wasm_blake3: k.wasmBlake3,
        check_passed: k.checkPassed,
        check_summary: k.checkSummary,
        iterations: k.iterations,
        ops_per_sec: k.opsPerSec,
        per_call_us: k.perCallUs,
        throughput: k.throughputDisplay,
      })),
      pure_unikernel: {
        wasm_bytes: u.wasmBytes,
        c_lines: u.cLines,
        compile_ms: u.compileMs,
        source_blake3: u.sourceBlake3,
        wasm_blake3: u.wasmBlake3,
        arp_mac: u.arp.mac,
        arp_ip: u.arp.ip,
        icmp_rtt_us: u.icmp.rttUs,
        tcp_kv_ok: u.tcpKvOk,
        fin_ack_verified: u.finAckVerified,
        tcp_ping_iters: u.tcpIters,
        tcp_ping_req_per_sec: u.tcpPingReqPerSec,
        tcp_ping_us_per_req: u.tcpPingUsPerReq,
      },
      rwkv_tiny: {
        wasm_bytes: r.wasmBytes,
        c_lines: r.cLines,
        compile_ms: r.compileMs,
        source_blake3: r.sourceBlake3,
        wasm_blake3: r.wasmBlake3,
        dim: r.dim,
        vocab: r.vocab,
        total_params: r.totalParams,
        sample_prompt: r.samplePrompt,
        sample_completion: r.sampleCompletion,
        sample_exact_match: r.sampleExactMatch,
        bench_steps: r.steps,
        tokens_per_sec: r.tokensPerSec,
        us_per_token: r.usPerToken,
      },
      noble_snake: {
        wasm_bytes: s.wasmBytes,
        c_lines: s.cLines,
        compile_ms: s.compileMs,
        source_blake3: s.sourceBlake3,
        wasm_blake3: s.wasmBlake3,
        framebuffer: `${s.fbWidth}x${s.fbHeight} RGBA (${s.opaquePixels} opaque px)`,
        bench_frames: s.frames,
        theoretical_fps: s.theoreticalFps,
        us_per_frame: s.usPerFrame,
      },
    },
    http_endpoints: httpEndpoints,
    checks,
  };

  const receiptPath = path.join(__dirname, 'receipt.json');
  fs.writeFileSync(receiptPath, `${JSON.stringify(receipt, null, 2)}\n`, 'utf8');
  console.log(`\nWrote receipt -> ${path.relative(repoRoot, receiptPath)} (${totalWallMs} ms total)`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
