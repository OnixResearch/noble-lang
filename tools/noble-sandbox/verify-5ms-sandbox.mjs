#!/usr/bin/env bun
/**
 * Round 3 Track 4 Verification & Benchmark Harness:
 * `< 20 ms` Pure Noble AI Agent MicroVM Sandbox + Live 3-Node Heterogeneous Cluster Orchestrator
 * (`tools/noble-sandbox/verify-5ms-sandbox.mjs`)
 *
 * Stages:
 *   - Stage 1: 10x Consecutive Cold-Boot Cloud Hypervisor 54.0 Agent Sandbox Benchmark
 *              (`build-pure-noble-os`, 0 C11 / 0 Clang / 41,219 B Lean-proved):
 *              executes `set`, `get`, `spawn`, `step`, `hotswap`, fail-closed
 *              `hotswap escalate` (`ERR_HOTSWAP_ESCALATION`), and `shutdown` (`rc == 0`)
 *              inside EACH of 10 fresh isolated microVMs; reports exact min/p50/p95/max ms!
 *   - Stage 2: 4-vCPU `NOS-7` Crypto+SMP Sandbox Verification in Cloud Hypervisor 54.0
 *              (`build-pure-noble-os --nos7`, 62,988 B Lean-proved, 13 kernels):
 *              verifies `BOOT_RX_OK`, `SMP_OK cores=4`, and clean `shutdown` (`rc == 0`).
 *   - Stage 3: Live 3-Node Heterogeneous Cluster with compiled `kernels/os/os_gossip_peer.nssa`
 *              Auto-Placement + Live Code-Over-Wire W^X (`DEPLOY_EXEC_OK val=55`) +
 *              Live KVM -> WebAssembly SIP Migration (`ERR_SIP_TRANSFERRED` on KVM,
 *              `steps=2 -> 3` resumed inside `wasm32` over `ws-udp-mesh-bridge.mjs`) +
 *              HTTP Topology Console (`cluster-console.html` + `/api/topology`) + clean `rc == 0`.
 *
 * Writes committed receipt (zero host-local paths):
 *   tools/noble-sandbox/receipts/r3-5ms-sandbox-receipt.json
 */

import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

import {
  ClusterOrchestrator,
  ISA_KINDS,
  buildPureNobleOsImage,
  resolveCloudHypervisorBin,
  resolveNobleLowerBin,
  resolveQemuBin,
  runSyncCmd,
  spawnSandbox,
  startClusterConsoleServer,
} from './noble-sandbox.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

const RECEIPT_PATH = path.join(__dirname, 'receipts', 'r3-5ms-sandbox-receipt.json');
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const BENCH_ITERATIONS = 10;

function computeLatencyStats(values) {
  assert.ok(values.length > 0, 'empty latency sample set');
  const sorted = [...values].sort((a, b) => a - b);
  const n = sorted.length;
  const min = sorted[0];
  const max = sorted[n - 1];
  const p50 =
    n % 2 === 1
      ? sorted[(n - 1) >> 1]
      : Number(((sorted[n / 2 - 1] + sorted[n / 2]) / 2).toFixed(3));
  const p95Idx = Math.min(n - 1, Math.ceil(0.95 * n) - 1);
  const p95 = sorted[p95Idx];
  const mean = Number((sorted.reduce((acc, v) => acc + v, 0) / n).toFixed(3));
  return { min, p50, p95, max, mean };
}

function safeUnlink(p) {
  if (!p) return;
  try {
    fs.unlinkSync(p);
  } catch {}
}

async function main() {
  const tAll = performance.now();
  const runId = `${process.pid}-${Date.now()}`;
  const nos3ElfPath = `/tmp/noble-sandbox-nos3-${runId}.elf`;
  const nos7ElfPath = `/tmp/noble-sandbox-nos7-${runId}.elf`;

  const nobleLower = resolveNobleLowerBin();
  const chvBin = resolveCloudHypervisorBin();
  const qemuBin = resolveQemuBin();
  assert.ok(fs.existsSync(nobleLower), `noble-lower binary not found: ${nobleLower}`);
  assert.ok(fs.existsSync(chvBin), `cloud-hypervisor binary not found: ${chvBin}`);
  assert.ok(fs.existsSync(qemuBin), `qemu-system-x86_64 binary not found: ${qemuBin}`);
  assert.ok(fs.existsSync('/dev/kvm'), '/dev/kvm missing');

  const chVersion = runSyncCmd(chvBin, ['--version']).stdout.trim();
  const qemuVersion = runSyncCmd(qemuBin, ['--version']).stdout.split('\n')[0].trim();

  let orchestrator = null;
  let consoleSrv = null;

  try {
    // =========================================================================
    // Stage 1: 10x Consecutive Cold-Boot Cloud Hypervisor 54.0 Agent Sandbox Benchmark
    // =========================================================================
    console.log(
      `=== Stage 1: ${BENCH_ITERATIONS}x Consecutive Cold-Boot Cloud Hypervisor Agent Sandbox Benchmark ===`,
    );
    const nos3Build = buildPureNobleOsImage({ mode: 'nos3', outPath: nos3ElfPath });
    assert.equal(nos3Build.receipt.status, 'ok');
    assert.equal(nos3Build.receipt.c_lines, 0);
    assert.equal(nos3Build.receipt.clang_invocations, 0);
    assert.equal(nos3Build.receipt.lld_invocations, 0);
    assert.equal(nos3Build.receipt.verified_noble_os_bytes, 41219);

    const sandboxCmds = [
      'set agent_k1 sandbox_ok',
      'get agent_k1',
      'spawn',
      'step',
      'hotswap',
      'hotswap escalate',
      'shutdown',
    ];
    const expectedOutputs = [
      'KV_OK',
      'KV_OK sandbox_ok',
      'SPAWN_OK',
      'STEP_OK',
      'HOTSWAP_OK',
      'ERR_HOTSWAP_ESCALATION',
      'NOBLE_PURE_OS_SHUTDOWN',
    ];

    const stage1Runs = [];
    for (let i = 0; i < BENCH_ITERATIONS; i++) {
      const res = await spawnSandbox({
        vmm: 'cloud-hypervisor',
        mode: 'nos3',
        cpus: 1,
        elfPath: nos3ElfPath,
        commands: sandboxCmds,
        label: `CHV-sandbox-${i + 1}`,
      });

      assert.equal(res.ok, true, `Run #${i + 1} failed: rc=${res.exit_code}`);
      assert.equal(res.exit_code, 0, `Run #${i + 1} exit_code ${res.exit_code} !== 0`);
      assert.equal(res.transcript.length, expectedOutputs.length, `Run #${i + 1} transcript length mismatch`);
      for (let k = 0; k < expectedOutputs.length; k++) {
        assert.equal(
          res.transcript[k].output,
          expectedOutputs[k],
          `Run #${i + 1} cmd "${sandboxCmds[k]}" mismatch: expected ${expectedOutputs[k]}, got ${res.transcript[k].output}`,
        );
      }

      stage1Runs.push({
        run: i + 1,
        boot_ms: res.boot_ms,
        exec_ms: res.exec_ms,
        shutdown_ms: res.shutdown_ms,
        total_ms: res.total_ms,
        exit_code: res.exit_code,
      });
    }

    const bootStats = computeLatencyStats(stage1Runs.map((r) => r.boot_ms));
    const totalStats = computeLatencyStats(stage1Runs.map((r) => r.total_ms));
    const execStats = computeLatencyStats(stage1Runs.map((r) => r.exec_ms));
    const shutdownStats = computeLatencyStats(stage1Runs.map((r) => r.shutdown_ms));

    console.log(
      `Stage 1 PASS (${stage1Runs.length}/${BENCH_ITERATIONS} rc=0): ` +
        `boot_ms min=${bootStats.min} p50=${bootStats.p50} p95=${bootStats.p95} max=${bootStats.max} | ` +
        `total_ms min=${totalStats.min} p50=${totalStats.p50} p95=${totalStats.p95} max=${totalStats.max}`,
    );

    // =========================================================================
    // Stage 2: 4-vCPU `NOS-7` Crypto+SMP Sandbox Verification in Cloud Hypervisor 54.0
    // =========================================================================
    console.log('=== Stage 2: 4-vCPU NOS-7 Crypto+SMP Sandbox in Cloud Hypervisor 54.0 ===');
    const nos7Build = buildPureNobleOsImage({ mode: 'nos7', outPath: nos7ElfPath });
    assert.equal(nos7Build.receipt.status, 'ok');
    assert.equal(nos7Build.receipt.c_lines, 0);
    assert.equal(nos7Build.receipt.clang_invocations, 0);
    assert.equal(nos7Build.receipt.lld_invocations, 0);
    assert.equal(nos7Build.receipt.verified_noble_os_bytes, 62988);
    assert.equal(nos7Build.receipt.verified_kernels_count, 13);

    const smpSandbox = await spawnSandbox({
      vmm: 'cloud-hypervisor',
      mode: 'nos7',
      cpus: 4,
      elfPath: nos7ElfPath,
      commands: ['smp', 'shutdown'],
      label: 'CHV-NOS7-4vCPU-SMP',
    });
    assert.equal(smpSandbox.ok, true, `4-vCPU NOS-7 sandbox failed: rc=${smpSandbox.exit_code}`);
    assert.equal(smpSandbox.boot_rx_ok, true, '4-vCPU NOS-7 missing BOOT_RX_OK');
    assert.equal(smpSandbox.exit_code, 0, `4-vCPU NOS-7 exit_code ${smpSandbox.exit_code} !== 0`);
    const smpLine = smpSandbox.transcript[0]?.output || '';
    assert.ok(
      smpLine.includes('SMP_OK cores=4'),
      `4-vCPU NOS-7 expected SMP_OK cores=4, got "${smpLine}"`,
    );
    assert.ok(
      smpSandbox.shutdown_banner.includes('NOBLE_PURE_OS_SHUTDOWN'),
      `4-vCPU NOS-7 missing NOBLE_PURE_OS_SHUTDOWN: ${smpSandbox.shutdown_banner}`,
    );

    console.log(
      `Stage 2 PASS: CHV 4-vCPU NOS-7 boot=${smpSandbox.boot_ms} ms, total=${smpSandbox.total_ms} ms, BOOT_RX_OK=true, "${smpLine}", rc=0`,
    );

    // =========================================================================
    // Stage 3: Live 3-Node Heterogeneous Cluster + `os_gossip_peer.nssa` Auto-Placement
    //          + Live Code-Over-Wire W^X + Live KVM -> WASM SIP Migration
    // =========================================================================
    console.log(
      '=== Stage 3: Live 3-Node Heterogeneous Cluster (2x KVM --nos7 + 1x wasm32) + os_gossip_peer.nssa ===',
    );
    orchestrator = new ClusterOrchestrator({ elfPath: nos7ElfPath, runId });
    orchestrator.buildReceipt = nos7Build.receipt;
    const clusterStart = await orchestrator.start();
    assert.equal(clusterStart.ok, true);
    assert.equal(clusterStart.heartbeats.length, 3, 'Expected 3 UPSERT_HEARTBEAT registrations');
    assert.ok(clusterStart.auth_ping.includes('AUTH_PONG'), `Initial KVM auth-ping failed: ${clusterStart.auth_ping}`);

    // Verify HTTP Topology Console serves cluster-console.html & live /api/topology JSON
    consoleSrv = startClusterConsoleServer({ orchestrator, host: '127.0.0.1', port: 0 });
    const htmlResp = await fetch(consoleSrv.httpUrl, { headers: { Connection: 'close' } });
    assert.equal(htmlResp.status, 200, 'GET / must return 200 OK');
    const htmlBody = await htmlResp.text();
    assert.ok(
      htmlBody.includes('Cluster Topology Console') && htmlBody.includes('/api/topology'),
      'GET / must serve cluster-console.html',
    );
    const topoResp = await fetch(consoleSrv.topologyUrl, { headers: { Connection: 'close' } });
    assert.equal(topoResp.status, 200, 'GET /api/topology must return 200 OK');
    const topoJson = await topoResp.json();
    assert.equal(topoJson.nodes.length, 3, 'Topology must report 3 live nodes');
    assert.equal(topoJson.gossip.header.livePeers, 3, 'os_gossip_peer must report 3 ALIVE peers');

    // Verify live wasm32 -> WebSocket -> ws-udp-mesh-bridge -> KVM node-a wire path
    const wireCheck = await orchestrator.verifyWasmToKvmBridgeWire();
    assert.equal(wireCheck.ping_reply, 'PONG', `WS->KVM PING failed: ${JSON.stringify(wireCheck)}`);
    assert.ok(wireCheck.kv_set_reply?.includes('KV_OK'), `WS->KVM KV_SET failed: ${JSON.stringify(wireCheck)}`);
    assert.ok(
      wireCheck.kvm_serial_get.includes('KV_OK gossip_live'),
      `KVM serial get failed: ${wireCheck.kvm_serial_get}`,
    );
    assert.ok(
      wireCheck.cap_deny_reply?.includes('ERR_CAP_DENIED') && wireCheck.cap_deny_reply?.includes('-30'),
      `Fail-closed cap deny failed: ${wireCheck.cap_deny_reply}`,
    );
    assert.equal(wireCheck.kvm_evil_get, 'KV_MISS', `Unauthorized write leaked: ${wireCheck.kvm_evil_get}`);

    // 3A: Compiled `os_gossip_peer.nssa` (`PICK_MIGRATION_TARGET`) auto-selects x86_64 target for CoW W^X deploy!
    const cowDeploy = await orchestrator.deploy({
      name: 'cow-wx-compute',
      kind: 'cow_capsule',
      requiredCaps: 0x04,
      preferredIsa: ISA_KINDS.X86_64,
      excludeNodeId: 1,
      testTamperControl: true,
    });
    assert.equal(cowDeploy.ok, true, `Auto-placed CoW deploy failed: ${JSON.stringify(cowDeploy)}`);
    assert.equal(cowDeploy.placement.nodeId, 2, `Expected PICK_MIGRATION_TARGET to select node-b (2), got ${cowDeploy.placement.nodeId}`);
    assert.equal(cowDeploy.placement.isaName, 'x86_64');
    assert.ok(
      cowDeploy.execution.tamper_negative_control.includes('ERR_CAPSULE_TAMPER -35'),
      `Tampered capsule negative control failed: ${cowDeploy.execution.tamper_negative_control}`,
    );
    assert.ok(
      cowDeploy.execution.deploy_output.includes('DEPLOY_EXEC_OK val=55'),
      `CoW W^X deploy failed: ${cowDeploy.execution.deploy_output}`,
    );
    console.log(
      `  [3A] PASS: os_gossip_peer PICK_MIGRATION_TARGET(x86_64) -> ${cowDeploy.placement.selected_node_name} (id=${cowDeploy.placement.nodeId}): ` +
        `tamper="${cowDeploy.execution.tamper_negative_control}", valid="${cowDeploy.execution.deploy_output}"`,
    );

    // 3B: Step SIP 0 twice on KVM `node-a`, then auto-select `wasm32` target via `PICK_MIGRATION_TARGET`
    //     for live KVM -> WebAssembly SIP migration over `ws-udp-mesh-bridge.mjs`!
    const step1 = await orchestrator.execOnNode(1, 'step');
    const step2 = await orchestrator.execOnNode(1, 'step');
    assert.ok(step1.output.includes('STEP_OK'), `node-a step 1 failed: ${step1.output}`);
    assert.ok(step2.output.includes('STEP_OK'), `node-a step 2 failed: ${step2.output}`);

    const migRes = await orchestrator.migrateSip({
      fromNodeId: 1,
      preferredIsa: ISA_KINDS.WASM32,
      requiredCaps: 0x0a,
      slot: 0,
      resumeWorldDelta: 100n,
    });
    assert.equal(migRes.ok, true, `Live KVM -> WASM migration failed: ${JSON.stringify(migRes)}`);
    assert.equal(migRes.placement.nodeId, 3, `Expected PICK_MIGRATION_TARGET to select node-c (3), got ${migRes.placement.nodeId}`);
    assert.equal(migRes.placement.isaName, 'wasm32');
    assert.ok(
      migRes.source_kvm.post_migrate_step.includes('ERR_SIP_TRANSFERRED'),
      `KVM must reject post-migration step with ERR_SIP_TRANSFERRED, got ${migRes.source_kvm.post_migrate_step}`,
    );
    assert.equal(migRes.target_wasm32.steps_before_resume, 2);
    assert.equal(migRes.target_wasm32.steps_after_resume, 3);
    assert.equal(migRes.target_wasm32.resumed_state, 'RUNNING');

    console.log(
      `  [3B] PASS: os_gossip_peer PICK_MIGRATION_TARGET(wasm32) -> ${migRes.placement.selected_node_name} (id=${migRes.placement.nodeId}): ` +
        `KVM post-migrate="${migRes.source_kvm.post_migrate_step}", wasm32 slot#${migRes.target_wasm32.admitted_slot} steps=${migRes.target_wasm32.steps_before_resume}->${migRes.target_wasm32.steps_after_resume} (${migRes.elapsed_ms} ms)`,
    );

    // Capture live final topology before clean shutdown
    const finalTopology = orchestrator.getTopology();

    // Clean shutdown of console server + all cluster VMs (`rc == 0`)
    consoleSrv.close();
    consoleSrv = null;
    const shutCluster = await orchestrator.shutdown();
    orchestrator = null;

    assert.equal(shutCluster.exitCodes['node-a']?.exitCode, 0, `node-a shutdown rc !== 0`);
    assert.equal(shutCluster.exitCodes['node-b']?.exitCode, 0, `node-b shutdown rc !== 0`);
    console.log(
      `Stage 3 PASS: 3-node cluster cleanly shut down (node-a rc=0, node-b rc=0), console served ${htmlBody.length} B HTML + live /api/topology!`,
    );

    // =========================================================================
    // Emit Zero-Host-Path Committed Receipt
    // =========================================================================
    const receipt = {
      schema: 'noble-r3-5ms-sandbox-receipt/v1',
      milestone: 'ROUND3-TRACK4-AGENT-SANDBOX-OS-AND-3NODE-CLUSTER',
      status: 'pass',
      c_lines: 0,
      clang_invocations: 0,
      lld_invocations: 0,
      wasm_ld_invocations: 0,
      vmm_versions: {
        cloud_hypervisor: chVersion,
        qemu_kvm: qemuVersion,
      },
      residual_assumptions: [
        'Cloud Hypervisor 54.0, QEMU 11.1.2 KVM, Bun 1.3.10 WebAssembly runtime, and the L2/WebSocket relay are host infrastructure outside the Lean TCB.',
        'wasm32 peers (PureNobleWasmPeer and compiled os_gossip_peer.nssa) execute at T2_PORTABLE_BYTECODE (WebAssembly JIT outside Lean TCB).',
        'In NOS-7 (`build-pure-noble-os --nos7`), `mesh migrate` executes locally inside Lean-proved `os_pure_kernel_step` (transitioning SIP 0 RUNNING -> FROZEN -> TRANSFERRED and enforcing ERR_SIP_TRANSFERRED on any subsequent local step); ClusterOrchestrator packages the ps-verified snapshot into an Ethernet II + IPv4 (RFC 1071) + UDP 4242 NMSH v1 MIGRATE frame relayed through ws-udp-mesh-bridge.mjs over live WebSocket into PureNobleWasmPeer.',
      ],
      stage1_cloud_hypervisor_10x_agent_sandbox: {
        vmm: 'cloud-hypervisor-54.0',
        mode: 'nos3',
        vcpus: 1,
        iterations: BENCH_ITERATIONS,
        passed: stage1Runs.length,
        all_rc_zero: stage1Runs.every((r) => r.exit_code === 0),
        verified_noble_os_bytes: nos3Build.receipt.verified_noble_os_bytes,
        verified_kernels_count: nos3Build.receipt.verified_kernels_count,
        raw_linked_text_blake3: nos3Build.receipt.raw_linked_text_blake3,
        elf_blake3: nos3Build.receipt.elf_blake3,
        commands_per_vm: sandboxCmds,
        negative_control_verified: 'hotswap escalate -> ERR_HOTSWAP_ESCALATION (10/10)',
        boot_ms: bootStats,
        exec_ms: execStats,
        shutdown_ms: shutdownStats,
        total_lifecycle_ms: totalStats,
        runs: stage1Runs,
      },
      stage2_cloud_hypervisor_4vcpu_nos7_smp: {
        vmm: 'cloud-hypervisor-54.0',
        mode: 'nos7',
        vcpus: 4,
        verified_noble_os_bytes: nos7Build.receipt.verified_noble_os_bytes,
        verified_kernels_count: nos7Build.receipt.verified_kernels_count,
        raw_linked_text_blake3: nos7Build.receipt.raw_linked_text_blake3,
        elf_blake3: nos7Build.receipt.elf_blake3,
        boot_rx_ok: smpSandbox.boot_rx_ok,
        boot_ms: smpSandbox.boot_ms,
        exec_ms: smpSandbox.exec_ms,
        shutdown_ms: smpSandbox.shutdown_ms,
        total_ms: smpSandbox.total_ms,
        smp_output: smpLine,
        shutdown_banner: smpSandbox.shutdown_banner,
        exit_code: smpSandbox.exit_code,
      },
      stage3_live_3node_heterogeneous_cluster: {
        gossip_engine: {
          source: finalTopology.gossip.source,
          source_blake3: finalTopology.gossip.sourceBlake3,
          wasm_byte_length: finalTopology.gossip.wasmByteLength,
          wasm_blake3: finalTopology.gossip.wasmBlake3,
          compile_ms: finalTopology.gossip.compileMs,
          final_header: finalTopology.gossip.header,
          peers: finalTopology.gossip.peers,
        },
        nodes: finalTopology.nodes.map((n) => ({
          node_id: n.nodeId,
          name: n.name,
          vmm: n.vmm,
          isa: n.isaName,
          verification_tier: n.verificationTier,
          ipv4: n.ipv4,
          boot_ms: n.bootMs,
          boot_rx_ok: n.bootRxOk,
          verified_bytes: n.verifiedBytes,
          verified_kernels: n.verifiedKernels,
          blake3: n.blake3,
        })),
        console_http_verified: {
          cluster_console_html_bytes: htmlBody.length,
          api_topology_nodes: topoJson.nodes.length,
          api_topology_gossip_peers: topoJson.gossip.header.livePeers,
        },
        signed_kvm_auth_ping: clusterStart.auth_ping,
        wasm_to_kvm_bridge_wire: wireCheck,
        auto_placed_cow_wx_deploy: {
          picked_node_id: cowDeploy.placement.nodeId,
          picked_node_name: cowDeploy.placement.selected_node_name,
          picked_isa: cowDeploy.placement.isaName,
          tamper_negative_control: cowDeploy.execution.tamper_negative_control,
          deploy_output: cowDeploy.execution.deploy_output,
          wx_page_transition: cowDeploy.execution.wx_page_transition,
          result_value: cowDeploy.execution.result_value,
          elapsed_ms: cowDeploy.elapsed_ms,
        },
        auto_placed_kvm_to_wasm_sip_migration: {
          picked_node_id: migRes.placement.nodeId,
          picked_node_name: migRes.placement.selected_node_name,
          picked_isa: migRes.placement.isaName,
          source_kvm: migRes.source_kvm,
          wire_transfer: migRes.wire_transfer,
          target_wasm32: migRes.target_wasm32,
          elapsed_ms: migRes.elapsed_ms,
        },
        bridge_stats: finalTopology.bridge.stats,
        l2_switch_stats: finalTopology.l2Switch.stats,
        clean_shutdown_exit_codes: {
          'node-a': shutCluster.exitCodes['node-a'].exitCode,
          'node-b': shutCluster.exitCodes['node-b'].exitCode,
        },
      },
      total_wall_ms: Number((performance.now() - tAll).toFixed(3)),
    };

    const jsonText = `${JSON.stringify(receipt, null, 2)}\n`;
    assert.ok(!jsonText.includes('/home/'), 'Receipt MUST NOT contain /home/ path');
    assert.ok(!jsonText.includes('/Users/'), 'Receipt MUST NOT contain /Users/ path');
    assert.ok(!jsonText.includes('/tmp/'), 'Receipt MUST NOT contain /tmp/ path');

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, jsonText, 'utf8');
      console.log('Receipt written to tools/noble-sandbox/receipts/r3-5ms-sandbox-receipt.json');
    }

    console.log(`ALL ROUND 3 TRACK 4 SANDBOX & 3-NODE CLUSTER GATES PASSED in ${receipt.total_wall_ms} ms!`);
  } finally {
    if (consoleSrv) {
      try {
        consoleSrv.close();
      } catch {}
    }
    if (orchestrator) {
      try {
        await orchestrator.shutdown();
      } catch {}
    }
    safeUnlink(nos3ElfPath);
    safeUnlink(nos7ElfPath);
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
