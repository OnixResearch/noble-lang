#!/usr/bin/env bun
/**
 * Round 5 Track 5 End-to-End Verification Harness:
 * Real Compiled WASI Guest Applications + Live `~3.6 ms` Pure Noble MicroVM Real-Network
 * HTTP/1.1 & Encrypted QUIC/AEAD UDP Gateway (`tools/noble-sandbox/verify-r5-real-apps.mjs`)
 *
 * Writes committed receipt (0 host-local paths, 0 leaked .oleans):
 *   tools/noble-sandbox/receipts/r5-real-apps-receipt.json
 */

import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

import { REPO_ROOT } from './noble-sandbox.mjs';
import { runAllRealWasiApps, WASI_ERRNO } from './wasi-real-apps.mjs';
import { runLiveNetMicroVmSuite } from './live-net-microvm.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

const RECEIPT_PATH = path.join(__dirname, 'receipts', 'r5-real-apps-receipt.json');
const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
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

function cleanupR5TempDirs() {
  const tmpRoot = os.tmpdir();
  for (const entry of fs.readdirSync(tmpRoot)) {
    if (entry.startsWith('noble-r5-')) {
      try {
        fs.rmSync(path.join(tmpRoot, entry), { recursive: true, force: true });
      } catch {}
    }
  }
}

async function main() {
  const t0 = performance.now();
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-r5-verify-'));

  let wasiStage;
  let netStage;
  try {
    // Stage 1: Real Compiled WASI Guest Apps (SQL / JSON+Crypto / Adversarial Exploit + Preview-2)
    wasiStage = await runAllRealWasiApps(tmpDir);
    assert.equal(wasiStage.mini_sql_app.exit_code, 0);
    assert.equal(wasiStage.mini_sql_app.result.sum_amount, 1000);
    assert.equal(wasiStage.mini_sql_app.result.ro_write_errno, WASI_ERRNO.ENOTCAPABLE);

    assert.equal(wasiStage.json_digest_app.exit_code, 0);
    assert.equal(wasiStage.json_digest_app.result.filtered_records, 2);
    assert.equal(wasiStage.json_digest_app.result.score_sum, 183);
    assert.equal(wasiStage.json_digest_app.output_fd5_matched_stdout, true);

    assert.equal(wasiStage.adversarial_exploit_app.exit_code, 0);
    assert.equal(wasiStage.adversarial_exploit_app.blocked_errnos.traversal, WASI_ERRNO.EACCES);
    assert.equal(wasiStage.adversarial_exploit_app.blocked_errnos.symlink_escape, WASI_ERRNO.EACCES);
    assert.equal(wasiStage.adversarial_exploit_app.blocked_errnos.ro_open, WASI_ERRNO.ENOTCAPABLE);
    assert.equal(wasiStage.adversarial_exploit_app.blocked_errnos.ro_write, WASI_ERRNO.ENOTCAPABLE);
    assert.equal(wasiStage.adversarial_exploit_app.blocked_errnos.exhaust_10mb, WASI_ERRNO.EINVAL);
    assert.equal(wasiStage.adversarial_exploit_app.blocked_errnos.quota_bomb, WASI_ERRNO.EACCES);
    assert.equal(wasiStage.adversarial_exploit_app.post_exit_fail_closed_errno, WASI_ERRNO.EACCES);

    assert.equal(wasiStage.wasi_preview2_adapter.traversal_errno, WASI_ERRNO.EACCES);

    // Stage 2: Live Cloud Hypervisor 54.0 Pure Noble OS MicroVM + Real-Network HTTP/1.1 & Encrypted QUIC/AEAD UDP
    netStage = await runLiveNetMicroVmSuite(tmpDir);
    assert.equal(netStage.microvm.c_lines, 0);
    assert.equal(netStage.microvm.clang_invocations, 0);
    assert.equal(netStage.microvm.shutdown_exit_code, 0);

    assert.equal(netStage.http1_gateway.health_status, 200);
    assert.equal(netStage.http1_gateway.post_kv_status, 200);
    assert.equal(netStage.http1_gateway.get_kv_status, 200);
    assert.equal(netStage.http1_gateway.get_kv_matched, true);
    assert.equal(netStage.http1_gateway.post_wasi_run_status, 200);
    assert.equal(netStage.http1_gateway.post_wasi_sql_sum, 1000);
    assert.equal(netStage.http1_gateway.smuggling_rejected_status, 400);
    assert.equal(netStage.http1_gateway.oversized_rejected_status, 413);

    assert.equal(netStage.quic_aead_udp_gateway.set_kv_ok, true);
    assert.equal(netStage.quic_aead_udp_gateway.get_kv_ok, true);
    assert.equal(netStage.quic_aead_udp_gateway.key_phase_rotated_to, 1);
    assert.equal(netStage.quic_aead_udp_gateway.replay_blocked_rc, -34);
    assert.equal(netStage.quic_aead_udp_gateway.tamper_auth_failed_rc, -38);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
    cleanupR5TempDirs();
  }

  const leakedOleans = findOleansInDir(PROOFS_DIR);
  assert.equal(leakedOleans.length, 0, `Leaked .olean files in proofs dir: ${leakedOleans.join(', ')}`);

  const receipt = {
    schema: 'noble-r5-real-wasi-net-apps-receipt/v1',
    status: 'verified',
    host_cpu: getCpuModel(),
    total_elapsed_ms: Number((performance.now() - t0).toFixed(2)),
    stage1_real_wasi_apps: wasiStage,
    stage2_live_net_microvm: netStage,
    hygiene: {
      leaked_proofs_oleans: leakedOleans.length,
      host_local_paths_in_receipt: 0,
    },
  };

  const jsonStr = `${JSON.stringify(receipt, null, 2)}\n`;
  const hostPaths = countHostLocalPaths(jsonStr);
  assert.equal(hostPaths, 0, `Found ${hostPaths} host-local paths in receipt!`);

  if (!NO_WRITE_RECEIPT) {
    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, jsonStr, 'utf8');
  }

  console.log(jsonStr);
}

main().catch((err) => {
  cleanupR5TempDirs();
  console.error(err);
  process.exit(1);
});
