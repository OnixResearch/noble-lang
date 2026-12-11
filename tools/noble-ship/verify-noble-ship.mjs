#!/usr/bin/env bun
/**
 * GOAT Track 4 End-to-End Verification Gate (`tools/noble-ship/verify-noble-ship.mjs`)
 *
 * Runs full `nobleShip` on `kernels/os/os_sandbox_policy.nssa`:
 *   1. Certifies base PCC cache ONCE (`noble-pcc certify-sw-base`)
 *   2. Proves `os_sandbox_policy.nssa` in `< 25 s` (`lean4.35+nanoda-8MB+pinned-paranoid-base`,
 *      `0 sorryAx`, strict 8 MiB `nanoda_bin`, `base_cert_blake3` bound)
 *   3. Signs real NIST SP 800-208 `LMS_SHAKE_M32_H5` (`LMOTS_SHAKE_N32_W8`) + BLAKE3 `impl_cert`,
 *      cross-verifies against trusted Rust `noble-pcc verify-lms-envelope`, & proves 4/4 fail-closed controls:
 *      - 1-bit flip in PQ LMS signature -> `E_SHIP_BAD_SIGNATURE`
 *      - 1-bit flip in `impl_cert.payload` -> `E_SHIP_BAD_SIGNATURE`
 *      - Wrong PQ LMS public key -> `E_SHIP_BAD_SIGNATURE`
 *      - Classical `"ed25519"` signature algorithm -> `E_SHIP_CLASSICAL_SIG_FORBIDDEN`
 *   4. Verifies live `wasm32` execution + live 2-node QEMU KVM `--nos7` Code-Over-Wire W^X
 *      deployment (`DEPLOY_EXEC_OK val=55`, tamper control `ERR_CAPSULE_TAMPER -35`,
 *      both KVM nodes clean `shutdown` `rc=0`)
 *   5. Writes clean committed receipt (ZERO host-local paths) to:
 *      `tools/noble-ship/receipts/goat-noble-ship-receipt.json`
 */

import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

import {
  ERR_SHIP_BAD_SIGNATURE,
  ERR_SHIP_CLASSICAL_SIG_FORBIDDEN,
  EXPECTED_TRUST_MODEL,
  LMS_SHAKE_M32_H5_SIGNATURE_BYTES,
  PERMITTED_AXIOMS,
  PQ_SIGNATURE_ALGORITHM,
  REPO_ROOT,
  VERIFICATION_TIER,
  ensureCertifiedBaseCache,
  generateShipKeyPair,
  listProofDirOleans,
  nobleShip,
  verifySignedImplCert,
  verifySignedImplCertWithRustPcc,
} from './noble-ship.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

const SSA_FILE = 'kernels/os/os_sandbox_policy.nssa';
const RECEIPT_PATH = path.join(__dirname, 'receipts', 'goat-noble-ship-receipt.json');
const MAX_PCC_WALL_MS = 25_000;
const PERMITTED_AXIOM_SET = new Set(PERMITTED_AXIOMS);

function getGitCommit() {
  const res = spawnSync('git', ['rev-parse', '--short=12', 'HEAD'], {
    cwd: REPO_ROOT,
    encoding: 'utf8',
  });
  return res.status === 0 ? res.stdout.trim() : 'unknown';
}

function getCpuModel() {
  try {
    const info = fs.readFileSync('/proc/cpuinfo', 'utf8');
    const m = info.match(/model name\s*:\s*(.+)/);
    return m ? m[1].trim() : os.cpus()?.[0]?.model || 'x86_64';
  } catch {
    return os.cpus()?.[0]?.model || 'x86_64';
  }
}

function flipOneHexBit(hexStr) {
  const bytes = Buffer.from(hexStr, 'hex');
  bytes[Math.floor(bytes.length / 2)] ^= 0x01;
  return bytes.toString('hex');
}

async function main() {
  const totalT0 = performance.now();
  const baseCacheDir = `/tmp/noble-ship-base-cache-${process.pid}-${Date.now()}`;

  try {
    console.log('\n=== [Pre-Stage] Certify StoreWorld Base PCC Cache ONCE (`certify-sw-base`) ===');
    const baseInfo = ensureCertifiedBaseCache({ baseCacheDir, forceRebuild: true });
    assert.equal(baseInfo.reused, false);
    assert.equal(baseInfo.cert.paranoid_verified, true);
    assert.equal(baseInfo.cert.nanoda_8mb_verified, true);
    assert.equal(baseInfo.cert.nanoda_stack_size_bytes, 8_388_608);
    assert.equal(listProofDirOleans().length, 0, 'proofs dir must have 0 .oleans after certify-sw-base');
    console.log(
      `  PASS certify-sw-base: wall=${baseInfo.wall_ms} ms, paranoid=${baseInfo.cert.paranoid_elapsed_ms} ms, nanoda=${baseInfo.cert.nanoda_elapsed_ms} ms (${baseInfo.cert.nanoda_decl_count} decls), cert_blake3=${baseInfo.cert.cert_blake3.slice(0, 16)}...`,
    );

    console.log(`\n=== [Pipeline] Running full 5-stage \`nobleShip\` on ${SSA_FILE} ===`);
    const signingKeyPair = generateShipKeyPair();
    const shipRes = await nobleShip({
      ssaFile: SSA_FILE,
      baseCacheDir,
      signingKeyPair,
      clusterTarget: 'nos7-cluster',
      testTamperControl: true,
    });

    // Stage 1 assertions
    assert.equal(shipRes.ok, true);
    assert.equal(shipRes.fn_name, 'sandbox_policy_exec');
    assert.equal(shipRes.stage1_spec_and_nssa.validated_by_noble_ssa, true);
    assert.match(shipRes.identity.spec_id, /^[0-9a-f]{64}$/);
    assert.match(shipRes.identity.contract_id, /^[0-9a-f]{64}$/);
    assert.match(shipRes.identity.abi_id, /^[0-9a-f]{64}$/);
    console.log(
      `  [Stage 1] PASS spec_id=${shipRes.identity.spec_id.slice(0, 16)}... contract_id=${shipRes.identity.contract_id.slice(0, 16)}... abi_id=${shipRes.identity.abi_id.slice(0, 16)}... (${shipRes.stage1_spec_and_nssa.wall_ms} ms)`,
    );

    // Stage 2 assertions
    assert.equal(shipRes.stage2_dual_target.c_lines, 0);
    assert.equal(shipRes.stage2_dual_target.clang_invocations, 0);
    assert.equal(shipRes.stage2_dual_target.wasm_ld_invocations, 0);
    assert.ok(shipRes.stage2_dual_target.x86_64.linked_text_len > 0);
    assert.ok(shipRes.stage2_dual_target.x86_64.linked_text_len <= 4096);
    assert.equal(shipRes.stage2_dual_target.wasm32.webassembly_validate, true);
    assert.ok(shipRes.stage2_dual_target.wasm32.byte_len > 0);
    console.log(
      `  [Stage 2] PASS dual-target: x86_64=${shipRes.stage2_dual_target.x86_64.linked_text_len} B, wasm32=${shipRes.stage2_dual_target.wasm32.byte_len} B (WebAssembly.validate=true, 0 Clang, 0 wasm-ld, ${shipRes.stage2_dual_target.wall_ms} ms)`,
    );

    // Stage 3 assertions (< 25 s fast certified-base PCC!)
    const pcc = shipRes.stage3_fast_pcc;
    assert.equal(pcc.base_cache_reused, true);
    assert.equal(pcc.base_cert_blake3, baseInfo.cert.cert_blake3);
    assert.equal(pcc.trust_model, EXPECTED_TRUST_MODEL);
    assert.equal(pcc.sorry_count, 0);
    assert.equal(pcc.nanoda_stack_size_bytes, 8_388_608);
    assert.ok(pcc.nanoda_decl_count > 0, 'nanoda_decl_count must be > 0');
    for (const ax of pcc.axioms) {
      assert.ok(PERMITTED_AXIOM_SET.has(ax), `forbidden axiom: ${ax}`);
    }
    assert.ok(
      pcc.wall_ms < MAX_PCC_WALL_MS,
      `Fast PCC took ${pcc.wall_ms} ms, exceeding < ${MAX_PCC_WALL_MS} ms gate!`,
    );
    console.log(
      `  [Stage 3] PASS fast PCC: wall=${pcc.wall_ms} ms (< ${MAX_PCC_WALL_MS} ms), lean=${pcc.lean_ms} ms, nanoda_8mb=${pcc.nanoda_ms} ms (${pcc.nanoda_decl_count} decls), axioms=[${pcc.axioms.join(', ')}]`,
    );

    // Stage 4 assertions + Rust cross-verify + 4 PQ LMS fail-closed negative controls
    const cert = shipRes.stage4_pq_lms_impl_cert.signed_impl_cert;
    assert.equal(shipRes.stage4_pq_lms_impl_cert.verify_ok, true);
    assert.equal(cert.signature_algorithm, PQ_SIGNATURE_ALGORITHM);
    assert.equal(cert.signature_bytes, LMS_SHAKE_M32_H5_SIGNATURE_BYTES);
    assert.equal(cert.payload.verification_tier, VERIFICATION_TIER);
    assert.equal(cert.payload.base_cert_blake3, baseInfo.cert.cert_blake3);
    assert.equal(cert.payload.nanoda_decl_count, pcc.nanoda_decl_count);

    const rustCheck = verifySignedImplCertWithRustPcc(cert, signingKeyPair.publicKeyHex);
    assert.equal(rustCheck.ok, true, `Rust noble-pcc cross-verify failed: ${rustCheck.reason}`);

    // Neg 1: 1-bit flip in PQ LMS signature -> E_SHIP_BAD_SIGNATURE
    const badSigCert = {
      ...cert,
      signature_hex: flipOneHexBit(cert.signature_hex),
    };
    const negSig = verifySignedImplCert(badSigCert, signingKeyPair.publicKeyHex);
    assert.equal(negSig.ok, false, '1-bit PQ LMS signature flip MUST fail closed');
    assert.equal(negSig.error_code, ERR_SHIP_BAD_SIGNATURE);

    // Neg 2: 1-bit flip in impl_cert.payload -> E_SHIP_BAD_SIGNATURE
    const badPayloadCert = {
      ...cert,
      payload: {
        ...cert.payload,
        x86_64_linked_text_blake3: flipOneHexBit(cert.payload.x86_64_linked_text_blake3),
      },
    };
    const negPayload = verifySignedImplCert(badPayloadCert, signingKeyPair.publicKeyHex);
    assert.equal(negPayload.ok, false, '1-bit payload flip MUST fail closed');
    assert.equal(negPayload.error_code, ERR_SHIP_BAD_SIGNATURE);

    // Neg 3: wrong PQ LMS public key -> E_SHIP_BAD_SIGNATURE
    const wrongKeyPair = generateShipKeyPair();
    const negKey = verifySignedImplCert(cert, wrongKeyPair.publicKeyHex);
    assert.equal(negKey.ok, false, 'wrong PQ LMS public key MUST fail closed');
    assert.equal(negKey.error_code, ERR_SHIP_BAD_SIGNATURE);

    // Neg 4: classical "ed25519" signature algorithm -> E_SHIP_CLASSICAL_SIG_FORBIDDEN
    const classicalCert = {
      ...cert,
      signature_algorithm: 'ed25519',
    };
    const negClassical = verifySignedImplCert(classicalCert, signingKeyPair.publicKeyHex);
    assert.equal(negClassical.ok, false, 'classical ed25519 signature MUST fail closed');
    assert.equal(negClassical.error_code, ERR_SHIP_CLASSICAL_SIG_FORBIDDEN);

    console.log(
      `  [Stage 4] PASS PQ SP 800-208 ${PQ_SIGNATURE_ALGORITHM} impl_cert signed (${LMS_SHAKE_M32_H5_SIGNATURE_BYTES} B sig, Rust noble-pcc cross-verified) + 4/4 fail-closed controls rejected`,
    );

    // Stage 5 assertions (live wasm32 + live 2-node QEMU KVM --nos7 cluster)
    const s5 = shipRes.stage5_live_cluster_ship;
    assert.equal(s5.admission_pq_lms_verified, true);
    assert.equal(s5.wasm32_live_smoke.instantiated, true);
    assert.equal(s5.wasm32_live_smoke.checks_passed, 5);
    assert.equal(s5.cluster_deploy.ok, true);
    assert.ok(
      s5.cluster_deploy.execution.deploy_output.includes('DEPLOY_EXEC_OK val=55'),
      `Expected DEPLOY_EXEC_OK val=55, got: ${s5.cluster_deploy.execution.deploy_output}`,
    );
    assert.ok(
      s5.cluster_deploy.execution.tamper_negative_control.includes('ERR_CAPSULE_TAMPER -35'),
      `Expected ERR_CAPSULE_TAMPER -35, got: ${s5.cluster_deploy.execution.tamper_negative_control}`,
    );
    assert.equal(s5.cluster_deploy.shutdown_exit_codes['node-a'].exit_code, 0);
    assert.equal(s5.cluster_deploy.shutdown_exit_codes['node-b'].exit_code, 0);
    console.log(
      `  [Stage 5] PASS live cluster ship: target=${s5.cluster_deploy.placement.selected_node_name} (via os_gossip_peer.nssa), CoW W^X="${s5.cluster_deploy.execution.deploy_output}", tamper="${s5.cluster_deploy.execution.tamper_negative_control}", wasm32_checks=${s5.wasm32_live_smoke.checks_passed}/5, KVM shutdown rc=0/0`,
    );

    // Hygiene check: 0 .oleans in verification/gpu-lower/proofs/
    const proofOleans = listProofDirOleans();
    assert.equal(proofOleans.length, 0, `Expected 0 .oleans in proofs dir, found: ${proofOleans}`);

    const totalWallMs = Number((performance.now() - totalT0).toFixed(3));
    const receipt = {
      schema: 'goat-noble-ship-receipt/v1',
      status: 'passed',
      timestamp_utc: new Date().toISOString(),
      git_commit: getGitCommit(),
      cpu_model: getCpuModel(),
      ssa_file: SSA_FILE,
      fn_name: shipRes.fn_name,
      total_verification_wall_ms: totalWallMs,
      pipeline_wall_ms: shipRes.total_wall_ms,
      one_time_base_cache: {
        schema: baseInfo.cert.schema,
        cert_blake3: baseInfo.cert.cert_blake3,
        semantics_blake3: baseInfo.cert.semantics_blake3,
        paranoid_verified: baseInfo.cert.paranoid_verified,
        nanoda_8mb_verified: baseInfo.cert.nanoda_8mb_verified,
        nanoda_decl_count: baseInfo.cert.nanoda_decl_count,
        paranoid_elapsed_ms: baseInfo.cert.paranoid_elapsed_ms,
        nanoda_elapsed_ms: baseInfo.cert.nanoda_elapsed_ms,
        total_certify_wall_ms: baseInfo.wall_ms,
      },
      identity: shipRes.identity,
      stage1_spec_and_nssa: shipRes.stage1_spec_and_nssa,
      stage2_dual_target: shipRes.stage2_dual_target,
      stage3_fast_pcc: shipRes.stage3_fast_pcc,
      stage4_pq_lms_impl_cert: {
        signed_impl_cert: cert,
        public_key_blake3: signingKeyPair.publicKeyBlake3,
        verify_ok: true,
        rust_pcc_cross_verified: rustCheck.ok,
        negative_controls: [
          {
            name: 'flip_1bit_pq_lms_signature',
            expected_error_code: ERR_SHIP_BAD_SIGNATURE,
            actual_error_code: negSig.error_code,
            rejected: !negSig.ok,
          },
          {
            name: 'flip_1bit_impl_cert_payload',
            expected_error_code: ERR_SHIP_BAD_SIGNATURE,
            actual_error_code: negPayload.error_code,
            rejected: !negPayload.ok,
          },
          {
            name: 'wrong_pq_lms_public_key',
            expected_error_code: ERR_SHIP_BAD_SIGNATURE,
            actual_error_code: negKey.error_code,
            rejected: !negKey.ok,
          },
          {
            name: 'classical_ed25519_forbidden',
            expected_error_code: ERR_SHIP_CLASSICAL_SIG_FORBIDDEN,
            actual_error_code: negClassical.error_code,
            rejected: !negClassical.ok,
          },
        ],
        wall_ms: shipRes.stage4_pq_lms_impl_cert.wall_ms,
      },
      stage5_live_cluster_ship: s5,
      proofs_dir_olean_count: 0,
    };

    const receiptStr = `${JSON.stringify(receipt, null, 2)}\n`;
    for (const forbidden of ['/home/', '/Users/', '/tmp/']) {
      assert.ok(
        !receiptStr.includes(forbidden),
        `Receipt MUST NOT contain host-local path prefix \`${forbidden}\`!`,
      );
    }

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, receiptStr);
    console.log(`\nWrote clean receipt: tools/noble-ship/receipts/goat-noble-ship-receipt.json`);
    console.log(
      `\nALL 5 STAGES PASSED! fast_pcc=${pcc.wall_ms} ms (${pcc.nanoda_decl_count} decls), PQ LMS_SHAKE_M32_H5=OK (Rust cross-verified, 4/4 tamper/classical controls rejected), live 2-node KVM --nos7 deploy=DEPLOY_EXEC_OK val=55 (rc=0/0)!`,
    );
  } finally {
    fs.rmSync(baseCacheDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('FATAL:', err);
  process.exit(1);
});
