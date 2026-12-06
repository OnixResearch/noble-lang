#!/usr/bin/env bun
/**
 * Phase 3B Track 2: Real End-to-End Release Claim Packager & CI Gate
 * (`scripts/verify-release-claims.mjs`)
 *
 * Exercises the actual compiled `noble-lower` and `noble-pcc` binaries end-to-end:
 *   Stage 1: Builds the real R5-HW PVH ELF via `noble-lower build-pure-noble-os --r5-hw`
 *            and runs `noble-pcc verify-static-pvh-entry` on both `os_nvme_queue_exec`
 *            (`0x0020d000`, 3433 B) and `os_gpu_compositor_exec` (`0x0020e000`, 4070 B),
 *            plus a fail-closed 1-bit tamper negative control at `0x0020d000` (offset 57344).
 *   Stage 2: Reads committed receipts, builds a canonical closed `ClaimRegistry` JSON
 *            strictly separating `ModelTheorem`, `SourceProperty`, `ByteRefinement`,
 *            `ImageComposition`, and `ObservedRun`, invokes `noble-pcc check-claim-registry`
 *            requiring joined `(SourceProperty + ByteRefinement)` for both release kernels,
 *            emits/verifies `docs/vault/06-generated-release-claim-ledger.adoc`, and runs a
 *            fail-closed `ObservedRun`-only negative control.
 *
 * Usage:
 *   bun scripts/verify-release-claims.mjs              # Verify + write ledger
 *   bun scripts/verify-release-claims.mjs --check-only # Verify + assert committed ledger matches
 */

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { blake3Bytes, blake3Domain, bytesToHex } from "../tools/noble-spec-dossier/blake3.mjs";

const REPO_ROOT = path.resolve(import.meta.dir, "..");
const CHECK_ONLY = process.argv.includes("--check-only");
const LEDGER_RELPATH = "docs/vault/06-generated-release-claim-ledger.adoc";
const LEDGER_PATH = path.join(REPO_ROOT, LEDGER_RELPATH);

const CLAIM_RECORD_DOMAIN = "noble-claim-record/v1";
const TEXT_ENCODER = new TextEncoder();

const NVME_ENTRY = {
  symbol: "os_nvme_queue_exec",
  vaddr: "0x0020d000",
  len: 3433,
  expectedOffset: 57344,
  expectedBlake3: "b9d99c816340bf449765849a1f5cbdc52d58bc3d18d6dd8b896f65e09cb61c2c",
};

const GPU_ENTRY = {
  symbol: "os_gpu_compositor_exec",
  vaddr: "0x0020e000",
  len: 4070,
  expectedBlake3: "f538faa64e03f46d82b658e5f4bc0c7a42e6fa91a14c5e92b32cc0f251ff4010",
};

let cachedCargoTargetDir = undefined;
function getCargoTargetDir() {
  if (cachedCargoTargetDir !== undefined) return cachedCargoTargetDir;
  if (process.env.CARGO_TARGET_DIR) {
    cachedCargoTargetDir = process.env.CARGO_TARGET_DIR;
    return cachedCargoTargetDir;
  }
  const res = spawnSync("cargo", ["metadata", "--no-deps", "--format-version", "1"], {
    cwd: REPO_ROOT,
    encoding: "utf8",
    maxBuffer: 4 * 1024 * 1024,
  });
  if (!res.error && res.status === 0 && res.stdout) {
    try {
      const meta = JSON.parse(res.stdout);
      if (typeof meta.target_directory === "string" && meta.target_directory.length > 0) {
        cachedCargoTargetDir = meta.target_directory;
        return cachedCargoTargetDir;
      }
    } catch {
      // ignore parse failure
    }
  }
  cachedCargoTargetDir = null;
  return null;
}

function resolveBinary(envName, binName) {
  const candidates = [];
  if (process.env[envName]) {
    candidates.push(process.env[envName]);
  }
  candidates.push(path.join(REPO_ROOT, "target", "release", binName));
  candidates.push(path.join(REPO_ROOT, "target", "debug", binName));
  const cargoTargetDir = getCargoTargetDir();
  if (cargoTargetDir) {
    candidates.push(path.join(cargoTargetDir, "release", binName));
    candidates.push(path.join(cargoTargetDir, "debug", binName));
  }
  for (const candidate of candidates) {
    if (fs.existsSync(candidate)) {
      return candidate;
    }
  }
  throw new Error(
    `Required binary '${binName}' not found (checked ${candidates.join(", ")}). ` +
      `Build with: cargo build --release -p noble-pcc -p noble-lower`
  );
}

function runCmd(bin, args, { expectFailure = false, label = bin } = {}) {
  const res = spawnSync(bin, args, {
    cwd: REPO_ROOT,
    encoding: "utf8",
    maxBuffer: 16 * 1024 * 1024,
  });
  if (res.error) {
    throw new Error(`${label} failed to spawn: ${res.error.message}`);
  }
  if (!expectFailure && res.status !== 0) {
    throw new Error(
      `${label} exited with status ${res.status}\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`
    );
  }
  if (expectFailure && res.status === 0) {
    throw new Error(`${label} unexpectedly succeeded (expected non-zero exit)`);
  }
  return res;
}

function hexToBytes(hex) {
  if (typeof hex !== "string" || hex.length !== 64 || !/^[0-9a-f]{64}$/.test(hex)) {
    throw new Error(`Expected 64-char lowercase hex BLAKE3 digest, got: ${hex}`);
  }
  const out = new Uint8Array(32);
  for (let i = 0; i < 32; i++) {
    out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

function u64LeBytes(n) {
  const buf = new Uint8Array(8);
  const dv = new DataView(buf.buffer);
  dv.setBigUint64(0, BigInt(n), true);
  return buf;
}

function concatBytes(chunks) {
  let total = 0;
  for (const c of chunks) total += c.length;
  const out = new Uint8Array(total);
  let off = 0;
  for (const c of chunks) {
    out.set(c, off);
    off += c.length;
  }
  return out;
}

function pushLenPrefixedStr(chunks, s) {
  const bytes = TEXT_ENCODER.encode(s);
  chunks.push(u64LeBytes(bytes.length));
  chunks.push(bytes);
}

/**
 * Matches `crates/noble-pcc/src/claim_registry.rs:compute_claim_id` bit-for-bit.
 */
function computeClaimId(rec) {
  const chunks = [];
  chunks.push(TEXT_ENCODER.encode(CLAIM_RECORD_DOMAIN));
  chunks.push(new Uint8Array([0]));
  pushLenPrefixedStr(chunks, rec.kind);
  pushLenPrefixedStr(chunks, rec.proposition);
  chunks.push(hexToBytes(rec.artifact_blake3));
  pushLenPrefixedStr(chunks, rec.entry_symbol);
  chunks.push(hexToBytes(rec.spec_id));
  chunks.push(hexToBytes(rec.contract_id));
  chunks.push(hexToBytes(rec.abi_id));
  chunks.push(hexToBytes(rec.canonical_ssa_blake3));
  pushLenPrefixedStr(chunks, rec.observation_model);
  chunks.push(u64LeBytes(rec.assumptions.length));
  for (const a of rec.assumptions) {
    pushLenPrefixedStr(chunks, a);
  }
  pushLenPrefixedStr(chunks, rec.checker_closure);
  chunks.push(u64LeBytes(rec.dependencies.length));
  for (const d of rec.dependencies) {
    chunks.push(hexToBytes(d));
  }
  return bytesToHex(blake3Bytes(concatBytes(chunks)));
}

function makeRecord(fields) {
  const rec = {
    claim_id: "0".repeat(64),
    kind: fields.kind,
    proposition: fields.proposition,
    artifact_blake3: fields.artifact_blake3,
    entry_symbol: fields.entry_symbol,
    spec_id: fields.spec_id,
    contract_id: fields.contract_id,
    abi_id: fields.abi_id,
    canonical_ssa_blake3: fields.canonical_ssa_blake3,
    observation_model: fields.observation_model,
    assumptions: fields.assumptions,
    checker_closure: fields.checker_closure,
    dependencies: fields.dependencies ?? [],
  };
  rec.claim_id = computeClaimId(rec);
  return rec;
}

function domainHex(domain, payload) {
  return blake3Domain(domain, payload);
}

function readReceipt(relpath) {
  const fullPath = path.join(REPO_ROOT, relpath);
  return JSON.parse(fs.readFileSync(fullPath, "utf8"));
}

function renderLedgerAdoc({ nvmeReport, gpuReport, bundleReport, tableAdoc }) {
  return [
    "= Generated Release Claim Ledger (Machine-Checked by noble-pcc)",
    ":scope: noble",
    ":toc: macro",
    "",
    "NOTE: This ledger is generated deterministically by `scripts/verify-release-claims.mjs`",
    "via the compiled `noble-lower` and `noble-pcc` binaries (`verify-static-pvh-entry` and",
    "`check-claim-registry`). Do not edit by hand; regenerate with `bun scripts/verify-release-claims.mjs`",
    "and verify in CI with `bun scripts/verify-release-claims.mjs --check-only`.",
    "",
    "== Stage 1: Static PVH-ELF Entry Admission (`noble-pcc verify-static-pvh-entry`)",
    "",
    "|===",
    "| Entry Symbol | Virtual Address | Length (B) | File Offset | Range BLAKE3 | Loader Image BLAKE3 | W^X & File-Backed",
    `| \`${NVME_ENTRY.symbol}\` | \`0x${nvmeReport.vaddr.toString(16)}\` | ${nvmeReport.len} | ${nvmeReport.file_offset} | \`${nvmeReport.range_blake3}\` | \`${nvmeReport.image_blake3}\` | \`wx_enforced=${nvmeReport.wx_enforced}, file_backed=${nvmeReport.file_backed}\``,
    `| \`${GPU_ENTRY.symbol}\` | \`0x${gpuReport.vaddr.toString(16)}\` | ${gpuReport.len} | ${gpuReport.file_offset} | \`${gpuReport.range_blake3}\` | \`${gpuReport.image_blake3}\` | \`wx_enforced=${gpuReport.wx_enforced}, file_backed=${gpuReport.file_backed}\``,
    "|===",
    "",
    "== Stage 2: Closed ClaimRegistry Summary (`noble-pcc check-claim-registry`)",
    "",
    "|===",
    "| Metric | Count",
    `| Total Accepted Claims | ${bundleReport.total_records}`,
    `| \`ModelTheorem\` | ${bundleReport.model_theorem_count}`,
    `| \`SourceProperty\` | ${bundleReport.source_property_count}`,
    `| \`ByteRefinement\` | ${bundleReport.byte_refinement_count}`,
    `| \`ImageComposition\` | ${bundleReport.image_composition_count}`,
    `| \`ObservedRun\` | ${bundleReport.observed_run_count}`,
    `| Joined Release Kernels (\`SourceProperty\` + \`ByteRefinement\`) | ${bundleReport.joined_kernels.length}`,
    "|===",
    "",
    "== Authoritative Claim Tables (Emitted by `noble-pcc check-claim-registry --out-adoc`)",
    "",
    tableAdoc.trimEnd(),
    "",
  ].join("\n");
}

function main() {
  const noblePccBin = resolveBinary("NOBLE_PCC_BIN", "noble-pcc");
  const nobleLowerBin = resolveBinary("NOBLE_LOWER_BIN", "noble-lower");

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "noble-release-claims-"));
  try {
    // -------------------------------------------------------------------------
    // Stage 1: Live PVH-ELF Entry Admission via Real `noble-pcc` Binary
    // -------------------------------------------------------------------------
    const pvhElfPath = path.join(tmpDir, "pure-noble-os-r5-hw.elf");
    runCmd(nobleLowerBin, ["build-pure-noble-os", "--r5-hw", "--out", pvhElfPath], {
      label: "noble-lower build-pure-noble-os --r5-hw",
    });

    const nvmeRes = runCmd(
      noblePccBin,
      [
        "verify-static-pvh-entry",
        "--elf",
        pvhElfPath,
        "--vaddr",
        NVME_ENTRY.vaddr,
        "--len",
        String(NVME_ENTRY.len),
        "--expected-blake3",
        NVME_ENTRY.expectedBlake3,
      ],
      { label: "noble-pcc verify-static-pvh-entry (os_nvme_queue_exec)" }
    );
    const nvmeReport = JSON.parse(nvmeRes.stdout);
    assert.equal(nvmeReport.verified, true);
    assert.equal(nvmeReport.file_backed, true);
    assert.equal(nvmeReport.wx_enforced, true);
    assert.equal(nvmeReport.file_offset, NVME_ENTRY.expectedOffset);
    assert.equal(nvmeReport.range_blake3, NVME_ENTRY.expectedBlake3);

    const gpuRes = runCmd(
      noblePccBin,
      [
        "verify-static-pvh-entry",
        "--elf",
        pvhElfPath,
        "--vaddr",
        GPU_ENTRY.vaddr,
        "--len",
        String(GPU_ENTRY.len),
        "--expected-blake3",
        GPU_ENTRY.expectedBlake3,
      ],
      { label: "noble-pcc verify-static-pvh-entry (os_gpu_compositor_exec)" }
    );
    const gpuReport = JSON.parse(gpuRes.stdout);
    assert.equal(gpuReport.verified, true);
    assert.equal(gpuReport.file_backed, true);
    assert.equal(gpuReport.wx_enforced, true);
    assert.equal(gpuReport.range_blake3, GPU_ENTRY.expectedBlake3);
    assert.equal(
      nvmeReport.image_blake3,
      gpuReport.image_blake3,
      "Both PVH entries must bind to the exact same loader image_blake3"
    );

    // Stage 1 Fail-Closed Negative Control: flip 1 bit at 0x0020d000 (offset 57344)
    const tamperedElfPath = path.join(tmpDir, "pure-noble-os-r5-hw-tampered.elf");
    const elfBytes = new Uint8Array(fs.readFileSync(pvhElfPath));
    elfBytes[NVME_ENTRY.expectedOffset] ^= 0x01;
    fs.writeFileSync(tamperedElfPath, elfBytes);

    const tamperRes = runCmd(
      noblePccBin,
      [
        "verify-static-pvh-entry",
        "--elf",
        tamperedElfPath,
        "--vaddr",
        NVME_ENTRY.vaddr,
        "--len",
        String(NVME_ENTRY.len),
        "--expected-blake3",
        NVME_ENTRY.expectedBlake3,
      ],
      {
        expectFailure: true,
        label: "negative control: 1-bit tampered PVH ELF at 0x0020d000",
      }
    );
    assert.ok(
      (tamperRes.stdout + tamperRes.stderr).includes("E_LOADER_RANGE_BLAKE3_MISMATCH"),
      "1-bit tampered PVH ELF must fail closed with E_LOADER_RANGE_BLAKE3_MISMATCH"
    );

    // -------------------------------------------------------------------------
    // Stage 2: Live Closed `ClaimRegistry` Gate via Real `noble-pcc` Binary
    // -------------------------------------------------------------------------
    const p2Nvme = readReceipt("verification/gpu-lower/receipts/p2-nvme-e2e-spec-receipt.json");
    const p2bGpu = readReceipt("verification/gpu-lower/receipts/p2b-gpu-ipc-napi-specs-receipt.json");
    const p3Pt = readReceipt("verification/gpu-lower/receipts/p3-pt-boot-bridge-receipt.json");
    const p2cBv = readReceipt("verification/gpu-lower/receipts/p2c-bp-bv-validator-receipt.json");
    const p2cPddb = readReceipt("verification/gpu-lower/receipts/p2c-pddb-aead-spec-receipt.json");
    const r5Live = readReceipt("verification/gpu-lower/receipts/r5-live-nvme-gpu-hw-receipt.json");

    const zero32 = "0".repeat(64);
    const leanDualClosure = "lean-4.35.0+nanoda_bin-8mib+leanchecker-paranoid-fresh";

    // Canonical content-addressed identities for the two joined release kernels
    const nvmeSpecId = domainHex("noble-spec/v1", `NobleNvmeTransitionSpec:${p2Nvme.spec_sha256}`);
    const nvmeContractId = domainHex(
      "noble-contract/v1",
      `os_nvme_queue_exec:${nvmeSpecId}:${p2Nvme.canonical_ssa_blake3}`
    );
    const nvmeAbiId = domainHex("noble-abi/v1", `x86_64-sysv-pvh:${nvmeContractId}:stack<=856`);
    const nvmeAssumptions = [
      "single-core-if=0",
      "nvme-controller-phase-compliance",
      "wx-4kib-pvh-loader",
    ];

    const gpuSpecId = domainHex(
      "noble-spec/v1",
      `NobleGpuIpcNapiSpec:${p2bGpu.independent_spec_proof.proof_sha256}`
    );
    const gpuContractId = domainHex(
      "noble-contract/v1",
      `os_gpu_compositor_exec:${gpuSpecId}:${p2bGpu.pvh_elf_gpu_compositor_join.ssa_blake3}`
    );
    const gpuAbiId = domainHex("noble-abi/v1", `x86_64-sysv-pvh:${gpuContractId}`);
    const gpuAssumptions = [
      "single-core-if=0",
      "ring0-authenticated-caller-cap",
      "wx-4kib-pvh-loader",
    ];

    // 1. ModelTheorem records (strictly separate from SourceProperty/ByteRefinement)
    const ptBootModel = makeRecord({
      kind: "ModelTheorem",
      proposition: `NoblePtBootInitBridge (${p3Pt.lean_verification.exported_theorem_count} theorems: PVH W^X + guard page + lendMut/invlpg + IRQ preservation)`,
      artifact_blake3: p3Pt.live_r5_hw_pvh_alignment.elf_blake3,
      entry_symbol: "NoblePtBootInitBridge",
      spec_id: domainHex("noble-spec/v1", `NoblePtBootInitBridge:${p3Pt.lean_verification.proof_sha256}`),
      contract_id: domainHex("noble-contract/v1", "NoblePtBootInitBridge:model"),
      abi_id: domainHex("noble-abi/v1", "x86_64-pvh-pt-model"),
      canonical_ssa_blake3: zero32,
      observation_model: "x86_64-mmu-tlb-model",
      assumptions: ["x86_64-mmu-cr0-wp-nxe", "pvh-identity-pt-load", "single-core-if=0"],
      checker_closure: leanDualClosure,
      dependencies: [],
    });

    const bpBvModel = makeRecord({
      kind: "ModelTheorem",
      proposition: `NobleBlockParamBvSem (${p2cBv.stage1_lean_proof.exported_theorem_count} theorems: total 64-bit sdiv/srem/shr BV semantics + decoded x86-64 opcode validator)`,
      artifact_blake3: domainHex("noble-artifact/v1", `bp_o1_dispatch:${p2cBv.stage2_rust_emitter_and_tests.emitter_sha256}`),
      entry_symbol: "NobleBlockParamBvSem",
      spec_id: domainHex("noble-spec/v1", `NobleBlockParamBvSem:${p2cBv.stage1_lean_proof.spec_sha256}`),
      contract_id: domainHex("noble-contract/v1", "NobleBlockParamBvSem:model"),
      abi_id: domainHex("noble-abi/v1", "x86_64-bv64-opcode-model"),
      canonical_ssa_blake3: zero32,
      observation_model: "x86_64-bv64-decoded-opcodes",
      assumptions: ["x86_64-isa-idiv-shr-semantics"],
      checker_closure: leanDualClosure,
      dependencies: [],
    });

    const pddbAeadModel = makeRecord({
      kind: "ModelTheorem",
      proposition: `NoblePddbAeadSpec (${p2cPddb.verification.theorems.length} theorems: crash-safe AEAD + durable nonce reservation model; fixture-only SSA)`,
      artifact_blake3: zero32,
      entry_symbol: "NoblePddbAeadSpec",
      spec_id: domainHex("noble-spec/v1", `NoblePddbAeadSpec:${p2cPddb.source.sha256}`),
      contract_id: domainHex("noble-contract/v1", "NoblePddbAeadSpec:model"),
      abi_id: domainHex("noble-abi/v1", "abstract-aead-journal-model"),
      canonical_ssa_blake3: zero32,
      observation_model: "abstract-crash-recovery-model",
      assumptions: ["durable-nvme-reservation-journal-required-for-prod"],
      checker_closure: leanDualClosure,
      dependencies: [],
    });

    // 2. SourceProperty records (bound to canonical_ssa_blake3)
    const nvmeSourceProp = makeRecord({
      kind: "SourceProperty",
      proposition: `NobleNvmeTransitionSpec (${p2Nvme.stage1_independent_spec.exported_theorem_count} theorems: NVMe 1.4 SQ/CQ safety, phase wraparound, StoreWorld bridge)`,
      artifact_blake3: zero32,
      entry_symbol: NVME_ENTRY.symbol,
      spec_id: nvmeSpecId,
      contract_id: nvmeContractId,
      abi_id: nvmeAbiId,
      canonical_ssa_blake3: p2Nvme.canonical_ssa_blake3,
      observation_model: "noble-storeworld-ssa",
      assumptions: nvmeAssumptions,
      checker_closure: leanDualClosure,
      dependencies: [],
    });

    const gpuSourceProp = makeRecord({
      kind: "SourceProperty",
      proposition: `NobleGpuIpcNapiSpec (${p2bGpu.independent_spec_proof.exported_theorem_count} theorems: GPU surface isolation, authenticated caller authority, trace invariant)`,
      artifact_blake3: zero32,
      entry_symbol: GPU_ENTRY.symbol,
      spec_id: gpuSpecId,
      contract_id: gpuContractId,
      abi_id: gpuAbiId,
      canonical_ssa_blake3: p2bGpu.pvh_elf_gpu_compositor_join.ssa_blake3,
      observation_model: "noble-storeworld-ssa",
      assumptions: gpuAssumptions,
      checker_closure: leanDualClosure,
      dependencies: [],
    });

    // 3. ByteRefinement records (joined with SourceProperty over identical spec/contract/ssa/assumptions)
    const nvmeByteRef = makeRecord({
      kind: "ByteRefinement",
      proposition: `x86-64 PVH RX bytes (${NVME_ENTRY.len} B @ ${NVME_ENTRY.vaddr}, stack<=${p2Nvme.stage2_byte_refinement.static_stack_bound_bytes} B) refine canonical os_nvme_queue_exec SSA`,
      artifact_blake3: nvmeReport.range_blake3,
      entry_symbol: NVME_ENTRY.symbol,
      spec_id: nvmeSpecId,
      contract_id: nvmeContractId,
      abi_id: nvmeAbiId,
      canonical_ssa_blake3: p2Nvme.canonical_ssa_blake3,
      observation_model: "x86_64-sysv-pvh",
      assumptions: nvmeAssumptions,
      checker_closure: leanDualClosure,
      dependencies: [nvmeSourceProp.claim_id],
    });

    const gpuByteRef = makeRecord({
      kind: "ByteRefinement",
      proposition: `x86-64 PVH RX bytes (${GPU_ENTRY.len} B @ ${GPU_ENTRY.vaddr}) refine canonical os_gpu_compositor_exec SSA`,
      artifact_blake3: gpuReport.range_blake3,
      entry_symbol: GPU_ENTRY.symbol,
      spec_id: gpuSpecId,
      contract_id: gpuContractId,
      abi_id: gpuAbiId,
      canonical_ssa_blake3: p2bGpu.pvh_elf_gpu_compositor_join.ssa_blake3,
      observation_model: "x86_64-sysv-pvh",
      assumptions: gpuAssumptions,
      checker_closure: leanDualClosure,
      dependencies: [gpuSourceProp.claim_id],
    });

    // 4. ImageComposition record (binds live verified PVH ELF loader view)
    const pvhImageComp = makeRecord({
      kind: "ImageComposition",
      proposition: `R5-HW Pure-Noble PVH ELF (${r5Live.build.elf_size_bytes} B, 0 C lines, W^X enforced, file-backed RX entries verified at 0x0020d000 & 0x0020e000)`,
      artifact_blake3: nvmeReport.image_blake3,
      entry_symbol: "r5_hw_pure_noble_os_pvh_elf",
      spec_id: domainHex("noble-spec/v1", "r5_hw_pure_noble_os_pvh_elf:image-composition"),
      contract_id: domainHex("noble-contract/v1", "r5_hw_pure_noble_os_pvh_elf:wx-rx-entries"),
      abi_id: domainHex("noble-abi/v1", "x86_64-pvh-elf64-static"),
      canonical_ssa_blake3: zero32,
      observation_model: "elf64-loader-view-static-pvh",
      assumptions: ["pvh-loader-honors-pt-load", "wx-4kib-pvh-loader"],
      checker_closure: "noble-pcc:verify-static-pvh-entry+LoaderImage<StaticPvh>",
      dependencies: [ptBootModel.claim_id, nvmeByteRef.claim_id, gpuByteRef.claim_id],
    });

    // 5. ObservedRun records (strictly empirical; can NEVER satisfy ByteRefinement)
    const nvmeObserved = makeRecord({
      kind: "ObservedRun",
      proposition: `Live Zen 5 silicon run: full_sq_rc=${p2Nvme.stage4_neg_control_and_live_zen5.full_sq_reject_rc}, stale_phase_rc=${p2Nvme.stage4_neg_control_and_live_zen5.stale_phase_rc}, error_cqe_rc=${p2Nvme.stage4_neg_control_and_live_zen5.error_cqe_rc} (drained=${p2Nvme.stage4_neg_control_and_live_zen5.error_cqe_drained_count})`,
      artifact_blake3: nvmeReport.range_blake3,
      entry_symbol: NVME_ENTRY.symbol,
      spec_id: nvmeSpecId,
      contract_id: nvmeContractId,
      abi_id: nvmeAbiId,
      canonical_ssa_blake3: p2Nvme.canonical_ssa_blake3,
      observation_model: "live-zen5-silicon-observed",
      assumptions: ["empirical-hardware-run-not-a-proof"],
      checker_closure: "observed-run:p2-nvme-e2e-spec-receipt",
      dependencies: [],
    });

    const r5LiveObserved = makeRecord({
      kind: "ObservedRun",
      proposition: `Live QEMU/KVM R5-HW run: 2-boot NVMe persistence, SIGKILL torn-write recovery, ${r5Live.test3_live_gpu_framebuffer_screendump.ppm_exact_match_pixels}/${r5Live.test3_live_gpu_framebuffer_screendump.ppm_total_pixels} GPU pixels, PIT IRQ0 monotonic`,
      artifact_blake3: r5Live.build.elf_blake3,
      entry_symbol: "r5_hw_pure_noble_os_pvh_elf",
      spec_id: domainHex("noble-spec/v1", "r5_hw_live_kvm_smoke"),
      contract_id: domainHex("noble-contract/v1", "r5_hw_live_kvm_smoke"),
      abi_id: domainHex("noble-abi/v1", "x86_64-pvh-kvm"),
      canonical_ssa_blake3: zero32,
      observation_model: "live-qemu-kvm-observed",
      assumptions: ["empirical-kvm-run-not-a-proof"],
      checker_closure: "observed-run:r5-live-nvme-gpu-hw-receipt",
      dependencies: [],
    });

    const allRecords = [
      ptBootModel,
      bpBvModel,
      pddbAeadModel,
      nvmeSourceProp,
      gpuSourceProp,
      nvmeByteRef,
      gpuByteRef,
      pvhImageComp,
      nvmeObserved,
      r5LiveObserved,
    ];

    const registryPath = path.join(tmpDir, "claim-registry.json");
    const outAdocPath = path.join(tmpDir, "claim-table.adoc");
    fs.writeFileSync(registryPath, JSON.stringify({ records: allRecords }, null, 2) + "\n");

    const nvmeQuery = `${nvmeSpecId}:${nvmeContractId}:${p2Nvme.canonical_ssa_blake3}:${nvmeReport.range_blake3}`;
    const gpuQuery = `${gpuSpecId}:${gpuContractId}:${p2bGpu.pvh_elf_gpu_compositor_join.ssa_blake3}:${gpuReport.range_blake3}`;

    const regRes = runCmd(
      noblePccBin,
      [
        "check-claim-registry",
        "--registry",
        registryPath,
        "--require-kernel",
        nvmeQuery,
        "--require-kernel",
        gpuQuery,
        "--out-adoc",
        outAdocPath,
      ],
      { label: "noble-pcc check-claim-registry (full release bundle)" }
    );
    const bundleReport = JSON.parse(regRes.stdout);
    assert.equal(bundleReport.passed, true);
    assert.equal(bundleReport.total_records, allRecords.length);
    assert.equal(bundleReport.model_theorem_count, 3);
    assert.equal(bundleReport.source_property_count, 2);
    assert.equal(bundleReport.byte_refinement_count, 2);
    assert.equal(bundleReport.image_composition_count, 1);
    assert.equal(bundleReport.observed_run_count, 2);
    assert.equal(bundleReport.joined_kernels.length, 2);

    const tableAdoc = fs.readFileSync(outAdocPath, "utf8");
    const renderedLedger = renderLedgerAdoc({
      nvmeReport,
      gpuReport,
      bundleReport,
      tableAdoc,
    });

    // Enforce zero host-local absolute paths in generated vault ledger
    for (const forbidden of ["/home/", "/Users/", "/tmp/"]) {
      assert.ok(
        !renderedLedger.includes(forbidden),
        `Generated ledger must not contain host-local path '${forbidden}'`
      );
    }

    if (CHECK_ONLY) {
      if (!fs.existsSync(LEDGER_PATH)) {
        throw new Error(`Committed ledger missing at ${LEDGER_RELPATH}`);
      }
      const existing = fs.readFileSync(LEDGER_PATH, "utf8");
      assert.equal(
        existing,
        renderedLedger,
        `Committed ${LEDGER_RELPATH} is out of date! Regenerate with: bun scripts/verify-release-claims.mjs`
      );
    } else {
      fs.writeFileSync(LEDGER_PATH, renderedLedger);
    }

    // Stage 2 Fail-Closed Negative Control: ObservedRun-only registry must be rejected
    const obsOnlyPath = path.join(tmpDir, "observed-only-registry.json");
    fs.writeFileSync(
      obsOnlyPath,
      JSON.stringify({ records: [nvmeObserved, r5LiveObserved] }, null, 2) + "\n"
    );
    const obsNegRes = runCmd(
      noblePccBin,
      [
        "check-claim-registry",
        "--registry",
        obsOnlyPath,
        "--require-kernel",
        nvmeQuery,
      ],
      {
        expectFailure: true,
        label: "negative control: ObservedRun-only registry",
      }
    );
    assert.ok(
      (obsNegRes.stdout + obsNegRes.stderr).includes("E_CLAIM_MISSING_BYTE_REFINEMENT"),
      "ObservedRun-only registry must fail closed with E_CLAIM_MISSING_BYTE_REFINEMENT"
    );

    console.log(
      JSON.stringify(
        {
          status: "passed",
          mode: CHECK_ONLY ? "check-only" : "generate",
          ledger: LEDGER_RELPATH,
          pvh_image_blake3: nvmeReport.image_blake3,
          stage1_pvh_entries_verified: 2,
          stage1_tamper_neg_control: "E_LOADER_RANGE_BLAKE3_MISMATCH",
          stage2_claim_counts: {
            total: bundleReport.total_records,
            ModelTheorem: bundleReport.model_theorem_count,
            SourceProperty: bundleReport.source_property_count,
            ByteRefinement: bundleReport.byte_refinement_count,
            ImageComposition: bundleReport.image_composition_count,
            ObservedRun: bundleReport.observed_run_count,
            joined_kernels: bundleReport.joined_kernels.length,
          },
          stage2_observed_only_neg_control: "E_CLAIM_MISSING_BYTE_REFINEMENT",
        },
        null,
        2
      )
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
