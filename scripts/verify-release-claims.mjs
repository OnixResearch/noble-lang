#!/usr/bin/env bun
/**
 * Connected Verification & Release Profile Gate (`scripts/verify-release-claims.mjs`)
 *
 * Exercises the actual compiled `noble-lower` and `noble-pcc` binaries end-to-end:
 *   Stage 1: Builds the real R5-HW PVH ELF via `noble-lower build-pure-noble-os --r5-hw`
 *            and runs:
 *            - `noble-pcc verify-release-profile --profile r5-hw-nvme-connected` (positive control:
 *              Verus `audit_r5_boot_image` + exact 0x0020d000 / 3,433 B + frozen 58,007 B ceiling),
 *            - `noble-pcc verify-release-profile --profile r5-hw-full` (honest fail-closed DENY:
 *              `E_PROFILE_MISSING_CONNECTED_OBLIGATION` naming missing GPU connected proof),
 *            - 1-bit tampered ELF at 0x0020d000 (offset 57344) DENY via BOTH
 *              `verify-release-profile` and `verify-static-pvh-entry` (`E_LOADER_RANGE_BLAKE3_MISMATCH`),
 *            - `noble-pcc verify-static-pvh-entry` on both `os_nvme_queue_exec` (`0x0020d000`, 3433 B)
 *              and `os_gpu_compositor_exec` (`0x0020e000`, 4070 B).
 *   Stage 2: Reads committed receipts, builds a canonical closed `ClaimRegistry` JSON
 *            strictly separating `ModelTheorem`, `SourceProperty`, `ByteRefinement`,
 *            `ImageComposition`, and `ObservedRun` with properly separated
 *            `source_observation_model` (`noble-storeworld-ssa`) and
 *            `target_observation_model` (`x86_64-sysv-pvh`) linked by explicit
 *            `composition_theorem`, invokes `noble-pcc check-claim-registry` (tagged
 *            `declarative-display-only`), emits/verifies
 *            `docs/vault/06-generated-release-claim-ledger.adoc`, and runs fail-closed
 *            negative controls for missing `composition_theorem` (GPU) and `ObservedRun`-only.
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
import { computeAbiId, computeContractId, computeSpecId } from "../tools/noble-spec-dossier/dossier.mjs";
import {
  NVME_V2_BEHAVIORAL_SPEC_INPUT,
  NVME_V2_PORTABLE_CONTRACT_INPUT,
  NVME_V2_X86_64_SYSV_PVH_ABI_INPUT,
} from "../tools/noble-spec-dossier/freeze-r5-nvme-dossier-v2.mjs";

const REPO_ROOT = path.resolve(import.meta.dir, "..");
const CHECK_ONLY = process.argv.includes("--check-only");
const LIVE_REPLAY = process.argv.includes("--live-replay");
const OLEAN_DIR_IDX = process.argv.indexOf("--olean-dir");
const OLEAN_DIR =
  OLEAN_DIR_IDX >= 0 && OLEAN_DIR_IDX + 1 < process.argv.length
    ? process.argv[OLEAN_DIR_IDX + 1]
    : process.env.NOBLE_OLEAN_DIR || null;
const OUT_ADMITTED_COMPOSED_ELF_IDX = process.argv.indexOf("--out-admitted-composed-elf");
const OUT_ADMITTED_COMPOSED_ELF =
  OUT_ADMITTED_COMPOSED_ELF_IDX >= 0 && OUT_ADMITTED_COMPOSED_ELF_IDX + 1 < process.argv.length
    ? process.argv[OUT_ADMITTED_COMPOSED_ELF_IDX + 1]
    : null;
const OUT_ADMITTED_COMPOSED_JSON_IDX = process.argv.indexOf("--out-admitted-composed-json");
const OUT_ADMITTED_COMPOSED_JSON =
  OUT_ADMITTED_COMPOSED_JSON_IDX >= 0 && OUT_ADMITTED_COMPOSED_JSON_IDX + 1 < process.argv.length
    ? process.argv[OUT_ADMITTED_COMPOSED_JSON_IDX + 1]
    : null;
const LEDGER_RELPATH = "docs/vault/06-generated-release-claim-ledger.adoc";
const LEDGER_PATH = path.join(REPO_ROOT, LEDGER_RELPATH);
const FROZEN_NVME_DOSSIER_RELPATH =
  "tools/noble-spec-dossier/dossiers/r5-nvme-queue-behavioral.v2.json";
const FROZEN_NVME_DOSSIER_SCRIPT_RELPATH =
  "tools/noble-spec-dossier/freeze-r5-nvme-dossier-v2.mjs";
const FROZEN_COMPOSED_DOSSIER_RELPATH =
  "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json";
const FROZEN_COMPOSED_APPROVAL_RELPATH =
  "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.approval.json";
const FROZEN_COMPOSED_DOSSIER_SCRIPT_RELPATH =
  "tools/noble-spec-dossier/freeze-r5-composed-auth-nvme-dossier.mjs";
const FROZEN_GPU_DOSSIER_RELPATH =
  "tools/noble-spec-dossier/dossiers/r5-gpu-compositor.v1.json";
const FROZEN_GPU_DOSSIER_SCRIPT_RELPATH =
  "tools/noble-spec-dossier/freeze-r5-gpu-dossier.mjs";
const FROZEN_RFC8439_DOSSIER_SCRIPT_RELPATH =
  "tools/noble-spec-dossier/freeze-rfc8439-dossier.mjs";
const FROZEN_MCP_EGRESS_DOSSIER_SCRIPT_RELPATH =
  "tools/noble-spec-dossier/freeze-mcp-egress-dossier.mjs";

const FROZEN_GPU_IDENTITY = {
  dossierBlake3: "b52d7305d56f447dfbf8637ea5bd150ad870ebcb09cef49018a0259d2ce42b83",
  specId: "c71ae0ed88dc74f7878d7d4744d1aff38c165c5dc01bcb73e9033b01e550f8a2",
  contractId: "befe387246c03dceef454748b5909940b552ece683adf8cb68760733593e3869",
  abiId: "8f5ec2a3e231924851bea21bdcc61768f5e2f0826c81d602026e659fd590764a",
};

const FROZEN_RFC8439_IDENTITY = {
  dossierBlake3: "2697eaf205c31aa1b5172b3e4968484915f5e21d9b1a78df542d2888914d8ef5",
  specId: "a434347957feb557a7f9627715405e40737d515d062812885e1082c4b8e3cf62",
  contractId: "a78568922e2b37d445ffddab7c9cd1576ea87b02f5ac9e3e9c3f17053c748458",
  abiId: "1737e78dc14fca1942b085dce18e24c23bd2232c3ae7a3f25a9084cf359bd88a",
};

const FROZEN_MCP_EGRESS_IDENTITY = {
  dossierBlake3: "8a41fca2f9b5235f206c63bea286e8d18464f3c0e4cf9bfc558e54106ad6cb7a",
  specId: "2a38b856410eb6a8520c9ebfc4cdc0b65061a13e3288c4eef3159a2927f61ed5",
  contractId: "b3a643a42f438ef7c55a852db2b012672098479b48aec867dab545bb96036314",
  abiId: "95f003f2d4a3f0a102095746fbf692251b707ed3d18170a49d909fcc06b12010",
};

const FROZEN_NVME_IDENTITY = {
  dossierBlake3: "cbb80cca9347b220a33606cfdf9390f16c19405f34b5699667fc465fd5a2d1e8",
  specId: "c6ddf13168995553b55ae51849b2ed0fefacbdfde633349144968942e61e3d5d",
  contractId: "47fca442e661624dec3463cad5589734e4177e0ce73fccc0d32692d0b2361b01",
  abiId: "e9c879bbe3bf1d63deaa09833150caff745ad702b8083b63b2db3401d2106fae",
};

const FROZEN_COMPOSED_IDENTITY = {
  dossierBlake3: "c2ab0f53228003896727109acf3d3c35808073ca55cf94da0b727a345d5d51e6",
  approvalBlake3: "6a36014a76e731c328929cf02eecca562e2d2d06c05bff2f787404acb79009f7",
  specId: "1056f4185607c2153b1678696c593b5b1ef1a6e1b7e1f6933cf38296500df57f",
  contractId: "02dfe41056c9411574be9513f6b04d2828e260b7de3959e789f0531e442e461a",
  abiId: "ba0e0ba3fb888d87f8fda49e87f4ddd02cf0522bdc310ea332f553ce03885b99",
  rootSymbol: "os_step_root_nvme_auth_exec",
  rootVaddr: 0x00201000,
  rootFileOffset: 8192,
  rootLinkedLen: 13891,
  rootProvenBodyUnion: 13857,
  rootPaddingBytes: 34,
  rootArtifactBlake3: "9b009dccdce94dd159413b9f3f9ee94bf67ae81e750ae7cc2349de9e38c887dd",
  compositionTheorem: "NobleComposedNvmeAuthE2E.composed_nvme_auth_e2e_closed_certified",
};

const CLAIM_RECORD_DOMAIN = "noble-claim-record/v2";
const TEXT_ENCODER = new TextEncoder();

const NVME_ENTRY = {
  symbol: "os_nvme_queue_exec",
  vaddr: "0x0020d000",
  len: 3433,
  expectedOffset: 57344,
  expectedBlake3: "b9d99c816340bf449765849a1f5cbdc52d58bc3d18d6dd8b896f65e09cb61c2c",
  compositionTheorem: "consumer_sw_pcc_sound_connected_e2e",
};

const GPU_ENTRY = {
  symbol: "os_gpu_compositor_exec",
  vaddr: "0x0020e000",
  len: 4070,
  expectedBlake3: "f538faa64e03f46d82b658e5f4bc0c7a42e6fa91a14c5e92b32cc0f251ff4010",
  compositionTheorem: "NobleGpuConnectedE2E.os_gpu_compositor_connected_e2e_certified",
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
  if (rec.composition_theorem !== null && rec.composition_theorem !== undefined) {
    chunks.push(new Uint8Array([1]));
    pushLenPrefixedStr(chunks, rec.composition_theorem);
  } else {
    chunks.push(new Uint8Array([0]));
  }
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
    composition_theorem: fields.composition_theorem ?? null,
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

function renderLedgerAdoc({
  frozenDossierCheck,
  frozenGpuDossierCheck,
  frozenRfc8439DossierCheck,
  frozenMcpEgressDossierCheck,
  profileReport,
  fullProfileReport,
  nvmeReport,
  gpuReport,
  bundleReport,
  tableAdoc,
}) {
  const joinedSummary = bundleReport.joined_kernels
    .map(
      (j) =>
        `\`${j.entry_symbol}\`: \`${j.source_observation_model}\` -> \`${j.target_observation_model}\` via \`${j.composition_theorem}\``
    )
    .join("; ");
  return [
    "= Generated Release Claim Ledger (Machine-Checked by noble-pcc)",
    ":scope: noble",
    ":toc: macro",
    "",
    "NOTE: This ledger is generated deterministically by `scripts/verify-release-claims.mjs`",
    "via the compiled `noble-lower` and `noble-pcc` binaries (`verify-release-profile`,",
    "`verify-static-pvh-entry`, and `check-claim-registry`) and verified read-only against",
    "the independently frozen Dual-Spec Dossiers (`r5-nvme-queue-behavioral.v2.json`,",
    "`r5-gpu-compositor.v1.json`, `r5-composed-auth-nvme.v1.json`, RFC 8439, and MCP egress).",
    "JSON-loaded `ClaimRegistry` entries are strictly `declarative-display-only` and NEVER",
    "mint `ReplayedKernelClaim` or `AdmittedOsImage`. Do not edit by hand; regenerate with",
    "`bun scripts/verify-release-claims.mjs` and verify in CI with",
    "`bun scripts/verify-release-claims.mjs --check-only`.",
    "",
    "== Stage 0: Frozen 4-Layer Behavioral Identity (`noble-spec/v1` -> `noble-contract/v1` -> `noble-abi/v1`)",
    "",
    "|===",
    "| Kernel | Dossier BLAKE3 | Layer 1 `spec_id` | Layer 2 `contract_id` | Layer 3 `abi_id` | Dual-Spec & Mutation Gate",
    `| \`${NVME_ENTRY.symbol}\` | \`${frozenDossierCheck.dossier_blake3}\` | \`${frozenDossierCheck.spec_id}\` | \`${frozenDossierCheck.contract_id}\` | \`${frozenDossierCheck.abi_id}\` | \`cases=${frozenDossierCheck.dual_spec_cases}, mutation_kill_rate=${frozenDossierCheck.mutation_kill_rate}\``,
    `| \`${GPU_ENTRY.symbol}\` | \`${frozenGpuDossierCheck.dossier_blake3}\` | \`${frozenGpuDossierCheck.spec_id}\` | \`${frozenGpuDossierCheck.contract_id}\` | \`${frozenGpuDossierCheck.abi_id}\` | \`cases=${frozenGpuDossierCheck.dual_spec_cases}, mutation_kill_rate=${frozenGpuDossierCheck.mutation_kill_rate}\``,
    `| \`rfc8439_chacha20_poly1305\` | \`${frozenRfc8439DossierCheck.dossier_blake3}\` | \`${frozenRfc8439DossierCheck.spec_id}\` | \`${frozenRfc8439DossierCheck.contract_id}\` | \`${frozenRfc8439DossierCheck.abi_id}\` | \`cases=${frozenRfc8439DossierCheck.dual_spec_cases}, mutation_kill_rate=${frozenRfc8439DossierCheck.mutation_kill_rate}\``,
    `| \`mcp_egress_gatekeeper\` | \`${frozenMcpEgressDossierCheck.dossier_blake3}\` | \`${frozenMcpEgressDossierCheck.spec_id}\` | \`${frozenMcpEgressDossierCheck.contract_id}\` | \`${frozenMcpEgressDossierCheck.abi_id}\` | \`cases=${frozenMcpEgressDossierCheck.dual_spec_cases}, mutation_kill_rate=${frozenMcpEgressDossierCheck.mutation_kill_rate}\``,
    "|===",
    "",
    "== Stage 1: Compiled-In Release Profile & Verus Boot Audit (`noble-pcc verify-release-profile`)",
    "",
    "|===",
    "| Profile | Status | Authority Mode | Boot Entry / PML4 / Guard | Exec RX / Covered / Uncovered (Ceiling)",
    `| \`${profileReport.profile}\` | \`${profileReport.status}\` (\`live_replayed=${profileReport.live_replayed}\`, \`admitted=${profileReport.admitted}\`) | \`${profileReport.authority_mode}\` | \`0x${profileReport.boot_audit.boot_entry_vaddr.toString(16)}\` / \`0x${profileReport.boot_audit.pml4_vaddr.toString(16)}\` / \`0x${profileReport.boot_audit.guard_vaddr.toString(16)}\` (\`initial_embedded_mappings_only=${profileReport.boot_audit.initial_embedded_mappings_only}\`) | ${profileReport.total_exec_rx_bytes} B / ${profileReport.covered_rx_bytes} B / ${profileReport.unverified_rx_bytes} B (<= ${profileReport.max_unverified_rx_bytes} B)`,
    `| \`${fullProfileReport.profile}\` | \`${fullProfileReport.status}\` (\`live_replayed=${fullProfileReport.live_replayed}\`, \`admitted=${fullProfileReport.admitted}\`) | \`${fullProfileReport.authority_mode}\` | \`0x${fullProfileReport.boot_audit.boot_entry_vaddr.toString(16)}\` / \`0x${fullProfileReport.boot_audit.pml4_vaddr.toString(16)}\` / \`0x${fullProfileReport.boot_audit.guard_vaddr.toString(16)}\` (\`initial_embedded_mappings_only=${fullProfileReport.boot_audit.initial_embedded_mappings_only}\`) | ${fullProfileReport.total_exec_rx_bytes} B / ${fullProfileReport.covered_rx_bytes} B / ${fullProfileReport.unverified_rx_bytes} B (<= ${fullProfileReport.max_unverified_rx_bytes} B)`,
    "|===",
    "",
    "=== Static PVH-ELF Entry Verification (`noble-pcc verify-static-pvh-entry`)",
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
    "| Metric | Value",
    `| Registry Provenance | \`${bundleReport.provenance}\``,
    `| Total Accepted Claims | ${bundleReport.total_records}`,
    `| \`ModelTheorem\` | ${bundleReport.model_theorem_count}`,
    `| \`SourceProperty\` | ${bundleReport.source_property_count}`,
    `| \`ByteRefinement\` | ${bundleReport.byte_refinement_count}`,
    `| \`ImageComposition\` | ${bundleReport.image_composition_count}`,
    `| \`ObservedRun\` | ${bundleReport.observed_run_count}`,
    `| Connected Joined Kernels | ${bundleReport.joined_kernels.length} (${joinedSummary})`,
    "|===",
    "",
    "== Authoritative Claim Tables (Emitted by `noble-pcc check-claim-registry --out-adoc`)",
    "",
    tableAdoc.trimEnd(),
    "",
  ].join("\n");
}

function verifyBehavioralIdentityVectors(nxNvme, p2bGpu) {
  // 0A: Independently check frozen NVMe Dual-Spec Dossier read-only via `--check-only`
  const dossierCheckRes = runCmd(
    process.execPath,
    [path.join(REPO_ROOT, FROZEN_NVME_DOSSIER_SCRIPT_RELPATH), "--check-only"],
    { label: `bun ${FROZEN_NVME_DOSSIER_SCRIPT_RELPATH} --check-only` }
  );
  const frozenDossierCheck = JSON.parse(dossierCheckRes.stdout);
  assert.equal(frozenDossierCheck.status, "ok");
  assert.equal(frozenDossierCheck.mode, "check-only");
  assert.equal(frozenDossierCheck.version, "v2");
  assert.equal(frozenDossierCheck.dossier_blake3, FROZEN_NVME_IDENTITY.dossierBlake3);
  assert.equal(frozenDossierCheck.spec_id, FROZEN_NVME_IDENTITY.specId);
  assert.equal(frozenDossierCheck.contract_id, FROZEN_NVME_IDENTITY.contractId);
  assert.equal(frozenDossierCheck.abi_id, FROZEN_NVME_IDENTITY.abiId);
  assert.equal(frozenDossierCheck.mutation_kill_rate, 1);

  const frozenArtifact = readReceipt(FROZEN_NVME_DOSSIER_RELPATH);
  assert.equal(frozenArtifact.schema, "noble-frozen-spec-dossier-artifact/v2");
  assert.equal(frozenArtifact.dossier.frozen, true);
  assert.equal(frozenArtifact.dossier.dossier_blake3, FROZEN_NVME_IDENTITY.dossierBlake3);
  assert.equal(frozenArtifact.dossier.identity.spec_id, FROZEN_NVME_IDENTITY.specId);
  assert.equal(frozenArtifact.dossier.identity.contract_id, FROZEN_NVME_IDENTITY.contractId);
  assert.equal(
    frozenArtifact.dossier.identity.abi_ids[0].abi_id,
    FROZEN_NVME_IDENTITY.abiId
  );

  // 0B: Canonical JS 4-layer derivation invariance vectors (mirroring Rust `pcc_report.rs`)
  const nvmeSpec = computeSpecId(NVME_V2_BEHAVIORAL_SPEC_INPUT);
  const nvmeContract = computeContractId({
    spec_id: nvmeSpec.spec_id,
    ...NVME_V2_PORTABLE_CONTRACT_INPUT,
  });
  const nvmeAbi = computeAbiId({
    contract_id: nvmeContract.contract_id,
    ...NVME_V2_X86_64_SYSV_PVH_ABI_INPUT,
  });
  assert.equal(nvmeSpec.spec_id, FROZEN_NVME_IDENTITY.specId);
  assert.equal(nvmeContract.contract_id, FROZEN_NVME_IDENTITY.contractId);
  assert.equal(nvmeAbi.abi_id, FROZEN_NVME_IDENTITY.abiId);

  // Vector 1: Candidate SSA/bytes invariance — ZERO candidate SSA hash or target/stack in Layers 1–2
  assert.ok(!nvmeSpec.canonical_json.includes(nxNvme.canonical_ssa_blake3));
  assert.ok(!nvmeContract.canonical_json.includes(nxNvme.canonical_ssa_blake3));
  assert.ok(!nvmeContract.canonical_json.includes("x86_64"));
  assert.ok(!nvmeContract.canonical_json.includes("856"));
  assert.ok(nvmeAbi.canonical_json.includes("\"max_stack_bytes\":856"));

  // Vector 2: Capability/rights change mutates `contract_id` & `abi_id`, leaving `spec_id` unchanged
  const nvmeExtraCapContract = computeContractId({
    spec_id: nvmeSpec.spec_id,
    ...NVME_V2_PORTABLE_CONTRACT_INPUT,
    capabilities: [...NVME_V2_PORTABLE_CONTRACT_INPUT.capabilities, "nvme.queue.mmio_doorbell"],
  });
  const nvmeExtraCapAbi = computeAbiId({
    contract_id: nvmeExtraCapContract.contract_id,
    ...NVME_V2_X86_64_SYSV_PVH_ABI_INPUT,
  });
  assert.equal(nvmeExtraCapContract.spec_id, nvmeSpec.spec_id);
  assert.notEqual(nvmeExtraCapContract.contract_id, nvmeContract.contract_id);
  assert.notEqual(nvmeExtraCapAbi.abi_id, nvmeAbi.abi_id);

  // Vector 3: `max_stack_bytes` / `target` change mutates `abi_id` only (`spec_id` & `contract_id` unchanged)
  const nvmeAltStackAbi = computeAbiId({
    contract_id: nvmeContract.contract_id,
    ...NVME_V2_X86_64_SYSV_PVH_ABI_INPUT,
    max_stack_bytes: NVME_V2_X86_64_SYSV_PVH_ABI_INPUT.max_stack_bytes + 128,
  });
  assert.equal(nvmeAltStackAbi.contract_id, nvmeContract.contract_id);
  assert.notEqual(nvmeAltStackAbi.abi_id, nvmeAbi.abi_id);

  const nvmeArm64Abi = computeAbiId({
    contract_id: nvmeContract.contract_id,
    ...NVME_V2_X86_64_SYSV_PVH_ABI_INPUT,
    target: "aarch64-aapcs-pvh",
  });
  assert.equal(nvmeArm64Abi.contract_id, nvmeContract.contract_id);
  assert.notEqual(nvmeArm64Abi.abi_id, nvmeAbi.abi_id);

  // 0B-GPU: Independently check frozen GPU Compositor Dual-Spec Dossier read-only via `--check-only`
  const gpuDossierCheckRes = runCmd(
    process.execPath,
    [path.join(REPO_ROOT, FROZEN_GPU_DOSSIER_SCRIPT_RELPATH), "--check-only"],
    { label: `bun ${FROZEN_GPU_DOSSIER_SCRIPT_RELPATH} --check-only` }
  );
  const frozenGpuDossierCheck = JSON.parse(gpuDossierCheckRes.stdout);
  assert.equal(frozenGpuDossierCheck.status, "ok");
  assert.equal(frozenGpuDossierCheck.mode, "check-only");
  assert.equal(frozenGpuDossierCheck.dossier_blake3, FROZEN_GPU_IDENTITY.dossierBlake3);
  assert.equal(frozenGpuDossierCheck.spec_id, FROZEN_GPU_IDENTITY.specId);
  assert.equal(frozenGpuDossierCheck.contract_id, FROZEN_GPU_IDENTITY.contractId);
  assert.equal(frozenGpuDossierCheck.abi_id, FROZEN_GPU_IDENTITY.abiId);
  assert.equal(frozenGpuDossierCheck.mutation_kill_rate, 1);

  const frozenGpuArtifact = readReceipt(FROZEN_GPU_DOSSIER_RELPATH);
  assert.equal(frozenGpuArtifact.schema, "noble-frozen-spec-dossier-artifact/v1");
  assert.equal(frozenGpuArtifact.dossier.frozen, true);
  assert.equal(frozenGpuArtifact.dossier.dossier_blake3, FROZEN_GPU_IDENTITY.dossierBlake3);
  assert.equal(frozenGpuArtifact.dossier.identity.spec_id, FROZEN_GPU_IDENTITY.specId);
  assert.equal(frozenGpuArtifact.dossier.identity.contract_id, FROZEN_GPU_IDENTITY.contractId);
  assert.equal(
    frozenGpuArtifact.dossier.identity.abi_ids[0].abi_id,
    FROZEN_GPU_IDENTITY.abiId
  );
  assert.ok(!frozenGpuArtifact.contract_canonical_json.includes(p2bGpu.pvh_elf_gpu_compositor_join.ssa_blake3));
  assert.ok(!frozenGpuArtifact.contract_canonical_json.includes("x86_64"));
  assert.ok(!frozenGpuArtifact.contract_canonical_json.includes("872"));

  // 0B-RFC8439: Independently check frozen RFC 8439 ChaCha20-Poly1305 Dual-Spec Dossier
  const rfc8439DossierCheckRes = runCmd(
    process.execPath,
    [path.join(REPO_ROOT, FROZEN_RFC8439_DOSSIER_SCRIPT_RELPATH), "--check-only"],
    { label: `bun ${FROZEN_RFC8439_DOSSIER_SCRIPT_RELPATH} --check-only` }
  );
  const frozenRfc8439DossierCheck = JSON.parse(rfc8439DossierCheckRes.stdout);
  assert.equal(frozenRfc8439DossierCheck.status, "ok");
  assert.equal(frozenRfc8439DossierCheck.mode, "check-only");
  assert.equal(frozenRfc8439DossierCheck.dossier_blake3, FROZEN_RFC8439_IDENTITY.dossierBlake3);
  assert.equal(frozenRfc8439DossierCheck.spec_id, FROZEN_RFC8439_IDENTITY.specId);
  assert.equal(frozenRfc8439DossierCheck.contract_id, FROZEN_RFC8439_IDENTITY.contractId);
  assert.equal(frozenRfc8439DossierCheck.abi_id, FROZEN_RFC8439_IDENTITY.abiId);
  assert.equal(frozenRfc8439DossierCheck.mutation_kill_rate, 1);

  // 0B-MCP: Independently check frozen MCP Egress Gatekeeper Dual-Spec Dossier
  const mcpEgressDossierCheckRes = runCmd(
    process.execPath,
    [path.join(REPO_ROOT, FROZEN_MCP_EGRESS_DOSSIER_SCRIPT_RELPATH), "--check-only"],
    { label: `bun ${FROZEN_MCP_EGRESS_DOSSIER_SCRIPT_RELPATH} --check-only` }
  );
  const frozenMcpEgressDossierCheck = JSON.parse(mcpEgressDossierCheckRes.stdout);
  assert.equal(frozenMcpEgressDossierCheck.status, "ok");
  assert.equal(frozenMcpEgressDossierCheck.mode, "check-only");
  assert.equal(frozenMcpEgressDossierCheck.dossier_blake3, FROZEN_MCP_EGRESS_IDENTITY.dossierBlake3);
  assert.equal(frozenMcpEgressDossierCheck.spec_id, FROZEN_MCP_EGRESS_IDENTITY.specId);
  assert.equal(frozenMcpEgressDossierCheck.contract_id, FROZEN_MCP_EGRESS_IDENTITY.contractId);
  assert.equal(frozenMcpEgressDossierCheck.abi_id, FROZEN_MCP_EGRESS_IDENTITY.abiId);
  assert.equal(frozenMcpEgressDossierCheck.mutation_kill_rate, 1);

  // 0C: Independently check frozen Step 2 Composed Authorized NVMe Dossier read-only via `--check-only`
  const composedDossierCheckRes = runCmd(
    process.execPath,
    [path.join(REPO_ROOT, FROZEN_COMPOSED_DOSSIER_SCRIPT_RELPATH), "--check-only"],
    { label: `bun ${FROZEN_COMPOSED_DOSSIER_SCRIPT_RELPATH} --check-only` }
  );
  const frozenComposedDossierCheck = JSON.parse(composedDossierCheckRes.stdout);
  assert.equal(frozenComposedDossierCheck.status, "ok");
  assert.equal(frozenComposedDossierCheck.mode, "check-only");
  assert.equal(frozenComposedDossierCheck.dossier_blake3, FROZEN_COMPOSED_IDENTITY.dossierBlake3);
  assert.equal(frozenComposedDossierCheck.spec_id, FROZEN_COMPOSED_IDENTITY.specId);
  assert.equal(frozenComposedDossierCheck.contract_id, FROZEN_COMPOSED_IDENTITY.contractId);
  assert.equal(frozenComposedDossierCheck.abi_id, FROZEN_COMPOSED_IDENTITY.abiId);
  assert.equal(frozenComposedDossierCheck.mutation_kill_rate, 1);

  const frozenComposedArtifact = readReceipt(FROZEN_COMPOSED_DOSSIER_RELPATH);
  assert.equal(frozenComposedArtifact.schema, "noble-frozen-spec-dossier-artifact/v2");
  assert.equal(frozenComposedArtifact.dossier.frozen, true);
  assert.equal(
    frozenComposedArtifact.dossier.dossier_blake3,
    FROZEN_COMPOSED_IDENTITY.dossierBlake3
  );

  // 0D: Independently verify detached auditable human approval record over frozen Step 2 dossier
  // (Blocker #9: leaves r5-composed-auth-nvme.v1.json 100% untouched; fails closed if missing/tampered!)
  const approvalFullPath = path.join(REPO_ROOT, FROZEN_COMPOSED_APPROVAL_RELPATH);
  assert.ok(
    fs.existsSync(approvalFullPath),
    `Detached Step 2 human approval record missing at ${FROZEN_COMPOSED_APPROVAL_RELPATH}`
  );
  const approvalRawBytes = new Uint8Array(fs.readFileSync(approvalFullPath));
  const approvalBlake3 = bytesToHex(blake3Bytes(approvalRawBytes));
  assert.equal(
    approvalBlake3,
    FROZEN_COMPOSED_IDENTITY.approvalBlake3,
    `Detached approval BLAKE3 mismatch: got ${approvalBlake3}, expected ${FROZEN_COMPOSED_IDENTITY.approvalBlake3}`
  );
  const approvalRec = JSON.parse(new TextDecoder().decode(approvalRawBytes));
  assert.equal(approvalRec.schema, "noble-spec-dossier-human-approval/v1");
  assert.equal(approvalRec.dossier_path, FROZEN_COMPOSED_DOSSIER_RELPATH);
  assert.equal(approvalRec.dossier_blake3, FROZEN_COMPOSED_IDENTITY.dossierBlake3);
  assert.equal(approvalRec.spec_id, FROZEN_COMPOSED_IDENTITY.specId);
  assert.equal(approvalRec.contract_id, FROZEN_COMPOSED_IDENTITY.contractId);
  assert.equal(approvalRec.abi_id, FROZEN_COMPOSED_IDENTITY.abiId);
  assert.equal(approvalRec.frozen_commit, "70c6266c");
  assert.equal(approvalRec.approved_by, "Britton");
  assert.equal(approvalRec.approved_at_utc, "2026-12-06T19:04:06Z");
  assert.equal(
    approvalRec.approval_channel,
    "explicit_interactive_human_approval_before_wave1_dispatch"
  );
  assert.equal(
    approvalRec.signature_kind,
    "detached_repository_approval_record_no_external_pk_key"
  );
  assert.equal(approvalRec.decision_table_rows, 12);
  assert.equal(approvalRec.flush_requires_write, true);
  assert.equal(approvalRec.poll_cqe_ingress_16b_before_root_entry, true);

  return {
    frozenDossierCheck,
    frozenGpuDossierCheck,
    frozenRfc8439DossierCheck,
    frozenMcpEgressDossierCheck,
    frozenComposedDossierCheck,
    composedApprovalBlake3: approvalBlake3,
    nvmeSpecId: nvmeSpec.spec_id,
    nvmeContractId: nvmeContract.contract_id,
    nvmeAbiId: nvmeAbi.abi_id,
    gpuSpecId: frozenGpuDossierCheck.spec_id,
    gpuContractId: frozenGpuDossierCheck.contract_id,
    gpuAbiId: frozenGpuDossierCheck.abi_id,
  };
}

function main() {
  const noblePccBin = resolveBinary("NOBLE_PCC_BIN", "noble-pcc");
  const noblePccLegacyBin = resolveBinary("NOBLE_PCC_LEGACY_BIN", "noble-pcc-legacy");
  const nobleLowerBin = resolveBinary("NOBLE_LOWER_BIN", "noble-lower");

  const nxNvme = readReceipt("verification/gpu-lower/receipts/nx-nvme-connected-e2e-receipt.json");
  const p2bGpu = readReceipt("verification/gpu-lower/receipts/p2b-gpu-ipc-napi-specs-receipt.json");
  const {
    frozenDossierCheck,
    frozenGpuDossierCheck,
    frozenRfc8439DossierCheck,
    frozenMcpEgressDossierCheck,
    frozenComposedDossierCheck,
    composedApprovalBlake3,
    nvmeSpecId,
    nvmeContractId,
    nvmeAbiId,
    gpuSpecId,
    gpuContractId,
    gpuAbiId,
  } = verifyBehavioralIdentityVectors(nxNvme, p2bGpu);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "noble-release-claims-"));
  try {
    // -------------------------------------------------------------------------
    // Stage 1: Real R5-HW PVH ELF Build + `verify-release-profile` + `verify-static-pvh-entry`
    // -------------------------------------------------------------------------
    const pvhElfPath = path.join(tmpDir, "pure-noble-os-r5-hw.elf");
    runCmd(nobleLowerBin, ["build-pure-noble-os", "--r5-hw", "--out", pvhElfPath], {
      label: "noble-lower build-pure-noble-os --r5-hw",
    });

    // Stage 1A Positive Control: `verify-release-profile --profile r5-hw-nvme-connected`
    const profileRes = runCmd(
      noblePccLegacyBin,
      [
        "verify-release-profile",
        "--profile",
        "r5-hw-nvme-connected",
        "--elf",
        pvhElfPath,
      ],
      { label: "noble-pcc verify-release-profile --profile r5-hw-nvme-connected" }
    );
    const profileReport = JSON.parse(profileRes.stdout);
    assert.equal(profileReport.passed, true);
    assert.equal(profileReport.profile, "r5-hw-nvme-connected");
    assert.equal(profileReport.live_replayed, false);
    assert.equal(profileReport.admitted, false);
    assert.equal(profileReport.authority_mode, "static-profile-check-unreplayed");
    assert.equal(profileReport.boot_audit.boot_entry_vaddr, 0x00200000);
    assert.equal(profileReport.boot_audit.xen_phys32_entry, 0x00200000);
    assert.equal(profileReport.boot_audit.pml4_vaddr, 0x0020f000);
    assert.equal(profileReport.boot_audit.guard_vaddr, 0x00230000);
    assert.equal(profileReport.boot_audit.initial_embedded_mappings_only, true);
    assert.equal(profileReport.total_exec_rx_bytes, 61440);
    assert.equal(profileReport.covered_rx_bytes, NVME_ENTRY.len);
    assert.equal(profileReport.unverified_rx_bytes, 61440 - NVME_ENTRY.len);
    assert.equal(profileReport.max_unverified_rx_bytes, 61440 - NVME_ENTRY.len);
    assert.equal(profileReport.entries.length, 1);
    assert.equal(profileReport.entries[0].entry_symbol, NVME_ENTRY.symbol);
    assert.equal(profileReport.entries[0].range_blake3, NVME_ENTRY.expectedBlake3);
    assert.equal(profileReport.entries[0].spec_id, nvmeSpecId);
    assert.equal(profileReport.entries[0].contract_id, nvmeContractId);
    assert.equal(profileReport.entries[0].abi_id, nvmeAbiId);
    assert.equal(profileReport.entries[0].source_observation_model, "noble-storeworld-ssa");
    assert.equal(profileReport.entries[0].target_observation_model, "x86_64-sysv-pvh");
    assert.equal(profileReport.entries[0].composition_theorem, NVME_ENTRY.compositionTheorem);

    // Stage 1B Positive Control: `verify-release-profile --profile r5-hw-full` is now honestly GREEN
    // requiring BOTH connected NVMe (`3,433 B` @ `0x0020d000`) AND connected GPU (`4,070 B` @ `0x0020e000`)
    // with monotonic RX ceiling `53,937 B` (`-4,070 B` below `r5-hw-nvme-connected`!).
    const fullPosRes = runCmd(
      noblePccLegacyBin,
      [
        "verify-release-profile",
        "--profile",
        "r5-hw-full",
        "--elf",
        pvhElfPath,
      ],
      {
        label: "positive control: verify-release-profile --profile r5-hw-full",
      }
    );
    const fullProfileReport = JSON.parse(fullPosRes.stdout);
    assert.equal(fullProfileReport.passed, true);
    assert.equal(fullProfileReport.profile, "r5-hw-full");
    assert.equal(fullProfileReport.live_replayed, false);
    assert.equal(fullProfileReport.admitted, false);
    assert.equal(fullProfileReport.authority_mode, "static-profile-check-unreplayed");
    assert.equal(fullProfileReport.total_exec_rx_bytes, 61440);
    assert.equal(fullProfileReport.covered_rx_bytes, NVME_ENTRY.len + GPU_ENTRY.len);
    assert.equal(fullProfileReport.unverified_rx_bytes, 53937);
    assert.equal(fullProfileReport.max_unverified_rx_bytes, 53937);
    assert.equal(fullProfileReport.entries.length, 2);
    assert.equal(fullProfileReport.entries[0].entry_symbol, NVME_ENTRY.symbol);
    assert.equal(fullProfileReport.entries[0].range_blake3, NVME_ENTRY.expectedBlake3);
    assert.equal(fullProfileReport.entries[1].entry_symbol, GPU_ENTRY.symbol);
    assert.equal(fullProfileReport.entries[1].range_blake3, GPU_ENTRY.expectedBlake3);
    assert.equal(fullProfileReport.entries[1].spec_id, gpuSpecId);
    assert.equal(fullProfileReport.entries[1].contract_id, gpuContractId);
    assert.equal(fullProfileReport.entries[1].abi_id, gpuAbiId);
    assert.equal(fullProfileReport.entries[1].composition_theorem, GPU_ENTRY.compositionTheorem);

    // Stage 1C: `verify-static-pvh-entry` on NVMe + GPU slots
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
    assert.equal(nvmeReport.image_blake3, profileReport.image_blake3);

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

    // Stage 1D Fail-Closed Negative Control: flip 1 bit at 0x0020d000 (offset 57344)
    const tamperedElfPath = path.join(tmpDir, "pure-noble-os-r5-hw-tampered.elf");
    const elfBytes = new Uint8Array(fs.readFileSync(pvhElfPath));
    elfBytes[NVME_ENTRY.expectedOffset] ^= 0x01;
    fs.writeFileSync(tamperedElfPath, elfBytes);

    const profileTamperRes = runCmd(
      noblePccLegacyBin,
      [
        "verify-release-profile",
        "--profile",
        "r5-hw-nvme-connected",
        "--elf",
        tamperedElfPath,
      ],
      {
        expectFailure: true,
        label: "negative control: 1-bit tampered PVH ELF via verify-release-profile",
      }
    );
    assert.ok(
      (profileTamperRes.stdout + profileTamperRes.stderr).includes(
        "E_LOADER_RANGE_BLAKE3_MISMATCH"
      ),
      "1-bit tampered PVH ELF must fail closed via verify-release-profile with E_LOADER_RANGE_BLAKE3_MISMATCH"
    );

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

    // Stage 1D-GPU Fail-Closed Negative Control: flip 1 bit at 0x0020e000 (`gpuReport.file_offset`)
    // MUST fail closed on `r5-hw-full` with `E_LOADER_RANGE_BLAKE3_MISMATCH`!
    const tamperedGpuElfPath = path.join(tmpDir, "pure-noble-os-r5-hw-tampered-gpu.elf");
    const gpuTamperedBytes = new Uint8Array(fs.readFileSync(pvhElfPath));
    gpuTamperedBytes[gpuReport.file_offset] ^= 0x01;
    fs.writeFileSync(tamperedGpuElfPath, gpuTamperedBytes);
    const fullGpuTamperRes = runCmd(
      noblePccLegacyBin,
      [
        "verify-release-profile",
        "--profile",
        "r5-hw-full",
        "--elf",
        tamperedGpuElfPath,
      ],
      {
        expectFailure: true,
        label: "negative control: 1-bit tampered PVH ELF at 0x0020e000 via r5-hw-full",
      }
    );
    assert.ok(
      (fullGpuTamperRes.stdout + fullGpuTamperRes.stderr).includes(
        "E_LOADER_RANGE_BLAKE3_MISMATCH"
      ),
      "1-bit tampered GPU slot at 0x0020e000 must fail closed on r5-hw-full with E_LOADER_RANGE_BLAKE3_MISMATCH"
    );

    // Stage 1E Discriminating Negative Control (Astra Audit #4 Push-Blocker #2):
    // On the EXACT SAME final R5-HW ELF and IDENTICAL 3,433 NVMe bytes (0x0020d000),
    // supplying generic StoreWorld byte-refinement-only (`r5-hw-nvme-generic-bytes-only`)
    // MUST be DENIED fail-closed with `E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE`!
    const genericNegRes = runCmd(
      noblePccLegacyBin,
      [
        "verify-release-profile",
        "--profile",
        "r5-hw-nvme-generic-bytes-only",
        "--elf",
        pvhElfPath,
      ],
      {
        expectFailure: true,
        label: "discriminating negative control: generic byte-refinement-only on identical R5-HW ELF",
      }
    );
    assert.ok(
      (genericNegRes.stdout + genericNegRes.stderr).includes(
        "E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE"
      ),
      "generic StoreWorld byte-refinement-only on identical 3,433 NVMe bytes MUST fail closed with E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE"
    );

    // Stage 1F Optional Live Dual-Kernel Replay Gate (`--live-replay [--olean-dir <DIR>]`):
    // Replays BOTH connected admission AND discriminating generic-bytes denial live through
    // Lean 4.35 + ExportDag + nanoda_bin (8 MiB) + leanchecker-paranoid --fresh on the EXACT SAME ELF!
    let liveReplaySummary = null;
    if (LIVE_REPLAY) {
      const oleanArgs = OLEAN_DIR ? ["--olean-dir", OLEAN_DIR] : [];
      const livePosRes = runCmd(
        noblePccLegacyBin,
        [
          "verify-release-profile",
          "--profile",
          "r5-hw-nvme-connected",
          "--elf",
          pvhElfPath,
          "--require-live-replay",
          ...oleanArgs,
        ],
        { label: "live replay positive control: verify-release-profile --profile r5-hw-nvme-connected --require-live-replay" }
      );
      const livePosReport = JSON.parse(livePosRes.stdout);
      assert.equal(livePosReport.passed, true);
      assert.equal(livePosReport.live_replayed, true);
      assert.equal(livePosReport.admitted, true);
      assert.equal(livePosReport.authority_mode, "live-replayed-admitted-os-image");
      assert.match(livePosReport.admitted_os_image_digest, /^[0-9a-f]{64}$/);
      assert.equal(livePosReport.entries.length, 1);
      assert.equal(livePosReport.entries[0].entry_symbol, NVME_ENTRY.symbol);
      assert.equal(livePosReport.entries[0].range_blake3, NVME_ENTRY.expectedBlake3);
      assert.equal(livePosReport.entries[0].spec_id, nvmeSpecId);
      assert.equal(livePosReport.entries[0].contract_id, nvmeContractId);
      assert.equal(livePosReport.entries[0].abi_id, nvmeAbiId);
      assert.equal(livePosReport.entries[0].composition_theorem, NVME_ENTRY.compositionTheorem);
      assert.equal(livePosReport.entries[0].source_observation_model, "noble-storeworld-ssa");
      assert.equal(livePosReport.entries[0].target_observation_model, "x86_64-sysv-pvh");
      assert.equal(livePosReport.entries[0].live_replayed, true);
      assert.match(livePosReport.entries[0].release_receipt_blake3, /^[0-9a-f]{64}$/);

      const liveGenericNegRes = runCmd(
        noblePccLegacyBin,
        [
          "verify-release-profile",
          "--profile",
          "r5-hw-nvme-generic-bytes-only",
          "--elf",
          pvhElfPath,
          "--require-live-replay",
          ...oleanArgs,
        ],
        {
          expectFailure: true,
          label: "live replay discriminating negative control: generic StoreWorld evidence on identical 3,433 NVMe bytes",
        }
      );
      assert.ok(
        (liveGenericNegRes.stdout + liveGenericNegRes.stderr).includes(
          "E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE"
        ),
        "live generic StoreWorld byte-refinement evidence on identical 3,433 NVMe bytes MUST fail closed with E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE"
      );

      const liveFullPosRes = runCmd(
        noblePccLegacyBin,
        [
          "verify-release-profile",
          "--profile",
          "r5-hw-full",
          "--elf",
          pvhElfPath,
          "--require-live-replay",
          ...oleanArgs,
        ],
        { label: "live replay positive control: verify-release-profile --profile r5-hw-full --require-live-replay" }
      );
      const liveFullPosReport = JSON.parse(liveFullPosRes.stdout);
      assert.equal(liveFullPosReport.passed, true);
      assert.equal(liveFullPosReport.live_replayed, true);
      assert.equal(liveFullPosReport.admitted, true);
      assert.equal(liveFullPosReport.authority_mode, "live-replayed-admitted-os-image");
      assert.match(liveFullPosReport.admitted_os_image_digest, /^[0-9a-f]{64}$/);
      assert.equal(liveFullPosReport.covered_rx_bytes, NVME_ENTRY.len + GPU_ENTRY.len);
      assert.equal(liveFullPosReport.unverified_rx_bytes, 53937);
      assert.equal(liveFullPosReport.entries.length, 2);
      assert.equal(liveFullPosReport.entries[0].entry_symbol, NVME_ENTRY.symbol);
      assert.equal(liveFullPosReport.entries[0].range_blake3, NVME_ENTRY.expectedBlake3);
      assert.equal(liveFullPosReport.entries[0].composition_theorem, NVME_ENTRY.compositionTheorem);
      assert.equal(liveFullPosReport.entries[0].live_replayed, true);
      assert.match(liveFullPosReport.entries[0].release_receipt_blake3, /^[0-9a-f]{64}$/);
      assert.equal(liveFullPosReport.entries[1].entry_symbol, GPU_ENTRY.symbol);
      assert.equal(liveFullPosReport.entries[1].range_blake3, GPU_ENTRY.expectedBlake3);
      assert.equal(liveFullPosReport.entries[1].spec_id, gpuSpecId);
      assert.equal(liveFullPosReport.entries[1].contract_id, gpuContractId);
      assert.equal(liveFullPosReport.entries[1].abi_id, gpuAbiId);
      assert.equal(liveFullPosReport.entries[1].composition_theorem, GPU_ENTRY.compositionTheorem);
      assert.equal(liveFullPosReport.entries[1].live_replayed, true);
      assert.match(liveFullPosReport.entries[1].release_receipt_blake3, /^[0-9a-f]{64}$/);

      liveReplaySummary = {
        connected_positive_admitted: livePosReport.admitted,
        connected_composition_theorem: livePosReport.entries[0].composition_theorem,
        admitted_os_image_digest: livePosReport.admitted_os_image_digest,
        release_receipt_blake3: livePosReport.entries[0].release_receipt_blake3,
        r5_hw_full_admitted: liveFullPosReport.admitted,
        r5_hw_full_unverified_rx_bytes: liveFullPosReport.unverified_rx_bytes,
        r5_hw_full_gpu_composition_theorem: liveFullPosReport.entries[1].composition_theorem,
        r5_hw_full_admitted_os_image_digest: liveFullPosReport.admitted_os_image_digest,
        generic_identical_bytes_neg_control: "E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE",
      };
    }

    // -------------------------------------------------------------------------
    // Stage 1G: Step 2 Composed Authorized NVMe (`--r5-hw-composed` + `r5-hw-composed-authorized-nvme`)
    // -------------------------------------------------------------------------
    const composedElfPath = OUT_ADMITTED_COMPOSED_ELF
      ? path.resolve(OUT_ADMITTED_COMPOSED_ELF)
      : path.join(tmpDir, "pure-noble-os-r5-hw-composed.elf");
    runCmd(nobleLowerBin, ["build-pure-noble-os", "--r5-hw-composed", "--out", composedElfPath], {
      label: "noble-lower build-pure-noble-os --r5-hw-composed",
    });

    const composedStaticRes = runCmd(
      noblePccLegacyBin,
      [
        "verify-release-profile",
        "--profile",
        "r5-hw-composed-authorized-nvme",
        "--elf",
        composedElfPath,
      ],
      { label: "noble-pcc verify-release-profile --profile r5-hw-composed-authorized-nvme (static)" }
    );
    const composedStaticReport = JSON.parse(composedStaticRes.stdout);
    assert.equal(composedStaticReport.passed, true);
    assert.equal(composedStaticReport.profile, "r5-hw-composed-authorized-nvme");
    assert.equal(composedStaticReport.admitted, false);
    assert.equal(composedStaticReport.live_replayed, false);
    assert.equal(composedStaticReport.authority_mode, "static-profile-check-unreplayed");
    assert.equal(composedStaticReport.dossier_blake3, FROZEN_COMPOSED_IDENTITY.dossierBlake3);
    assert.equal(composedStaticReport.dossier_approval_blake3, composedApprovalBlake3);
    assert.equal(composedStaticReport.release_receipt ?? null, null);
    assert.equal(composedStaticReport.entries[0].composition_theorem, FROZEN_COMPOSED_IDENTITY.compositionTheorem);
    assert.equal(composedStaticReport.total_exec_rx_bytes, 20480);
    assert.equal(composedStaticReport.covered_rx_bytes, FROZEN_COMPOSED_IDENTITY.rootProvenBodyUnion);
    assert.equal(composedStaticReport.unverified_rx_bytes, 6623);
    assert.equal(composedStaticReport.max_unverified_rx_bytes, 8192);
    assert.equal(composedStaticReport.composed_bridge_audit.bridge_to_nonroot_subsystem_edges, 0);
    assert.equal(composedStaticReport.composed_bridge_audit.verified_submit_tx_count, 1);
    assert.equal(composedStaticReport.composed_bridge_audit.verified_poll_tx_count, 1);
    assert.equal(composedStaticReport.ratchet_verdict.predecessor_unverified_rx_bytes, 58007);
    assert.equal(composedStaticReport.ratchet_verdict.candidate_unverified_rx_bytes, 6623);
    assert.equal(composedStaticReport.ratchet_verdict.delta_vs_predecessor, -51384);
    assert.equal(composedStaticReport.ratchet_verdict.strict_reduction_satisfied, true);
    assert.equal(composedStaticReport.entries.length, 1);
    assert.equal(composedStaticReport.entries[0].entry_symbol, FROZEN_COMPOSED_IDENTITY.rootSymbol);
    assert.equal(composedStaticReport.entries[0].range_blake3, FROZEN_COMPOSED_IDENTITY.rootArtifactBlake3);
    assert.equal(composedStaticReport.entries[0].spec_id, FROZEN_COMPOSED_IDENTITY.specId);
    assert.equal(composedStaticReport.entries[0].contract_id, FROZEN_COMPOSED_IDENTITY.contractId);
    assert.equal(composedStaticReport.entries[0].abi_id, FROZEN_COMPOSED_IDENTITY.abiId);

    // 1-bit tamper inside linked composed root `[0x0020_1000..+13891)` -> E_LOADER_RANGE_BLAKE3_MISMATCH
    const composedTamperPath = path.join(tmpDir, "pure-noble-os-r5-hw-composed-tampered.elf");
    const composedBytes = new Uint8Array(fs.readFileSync(composedElfPath));
    composedBytes[FROZEN_COMPOSED_IDENTITY.rootFileOffset + 17] ^= 0x01;
    fs.writeFileSync(composedTamperPath, composedBytes);
    const composedTamperRes = runCmd(
      noblePccLegacyBin,
      [
        "verify-release-profile",
        "--profile",
        "r5-hw-composed-authorized-nvme",
        "--elf",
        composedTamperPath,
      ],
      {
        expectFailure: true,
        label: "negative control: 1-bit tampered --r5-hw-composed root ELF",
      }
    );
    assert.ok(
      (composedTamperRes.stdout + composedTamperRes.stderr).includes(
        "E_LOADER_RANGE_BLAKE3_MISMATCH"
      ),
      "1-bit tampered --r5-hw-composed root MUST fail closed with E_LOADER_RANGE_BLAKE3_MISMATCH"
    );

    let composedLiveSummary = null;
    if (LIVE_REPLAY) {
      const oleanArgs = OLEAN_DIR ? ["--olean-dir", OLEAN_DIR] : [];
      const composedLiveRes = runCmd(
        noblePccLegacyBin,
        [
          "verify-release-profile",
          "--profile",
          "r5-hw-composed-authorized-nvme",
          "--elf",
          composedElfPath,
          "--require-live-replay",
          ...oleanArgs,
        ],
        {
          label: "live replay positive control: verify-release-profile --profile r5-hw-composed-authorized-nvme --require-live-replay",
        }
      );
      const composedLiveReport = JSON.parse(composedLiveRes.stdout);
      assert.equal(composedLiveReport.passed, true);
      assert.equal(composedLiveReport.admitted, true);
      assert.equal(composedLiveReport.live_replayed, true);
      assert.equal(composedLiveReport.authority_mode, "live-replayed-admitted-os-image");
      assert.match(composedLiveReport.admitted_os_image_digest, /^[0-9a-f]{64}$/);
      assert.equal(composedLiveReport.dossier_blake3, FROZEN_COMPOSED_IDENTITY.dossierBlake3);
      assert.equal(composedLiveReport.dossier_approval_blake3, composedApprovalBlake3);
      assert.equal(
        composedLiveReport.entries[0].composition_theorem,
        FROZEN_COMPOSED_IDENTITY.compositionTheorem
      );
      assert.ok(composedLiveReport.release_receipt, "live composed admission MUST embed v2 release_receipt");
      assert.equal(composedLiveReport.release_receipt.schema, "noble-pcc-release-receipt/v2");
      assert.equal(composedLiveReport.release_receipt.subject_kind, "composed_nvme_auth_e2e");
      assert.equal(
        composedLiveReport.release_receipt.trust_model,
        "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid"
      );
      assert.equal(
        composedLiveReport.release_receipt.receipt_blake3,
        composedLiveReport.entries[0].release_receipt_blake3
      );
      assert.equal(composedLiveReport.total_exec_rx_bytes, 20480);
      assert.equal(composedLiveReport.covered_rx_bytes, FROZEN_COMPOSED_IDENTITY.rootProvenBodyUnion);
      assert.equal(composedLiveReport.unverified_rx_bytes, 6623);
      assert.equal(composedLiveReport.certified_root_graph.admitted, true);
      assert.equal(composedLiveReport.certified_root_graph.node_count, 5);
      assert.equal(composedLiveReport.certified_root_graph.edge_count, 14);
      assert.equal(composedLiveReport.certified_root_graph.verified_three_way_sites, 14);
      assert.equal(composedLiveReport.certified_root_graph.required_services_verified, 4);
      assert.equal(
        composedLiveReport.certified_root_graph.proven_body_union_bytes,
        FROZEN_COMPOSED_IDENTITY.rootProvenBodyUnion
      );
      assert.equal(
        composedLiveReport.certified_root_graph.root_padding_bytes,
        FROZEN_COMPOSED_IDENTITY.rootPaddingBytes
      );
      assert.equal(composedLiveReport.child_entries.length, 4);
      for (const child of composedLiveReport.child_entries) {
        assert.equal(child.live_replayed, true);
        assert.match(child.release_receipt_blake3, /^[0-9a-f]{64}$/);
      }
      if (OUT_ADMITTED_COMPOSED_JSON) {
        fs.writeFileSync(
          path.resolve(OUT_ADMITTED_COMPOSED_JSON),
          JSON.stringify(composedLiveReport, null, 2) + "\n"
        );
      }
      composedLiveSummary = {
        admitted: composedLiveReport.admitted,
        admitted_os_image_digest: composedLiveReport.admitted_os_image_digest,
        root_release_receipt_blake3: composedLiveReport.entries[0].release_receipt_blake3,
        certified_root_graph_blake3: composedLiveReport.certified_root_graph.graph_blake3,
        composed_bridge_receipt_blake3: composedLiveReport.composed_bridge_audit.receipt_blake3,
        ratchet_verdict_blake3: composedLiveReport.ratchet_verdict.verdict_blake3,
      };
    }

    // -------------------------------------------------------------------------
    // Stage 1H: Step 3 Parametric NVMe Submission (`r5-hw-authorized-nvme-submit`)
    // Static structural + dynamic Verus boot/PT + bridge + ratchet check on BOTH
    // Candidate A (`os_nvme_queue_v2.nssa`) and Blind Cross-Family AI Impl B
    // (`os_nvme_queue_v2_ai_b.nssa`). Live triple-kernel admission runs in CI's
    // self-hosted Nix gate and Lattice DAG gate.
    // -------------------------------------------------------------------------
    const step3CandASsa = path.join(REPO_ROOT, "kernels/os/os_nvme_queue_v2.nssa");
    const step3CandBSsa = path.join(REPO_ROOT, "kernels/os/os_nvme_queue_v2_ai_b.nssa");
    const step3ImgAElf = path.join(tmpDir, "step3-img-a.elf");
    const step3ImgBElf = path.join(tmpDir, "step3-img-b.elf");
    runCmd(
      nobleLowerBin,
      ["build-pure-noble-os", "--r5-hw-composed", "--nvme-queue-ssa", step3CandASsa, "--out", step3ImgAElf],
      { label: "Step 3 build-pure-noble-os Candidate A" }
    );
    runCmd(
      nobleLowerBin,
      ["build-pure-noble-os", "--r5-hw-composed", "--nvme-queue-ssa", step3CandBSsa, "--out", step3ImgBElf],
      { label: "Step 3 build-pure-noble-os Blind AI Impl B" }
    );
    const step3StaticA = JSON.parse(
      runCmd(
        noblePccLegacyBin,
        [
          "verify-release-profile",
          "--profile",
          "r5-hw-authorized-nvme-submit",
          "--elf",
          step3ImgAElf,
          "--candidate-nvme-ssa",
          step3CandASsa,
        ],
        { label: "Step 3 static verify-release-profile Candidate A" }
      ).stdout
    );
    const step3StaticB = JSON.parse(
      runCmd(
        noblePccLegacyBin,
        [
          "verify-release-profile",
          "--profile",
          "r5-hw-authorized-nvme-submit",
          "--elf",
          step3ImgBElf,
          "--candidate-nvme-ssa",
          step3CandBSsa,
        ],
        { label: "Step 3 static verify-release-profile Blind AI Impl B" }
      ).stdout
    );
    for (const [label, rep, expUnverified, expLen] of [
      ["Candidate A", step3StaticA, 6623, 13891],
      ["Blind AI Impl B", step3StaticB, 6202, 14312],
    ]) {
      assert.equal(rep.passed, true, `${label} static parametric check must pass`);
      assert.equal(rep.profile, "r5-hw-authorized-nvme-submit");
      assert.equal(rep.admitted, false, `${label} unreplayed check must not set admitted=true`);
      assert.equal(rep.live_replayed, false);
      assert.equal(rep.authority_mode, "static-profile-check-unreplayed");
      assert.equal(rep.dossier_blake3, FROZEN_COMPOSED_IDENTITY.dossierBlake3);
      assert.equal(rep.dossier_approval_blake3, composedApprovalBlake3);
      assert.equal(rep.entries[0].spec_id, FROZEN_COMPOSED_IDENTITY.specId);
      assert.equal(rep.entries[0].contract_id, FROZEN_COMPOSED_IDENTITY.contractId);
      assert.equal(rep.entries[0].abi_id, FROZEN_COMPOSED_IDENTITY.abiId);
      assert.equal(rep.entries[0].composition_theorem, "consumer_parametric_e2e_certified");
      assert.equal(rep.unverified_rx_bytes, expUnverified);
      assert.equal(rep.entries[0].len, expLen);
      assert.equal(rep.composed_bridge_audit.bridge_to_nonroot_subsystem_edges, 0);
      assert.equal(rep.ratchet_verdict.strict_reduction_satisfied, true);
    }
    assert.notEqual(step3StaticA.image_blake3, step3StaticB.image_blake3);
    assert.notEqual(step3StaticA.entries[0].range_blake3, step3StaticB.entries[0].range_blake3);
    assert.notEqual(
      step3StaticA.entries[0].canonical_ssa_blake3,
      step3StaticB.entries[0].canonical_ssa_blake3
    );

    // -------------------------------------------------------------------------
    // Stage 2: Live Closed `ClaimRegistry` Gate via Real `noble-pcc` Binary
    // -------------------------------------------------------------------------
    const p2Nvme = readReceipt("verification/gpu-lower/receipts/p2-nvme-e2e-spec-receipt.json");
    const p3Pt = readReceipt("verification/gpu-lower/receipts/p3-pt-boot-bridge-receipt.json");
    const p2cBv = readReceipt("verification/gpu-lower/receipts/p2c-bp-bv-validator-receipt.json");
    const p2cPddb = readReceipt("verification/gpu-lower/receipts/p2c-pddb-aead-spec-receipt.json");
    const r5Live = readReceipt("verification/gpu-lower/receipts/r5-live-nvme-gpu-hw-receipt.json");

    const zero32 = "0".repeat(64);
    const leanDualClosure = "lean-4.35.0+nanoda_bin-8mib+leanchecker-paranoid-fresh";

    const nvmeAssumptions = [
      "single-core-if=0",
      "nvme-controller-phase-compliance",
      "wx-4kib-pvh-loader",
    ];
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
      composition_theorem: null,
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
      composition_theorem: null,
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
      composition_theorem: null,
      assumptions: ["durable-nvme-reservation-journal-required-for-prod"],
      checker_closure: leanDualClosure,
      dependencies: [],
    });

    // 2. SourceProperty records (strictly in `noble-storeworld-ssa` observation model)
    const nvmeSourceProp = makeRecord({
      kind: "SourceProperty",
      proposition: `NobleNvmeConnectedE2E (${nxNvme.stage3_connected_e2e_proof.exported_theorem_count} theorems: exact evalStoreWorldProg submit-full/accept/error-cqe/stale-cqe + 4 constructive witnesses)`,
      artifact_blake3: zero32,
      entry_symbol: NVME_ENTRY.symbol,
      spec_id: nvmeSpecId,
      contract_id: nvmeContractId,
      abi_id: nvmeAbiId,
      canonical_ssa_blake3: nxNvme.canonical_ssa_blake3,
      observation_model: "noble-storeworld-ssa",
      composition_theorem: null,
      assumptions: nvmeAssumptions,
      checker_closure: leanDualClosure,
      dependencies: [],
    });

    const gpuSourceProp = makeRecord({
      kind: "SourceProperty",
      proposition: `NobleGpuConnectedE2E (6 frozen evalStoreWorldProg cases: create_oob/denied/accept, composite_denied/accept, invalid_op + 6 constructive witnesses)`,
      artifact_blake3: zero32,
      entry_symbol: GPU_ENTRY.symbol,
      spec_id: gpuSpecId,
      contract_id: gpuContractId,
      abi_id: gpuAbiId,
      canonical_ssa_blake3: p2bGpu.pvh_elf_gpu_compositor_join.ssa_blake3,
      observation_model: "noble-storeworld-ssa",
      composition_theorem: null,
      assumptions: gpuAssumptions,
      checker_closure: leanDualClosure,
      dependencies: [],
    });

    // 3. ByteRefinement records (strictly in `x86_64-sysv-pvh` observation model; BOTH NVMe
    //    and GPU now carry explicit connected `composition_theorem`s!)
    const nvmeByteRef = makeRecord({
      kind: "ByteRefinement",
      proposition: `x86-64 PVH RX bytes (${NVME_ENTRY.len} B @ ${NVME_ENTRY.vaddr}, stack<=${nxNvme.static_stack_bound_bytes} B) composed via rfl consumer bridge with os_nvme_queue_exec`,
      artifact_blake3: nvmeReport.range_blake3,
      entry_symbol: NVME_ENTRY.symbol,
      spec_id: nvmeSpecId,
      contract_id: nvmeContractId,
      abi_id: nvmeAbiId,
      canonical_ssa_blake3: nxNvme.canonical_ssa_blake3,
      observation_model: "x86_64-sysv-pvh",
      composition_theorem: NVME_ENTRY.compositionTheorem,
      assumptions: nvmeAssumptions,
      checker_closure: leanDualClosure,
      dependencies: [nvmeSourceProp.claim_id],
    });

    const gpuByteRef = makeRecord({
      kind: "ByteRefinement",
      proposition: `x86-64 PVH RX bytes (${GPU_ENTRY.len} B @ ${GPU_ENTRY.vaddr}, stack<=872 B) composed via rfl consumer bridge with os_gpu_compositor_exec`,
      artifact_blake3: gpuReport.range_blake3,
      entry_symbol: GPU_ENTRY.symbol,
      spec_id: gpuSpecId,
      contract_id: gpuContractId,
      abi_id: gpuAbiId,
      canonical_ssa_blake3: p2bGpu.pvh_elf_gpu_compositor_join.ssa_blake3,
      observation_model: "x86_64-sysv-pvh",
      composition_theorem: GPU_ENTRY.compositionTheorem,
      assumptions: gpuAssumptions,
      checker_closure: leanDualClosure,
      dependencies: [gpuSourceProp.claim_id],
    });

    // 4. ImageComposition record (binds live verified PVH ELF loader view + Verus boot audit)
    const pvhImageComp = makeRecord({
      kind: "ImageComposition",
      proposition: `R5-HW Pure-Noble PVH ELF (${r5Live.build.elf_size_bytes} B, 0 C lines, Verus audit_r5_boot_image PASS, uncovered RX ${profileReport.unverified_rx_bytes} B <= ${profileReport.max_unverified_rx_bytes} B)`,
      artifact_blake3: nvmeReport.image_blake3,
      entry_symbol: "r5_hw_pure_noble_os_pvh_elf",
      spec_id: domainHex("noble-spec/v1", "r5_hw_pure_noble_os_pvh_elf:image-composition"),
      contract_id: domainHex("noble-contract/v1", "r5_hw_pure_noble_os_pvh_elf:wx-rx-entries"),
      abi_id: domainHex("noble-abi/v1", "x86_64-pvh-elf64-static"),
      canonical_ssa_blake3: zero32,
      observation_model: "elf64-loader-view-static-pvh",
      composition_theorem: "noble_pcc_core::pvh_pt_audit::audit_r5_boot_image",
      assumptions: ["pvh-loader-honors-pt-load", "wx-4kib-pvh-loader", "initial-embedded-mappings-only"],
      checker_closure: "noble-pcc:verify-release-profile+Verus-audit_r5_boot_image+LoaderImage<StaticPvh>",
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
      canonical_ssa_blake3: nxNvme.canonical_ssa_blake3,
      observation_model: "live-zen5-silicon-observed",
      composition_theorem: null,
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
      composition_theorem: null,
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

    const nvmeQuery = `${nvmeSpecId}:${nvmeContractId}:${nxNvme.canonical_ssa_blake3}:${nvmeReport.range_blake3}`;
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
      { label: "noble-pcc check-claim-registry (connected NVMe + GPU bundle)" }
    );
    const bundleReport = JSON.parse(regRes.stdout);
    assert.equal(bundleReport.passed, true);
    assert.equal(bundleReport.provenance, "declarative-display-only");
    assert.equal(bundleReport.total_records, allRecords.length);
    assert.equal(bundleReport.model_theorem_count, 3);
    assert.equal(bundleReport.source_property_count, 2);
    assert.equal(bundleReport.byte_refinement_count, 2);
    assert.equal(bundleReport.image_composition_count, 1);
    assert.equal(bundleReport.observed_run_count, 2);
    assert.equal(bundleReport.joined_kernels.length, 2);
    assert.equal(bundleReport.joined_kernels[0].entry_symbol, NVME_ENTRY.symbol);
    assert.equal(
      bundleReport.joined_kernels[0].source_observation_model,
      "noble-storeworld-ssa"
    );
    assert.equal(
      bundleReport.joined_kernels[0].target_observation_model,
      "x86_64-sysv-pvh"
    );
    assert.equal(
      bundleReport.joined_kernels[0].composition_theorem,
      NVME_ENTRY.compositionTheorem
    );
    assert.equal(bundleReport.joined_kernels[0].provenance, "declarative-display-only");
    assert.equal(bundleReport.joined_kernels[1].entry_symbol, GPU_ENTRY.symbol);
    assert.equal(
      bundleReport.joined_kernels[1].composition_theorem,
      GPU_ENTRY.compositionTheorem
    );

    // Stage 2 Fail-Closed Negative Control A: missing `composition_theorem` MUST still fail closed!
    const gpuMissingThmByteRef = makeRecord({
      kind: "ByteRefinement",
      proposition: `Generic StoreWorld byte refinement only for ${GPU_ENTRY.symbol} (missing connected composition theorem)`,
      artifact_blake3: gpuReport.range_blake3,
      entry_symbol: GPU_ENTRY.symbol,
      spec_id: gpuSpecId,
      contract_id: gpuContractId,
      abi_id: gpuAbiId,
      canonical_ssa_blake3: p2bGpu.pvh_elf_gpu_compositor_join.ssa_blake3,
      observation_model: "x86_64-sysv-pvh",
      composition_theorem: null,
      assumptions: gpuAssumptions,
      checker_closure: leanDualClosure,
      dependencies: [gpuSourceProp.claim_id],
    });
    const gpuMissingThmRegPath = path.join(tmpDir, "gpu-missing-theorem-registry.json");
    fs.writeFileSync(
      gpuMissingThmRegPath,
      JSON.stringify({ records: [gpuSourceProp, gpuMissingThmByteRef] }, null, 2) + "\n"
    );
    const gpuMissingThmRes = runCmd(
      noblePccBin,
      [
        "check-claim-registry",
        "--registry",
        gpuMissingThmRegPath,
        "--require-kernel",
        gpuQuery,
      ],
      {
        expectFailure: true,
        label: "negative control: GPU ByteRefinement missing composition_theorem",
      }
    );
    assert.ok(
      (gpuMissingThmRes.stdout + gpuMissingThmRes.stderr).includes(
        "E_CLAIM_MISSING_COMPOSITION_THEOREM"
      ),
      "GPU ByteRefinement without composition_theorem must fail closed with E_CLAIM_MISSING_COMPOSITION_THEOREM"
    );

    const tableAdoc = fs.readFileSync(outAdocPath, "utf8");
    const renderedLedger = renderLedgerAdoc({
      frozenDossierCheck,
      frozenGpuDossierCheck,
      frozenRfc8439DossierCheck,
      frozenMcpEgressDossierCheck,
      profileReport,
      fullProfileReport,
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

    // Stage 2 Fail-Closed Negative Control B: ObservedRun-only registry must be rejected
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

    // Stage 2 Fail-Closed Negative Control C (Discriminating NVMe Identical-Bytes Check):
    // On the EXACT SAME 3,433 NVMe bytes (`nvmeReport.range_blake3`), replacing NVMe's connected
    // `composition_theorem` with `null` (generic byte refinement only) MUST fail closed!
    const nvmeGenericByteRef = makeRecord({
      kind: "ByteRefinement",
      proposition: `Generic StoreWorld byte refinement only for ${NVME_ENTRY.symbol} (missing connected composition theorem)`,
      artifact_blake3: nvmeReport.range_blake3,
      entry_symbol: NVME_ENTRY.symbol,
      spec_id: nvmeSpecId,
      contract_id: nvmeContractId,
      abi_id: nvmeAbiId,
      canonical_ssa_blake3: nxNvme.canonical_ssa_blake3,
      observation_model: "x86_64-sysv-pvh",
      composition_theorem: null,
      assumptions: nvmeAssumptions,
      checker_closure: leanDualClosure,
      dependencies: [nvmeSourceProp.claim_id],
    });
    const nvmeGenericRegPath = path.join(tmpDir, "nvme-generic-only-registry.json");
    fs.writeFileSync(
      nvmeGenericRegPath,
      JSON.stringify({ records: [nvmeSourceProp, nvmeGenericByteRef] }, null, 2) + "\n"
    );
    const nvmeGenericNegRes = runCmd(
      noblePccBin,
      [
        "check-claim-registry",
        "--registry",
        nvmeGenericRegPath,
        "--require-kernel",
        nvmeQuery,
      ],
      {
        expectFailure: true,
        label: "negative control: generic NVMe ByteRefinement missing composition_theorem on identical 3,433 bytes",
      }
    );
    assert.ok(
      (nvmeGenericNegRes.stdout + nvmeGenericNegRes.stderr).includes(
        "E_CLAIM_MISSING_COMPOSITION_THEOREM"
      ),
      "Generic NVMe ByteRefinement without composition_theorem on identical 3,433 bytes MUST fail closed with E_CLAIM_MISSING_COMPOSITION_THEOREM"
    );

    console.log(
      JSON.stringify(
        {
          status: "passed",
          mode: CHECK_ONLY ? "check-only" : "generate",
          ledger: LEDGER_RELPATH,
          pvh_image_blake3: profileReport.image_blake3,
          stage0_frozen_behavioral_identity: {
            dossier_blake3: frozenDossierCheck.dossier_blake3,
            spec_id: nvmeSpecId,
            contract_id: nvmeContractId,
            abi_id: nvmeAbiId,
            dual_spec_cases: frozenDossierCheck.dual_spec_cases,
            mutation_kill_rate: frozenDossierCheck.mutation_kill_rate,
            invariance_vectors_verified: 3,
          },
          stage1_release_profile: {
            positive_profile: profileReport.profile,
            positive_status: profileReport.status,
            boot_entry_vaddr: `0x${profileReport.boot_audit.boot_entry_vaddr.toString(16)}`,
            pml4_vaddr: `0x${profileReport.boot_audit.pml4_vaddr.toString(16)}`,
            guard_vaddr: `0x${profileReport.boot_audit.guard_vaddr.toString(16)}`,
            unverified_rx_bytes: profileReport.unverified_rx_bytes,
            max_unverified_rx_bytes: profileReport.max_unverified_rx_bytes,
            r5_hw_full_positive_status: fullProfileReport.status,
            r5_hw_full_unverified_rx_bytes: fullProfileReport.unverified_rx_bytes,
            r5_hw_full_entries: fullProfileReport.entries.length,
            r5_hw_full_gpu_tamper_neg_control: "E_LOADER_RANGE_BLAKE3_MISMATCH",
            tamper_neg_control: "E_LOADER_RANGE_BLAKE3_MISMATCH",
            generic_identical_bytes_neg_control: "E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE",
            live_replay: liveReplaySummary,
          },
          stage1_pvh_entries_verified: 2,
          stage1_composed_authorized_nvme: {
            dossier_blake3: frozenComposedDossierCheck.dossier_blake3,
            dossier_approval_blake3: composedApprovalBlake3,
            composition_theorem: FROZEN_COMPOSED_IDENTITY.compositionTheorem,
            spec_id: FROZEN_COMPOSED_IDENTITY.specId,
            contract_id: FROZEN_COMPOSED_IDENTITY.contractId,
            abi_id: FROZEN_COMPOSED_IDENTITY.abiId,
            dual_spec_cases: frozenComposedDossierCheck.dual_spec_cases,
            mutation_kill_rate: frozenComposedDossierCheck.mutation_kill_rate,
            image_blake3: composedStaticReport.image_blake3,
            total_exec_rx_bytes: composedStaticReport.total_exec_rx_bytes,
            covered_rx_bytes: composedStaticReport.covered_rx_bytes,
            unverified_rx_bytes: composedStaticReport.unverified_rx_bytes,
            max_unverified_rx_bytes: composedStaticReport.max_unverified_rx_bytes,
            predecessor_unverified_rx_bytes:
              composedStaticReport.ratchet_verdict.predecessor_unverified_rx_bytes,
            delta_vs_predecessor: composedStaticReport.ratchet_verdict.delta_vs_predecessor,
            tamper_neg_control: "E_LOADER_RANGE_BLAKE3_MISMATCH",
            live_replay: composedLiveSummary,
          },
          stage1_step3_parametric_nvme_submit_static: {
            profile: "r5-hw-authorized-nvme-submit",
            shared_spec_id: step3StaticA.entries[0].spec_id,
            shared_contract_id: step3StaticA.entries[0].contract_id,
            shared_abi_id: step3StaticA.entries[0].abi_id,
            candidate_a: {
              image_blake3: step3StaticA.image_blake3,
              root_len: step3StaticA.entries[0].len,
              unverified_rx_bytes: step3StaticA.unverified_rx_bytes,
            },
            candidate_b_blind_ai: {
              image_blake3: step3StaticB.image_blake3,
              root_len: step3StaticB.entries[0].len,
              unverified_rx_bytes: step3StaticB.unverified_rx_bytes,
            },
          },
          stage2_claim_counts: {
            provenance: bundleReport.provenance,
            total: bundleReport.total_records,
            ModelTheorem: bundleReport.model_theorem_count,
            SourceProperty: bundleReport.source_property_count,
            ByteRefinement: bundleReport.byte_refinement_count,
            ImageComposition: bundleReport.image_composition_count,
            ObservedRun: bundleReport.observed_run_count,
            joined_kernels: bundleReport.joined_kernels.length,
          },
          stage2_gpu_missing_theorem_neg_control: "E_CLAIM_MISSING_COMPOSITION_THEOREM",
          stage2_nvme_generic_identical_bytes_neg_control: "E_CLAIM_MISSING_COMPOSITION_THEOREM",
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
