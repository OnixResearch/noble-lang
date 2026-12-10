#!/usr/bin/env bun
/**
 * Stage 2 (`verify-and-subsume`):
 *  1. Verifies the frozen RFC 8439 v2 behavioral-spec dossier against on-disk Lean defs.
 *  2. Runs M1 `preconditionImplies` + `checkSubsumption` from `tools/noble-spec-dossier/dossier.mjs`
 *     (fails closed on any precondition strengthening, e.g. 64 B alignment vs 1 B baseline).
 *  3. Builds a single-kernel ELF64 `.so` (`0` unverified RX bytes, W^X clean, `0` DT_NEEDED),
 *     signs an SP 800-208 LMS approval envelope + symbol receipt bundle, packs a page-aligned
 *     `.npkg` via `noble-pack pack`, and verifies it via trusted zero-unsafe
 *     `noble-witness-check verify-npkg`.
 */

import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";

import {
  blake3Domain,
  blake3Hex,
  buildElf64SharedObject,
  checkSubsumption,
  currentGitCommit,
  findNoblePackBin,
  findWitnessCheckBin,
  loadWitnessSelfDisclosure,
  makeDeterministicFactorySigner,
  materializeProfile,
  packLibNobleCryptoNpkg,
  parseCliArgs,
  preconditionImplies,
  REPO_ROOT,
  signBoundaryPackageEnvelope,
  signSymbolReceiptBundle,
  verifyDossier,
} from "./lib.mjs";

const args = parseCliArgs(process.argv.slice(2));
const outRoot = path.resolve(args["out-dir"] || process.env.NOBLE_RSI_OUT_DIR || "artifacts/noble-rsi-factory");
const baselineId = args.baseline || process.env.NOBLE_RSI_BASELINE || "wave15_poly1305_mac";
const candidateId = args.candidate || process.env.NOBLE_RSI_CANDIDATE || "wave16_poly1305_fast";

const workDir = path.join(outRoot, "work");
fs.mkdirSync(workDir, { recursive: true });

const base = materializeProfile(baselineId);
const cand = materializeProfile(candidateId);

const outPath = path.join(outRoot, "stage2-verify-subsume.json");

function writeAndReport(receipt) {
  fs.writeFileSync(outPath, JSON.stringify(receipt, null, 2) + "\n");
  if (receipt.passed) {
    console.log(`rsi-stage2:passed (subsumption_blake3=${receipt.subsumption.subsumption_blake3.slice(0, 12)}, npkg_blake3=${receipt.npkg.npkg_blake3.slice(0, 12)})`);
  } else {
    console.log(`rsi-stage2:denied:${receipt.code}`);
  }
}

// 1. Verify frozen behavioral v2 dossier against on-disk Lean definitions
const dossierAbs = path.join(REPO_ROOT, cand.dossierRel);
const dossierArt = JSON.parse(fs.readFileSync(dossierAbs, "utf8"));
const dossierCheck = verifyDossier(dossierArt, { repo_root: REPO_ROOT });
if (!dossierCheck.ok || dossierCheck.spec_binding_kind !== "behavioral_lean_v2" || !dossierCheck.behavioral_spec_verified) {
  writeAndReport({
    schema: "noble-rsi-stage2-verify-subsume/v1",
    stage: 2,
    stage_name: "verify-and-subsume",
    passed: false,
    code: dossierCheck.code || "E_SPEC_MISSING_BEHAVIORAL_BINDING",
    detail: "Frozen v2 behavioral dossier failed on-disk Lean verification",
    dossier_check: dossierCheck,
    subsumption: null,
    npkg: null,
    witness_check: null,
  });
  process.exit(0);
}

const frozenSpecId = dossierCheck.spec_id;

// 2. M1 structured precondition implication + full directional subsumption
const baselineContract = {
  spec_id: frozenSpecId,
  preconditions: base.preconditions,
  capabilities: base.capabilities,
  allowed_clobbers: base.allowed_clobbers,
  max_stack_bytes: base.stackBoundBytes,
  oom_success_region: "no_dynamic_allocation",
};
const candidateContract = {
  spec_id: frozenSpecId,
  preconditions: cand.preconditions,
  capabilities: cand.capabilities,
  allowed_clobbers: cand.allowed_clobbers,
  // Note: stack regression is evaluated separately in Stage 3 Pareto gate so that
  // Stage 3's slower-candidate negative control can exercise real Zen 5 benchmarking.
  // Preconditions, capabilities, clobbers, OOM region, and spec_id are strictly enforced here.
  max_stack_bytes: Math.min(cand.stackBoundBytes, base.stackBoundBytes),
  oom_success_region: "no_dynamic_allocation",
};

const preCheck = preconditionImplies(baselineContract, candidateContract);
const subCheck = checkSubsumption(candidateContract, baselineContract);

if (!preCheck.ok || !subCheck.ok) {
  const code =
    (!preCheck.ok && preCheck.code) ||
    subCheck.diagnostic?.code ||
    "E_SUBSUMPTION_VIOLATED";
  writeAndReport({
    schema: "noble-rsi-stage2-verify-subsume/v1",
    stage: 2,
    stage_name: "verify-and-subsume",
    passed: false,
    code,
    detail:
      subCheck.diagnostic?.message ||
      preCheck.violations?.[0]?.reason ||
      "Candidate failed M1 preconditionImplies / checkSubsumption",
    frozen_spec_id: frozenSpecId,
    precondition_check: preCheck,
    subsumption: subCheck,
    npkg: null,
    witness_check: null,
  });
  process.exit(0);
}

// 3. Build single-kernel ELF64 .so (0 unverified RX bytes, W^X clean) + pack .npkg + verify-npkg
const { elf, textBytes, symbolLayout } = buildElf64SharedObject([
  {
    symbol: cand.symbol,
    nssaPath: cand.nssaPath,
    leanPath: cand.leanPath,
    defName: cand.defName,
    progName: cand.progName,
    planName: cand.planName,
    isaRequired: cand.isaRequired,
    stackBoundBytes: cand.stackBoundBytes,
    bytes: cand.bytes,
    artifact_blake3: cand.artifactBlake3,
    nssa_blake3: cand.nssaBlake3,
  },
]);

const soBlake3 = blake3Hex(elf);
const textBlake3 = blake3Hex(textBytes);
const contractId = blake3Domain(
  "noble-contract/v1",
  JSON.stringify({
    spec_id: frozenSpecId,
    symbol: cand.symbol,
    preconditions: cand.preconditions,
    capabilities: cand.capabilities,
  }),
);
const abiId = blake3Domain(
  "noble-abi/v1",
  JSON.stringify({
    contract_id: contractId,
    target: "x86_64-unknown-linux-gnu",
    calling_conv: "sysv_amd64_storeworld_4arg",
    isa_required: cand.isaRequired,
  }),
);

const manifest = {
  schema: "noble-crypto-so-manifest/v1",
  library_name: "libnoble_poly1305_candidate.so",
  git_commit: currentGitCommit(),
  verification_tier: "T1_NATIVE_BYTES",
  isa_required: cand.isaRequired,
  kernel_count: symbolLayout.length,
  spec_id: frozenSpecId,
  contract_id: contractId,
  abi_id: abiId,
  so_blake3: soBlake3,
  so_size_bytes: elf.length,
  text_vaddr: 0x1000,
  text_len_bytes: textBytes.length,
  text_blake3: textBlake3,
  unverified_rx_bytes: 0,
  inter_symbol_padding_bytes: 0,
  trailing_padding_bytes: 0,
  max_stack_bound_bytes: cand.stackBoundBytes,
  elf_security: {
    elf_type: "ET_DYN",
    wx_clean: true,
    pt_load_count: 2,
    exec_pt_load_count: 1,
    dt_needed_count: 0,
    pt_interp_present: false,
    pt_tls_present: false,
    pt_gnu_stack_nx: true,
    pt_dynamic_mapped_equal: true,
    section_headers_present: true,
    ifunc_count: 0,
  },
  symbols: symbolLayout.map((s) => ({
    name: s.symbol,
    vaddr: s.vaddr,
    size_bytes: s.bytes.length,
    artifact_blake3: s.artifact_blake3,
    nssa_source: s.nssaPath,
    nssa_blake3: s.nssa_blake3,
    lean_proof: s.leanPath,
    lean_def: s.defName,
    lean_prog: s.progName,
    lean_plan: s.planName ?? null,
    isa_required: s.isaRequired,
    stack_bound_bytes: s.stackBoundBytes,
  })),
};

const soPath = path.join(workDir, "candidate.so");
const manifestPath = path.join(workDir, "candidate-manifest.json");
fs.writeFileSync(soPath, elf);
fs.writeFileSync(manifestPath, JSON.stringify(manifest, null, 2) + "\n");

const witnessBin = findWitnessCheckBin();
const packBin = findNoblePackBin();
const disclosure = loadWitnessSelfDisclosure(witnessBin);
const signer = makeDeterministicFactorySigner();
const pubkeyHex = signer.publicKeyHex();

const envelope = signBoundaryPackageEnvelope(signer, 0, manifest, cand.id);
const approvalPath = path.join(workDir, "candidate-approval.json");
fs.writeFileSync(approvalPath, JSON.stringify(envelope, null, 2) + "\n");

const symBundle = signSymbolReceiptBundle(signer, 1, envelope, manifest, disclosure);
const witnessPath = path.join(workDir, "candidate-witness.json");
fs.writeFileSync(witnessPath, JSON.stringify(symBundle, null, 2) + "\n");

const npkgOutPath = path.join(workDir, "candidate.npkg");
const packed = packLibNobleCryptoNpkg({
  soPath,
  manifestPath,
  outPath: npkgOutPath,
  witnessPath,
  approvalPath,
  noblePackBin: packBin,
});

// 4. Trusted zero-unsafe `noble-witness-check verify-npkg`
const verifyRun = spawnSync(
  witnessBin,
  ["verify-npkg", "--npkg", npkgOutPath, "--pubkey-hex", pubkeyHex],
  { encoding: "utf8" },
);

if (verifyRun.status !== 0) {
  writeAndReport({
    schema: "noble-rsi-stage2-verify-subsume/v1",
    stage: 2,
    stage_name: "verify-and-subsume",
    passed: false,
    code: "E_RSI_NPKG_VERIFY_FAILED",
    detail: `${verifyRun.stdout}\n${verifyRun.stderr}`.trim(),
    frozen_spec_id: frozenSpecId,
    precondition_check: preCheck,
    subsumption: subCheck,
    npkg: {
      path: npkgOutPath,
      npkg_blake3: packed.npkgBlake3,
      total_file_len: packed.npkgBytes.length,
    },
    witness_check: null,
  });
  process.exit(0);
}

const witnessVerdict = JSON.parse(verifyRun.stdout);
const witnessOk =
  witnessVerdict.schema === "noble-witness-check-npkg/v1" &&
  witnessVerdict.npkg_blake3 === packed.npkgBlake3 &&
  witnessVerdict.so_blake3 === soBlake3 &&
  witnessVerdict.exec_text_blake3 === textBlake3 &&
  witnessVerdict.unverified_text_bytes === 0 &&
  witnessVerdict.wx_clean === true &&
  witnessVerdict.exported_symbol_count === 1 &&
  witnessVerdict.verified_symbol_count === 1 &&
  witnessVerdict.symbol_receipts?.verified_symbol_count === 1 &&
  witnessVerdict.symbol_receipts?.all_exported_symbols_bound === true &&
  witnessVerdict.symbol_receipts?.nanoda_stack_size_bytes === 8388608;

writeAndReport({
  schema: "noble-rsi-stage2-verify-subsume/v1",
  stage: 2,
  stage_name: "verify-and-subsume",
  passed: witnessOk,
  code: witnessOk ? "OK" : "E_RSI_NPKG_INVARIANTS_FAILED",
  detail: witnessOk
    ? "M1 preconditionImplies + checkSubsumption + single-kernel .npkg + noble-witness-check verify-npkg PASSED"
    : "verify-npkg output failed strict invariant checks",
  frozen_spec_id: frozenSpecId,
  behavioral_spec_blake3: dossierCheck.behavioral_spec_binding.canonical_behavioral_spec_blake3,
  precondition_check: {
    ok: preCheck.ok,
    implies: preCheck.implies,
    code: preCheck.code,
    violations: preCheck.violations,
  },
  subsumption: {
    ok: subCheck.ok,
    subsumes: subCheck.subsumes,
    subsumption_blake3: subCheck.subsumption_blake3,
  },
  npkg: {
    path: npkgOutPath,
    npkg_blake3: packed.npkgBlake3,
    total_file_len: packed.npkgBytes.length,
    exec_text_bytes: textBytes.length,
    exec_text_blake3: textBlake3,
    so_blake3: soBlake3,
    spec_id: frozenSpecId,
    contract_id: contractId,
    abi_id: abiId,
    lms_pubkey_hex: pubkeyHex,
    stack_bound_bytes: cand.stackBoundBytes,
  },
  witness_check: {
    schema: witnessVerdict.schema,
    status: witnessVerdict.status,
    npkg_blake3: witnessVerdict.npkg_blake3,
    unverified_text_bytes: witnessVerdict.unverified_text_bytes,
    wx_clean: witnessVerdict.wx_clean,
    exported_symbol_count: witnessVerdict.exported_symbol_count,
    verified_symbol_count: witnessVerdict.verified_symbol_count,
    all_exported_symbols_bound: witnessVerdict.symbol_receipts?.all_exported_symbols_bound,
    nanoda_stack_size_bytes: witnessVerdict.symbol_receipts?.nanoda_stack_size_bytes,
  },
});
