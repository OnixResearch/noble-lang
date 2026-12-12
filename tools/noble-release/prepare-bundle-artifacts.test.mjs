// Focused, test-only evidence transport checks. These fixtures are deliberately NOT proof
// evidence and must never be packed, admitted or published. They exist to exercise the
// fail-closed validator for missing, partial and mismatched evidence.
import { afterEach, test } from "bun:test";
import assert from "node:assert/strict";

import { chmodSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";

import {
  AUTHENTICATED_UNREPLAYED_STATUS,
  STATEMENT_CHECKED_UNADMITTED_STATUS,
  assertAuthenticatedUnreplayedVerdict,
  assertOptionBStatementReplayedVerdict,
  assertStatementCheckedUnadmittedVerdict,
  assertTransportOnlyInstallVerdict,
  buildBoundaryPackageEnvelopeV2,
  buildSpecPinsManifest,
  computeSymbolReceiptBundleDigest,
  computeV2ReceiptDigest,
  loadTransportEvidence,
  validateSymbolReceiptEvidence,
} from "../noble-crypto-so/evidence-transport.mjs";
import { blake3Hex, buildLibNobleCrypto, verifySoMatchesLeanProofs } from "../noble-crypto-so/build-so.mjs";

const temporaryRoots = [];
afterEach(() => {
  for (const root of temporaryRoots.splice(0)) rmSync(root, { recursive: true, force: true });
});

const HEX_A = "a".repeat(64);
const HEX_B = "b".repeat(64);
const HEX_C = "c".repeat(64);

test("matching all crypto RX bytes establishes coverage without proof admission", () => {
  const out = mkdtempSync(path.join(tmpdir(), "noble-coverage-"));
  temporaryRoots.push(out);
  const { elf, manifest, textBytes } = buildLibNobleCrypto(out, { emitNpkg: false });
  const spans = verifySoMatchesLeanProofs(elf, manifest);
  assert.equal(spans.matched_symbols, 14);
  assert.equal(spans.matched_rx_bytes, textBytes.length);
  assert.equal(manifest.uncovered_rx_bytes, 0);
  assert.equal(manifest.semantic_admission, false);
  assert.equal(manifest.verification_tier, "AUTHENTICATED_BYTES");
  assert.equal(Object.hasOwn(manifest, "unverified_rx_bytes"), false);
  assert.equal(Object.hasOwn(spans, "verified_symbols"), false);
});

function ndjsonFor(theoremName) {
  return Buffer.from(
    [
      JSON.stringify({ in: 1, str: { pre: 0, str: "Demo" } }),
      JSON.stringify({ in: 2, str: { pre: 1, str: theoremName } }),
      JSON.stringify({ ie: 1, const: { name: 2, us: [] } }),
      JSON.stringify({ thm: { name: 2, type: 1 } }),
      "",
    ].join("\n"),
  );
}

function fixture({ twoSymbols = true } = {}) {
  const root = mkdtempSync(path.join(tmpdir(), "noble-evidence-test-"));
  temporaryRoots.push(root);
  const exportsDir = path.join(root, "exports");
  mkdirSync(exportsDir);

  const symbols = [
    { name: "noble_alpha", vaddr: 0x1000, size_bytes: 4, artifact_blake3: HEX_A, nssa_blake3: blake3Hex(Buffer.from("@pre true\n")), stack_bound_bytes: 8 },
  ];
  if (twoSymbols) {
    symbols.push({ name: "noble_beta", vaddr: 0x1004, size_bytes: 3, artifact_blake3: HEX_B, nssa_blake3: HEX_C });
  }
  const manifest = {
    spec_id: "7".repeat(64),
    abi_id: HEX_A,
    contract_id: HEX_B,
    so_blake3: HEX_C,
    text_vaddr: 0x1000,
    symbols,
  };

  const entries = [];
  for (const sym of symbols.slice(0, 1)) {
    const ndjson = ndjsonFor("Thm");
    const rel = `${sym.name}.ndjson`;
    writeFileSync(path.join(exportsDir, rel), ndjson);
    const exportBlake3 = blake3Hex(ndjson);
    const claimId = "d".repeat(64);
    const receipt = {
      schema: "noble-pcc-release-receipt/v2",
      subject_kind: "store_world",
      trust_model: "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid",
      verification_depth: "compilation_verified",
      statement_authority: "consumer_generated",
      artifact_blake3: sym.artifact_blake3,
      claim_id: claimId,
      source_closure_blake3: "e".repeat(64),
      base_closure_blake3: "f".repeat(64),
      export_blake3: exportBlake3,
      lean_binary_sha256: "1".repeat(64),
      libleanshared_sha256: "2".repeat(64),
      leanexport_sha256: "3".repeat(64),
      nanoda_sha256: "4".repeat(64),
      nanoda_stack_size_bytes: 8388608,
      con_ron_sha256: "5".repeat(64),
      con_ron_declarations_checked: 1,
      leanchecker_paranoid_sha256: "6".repeat(64),
      axioms: ["propext", "Quot.sound"],
    };
    receipt.receipt_blake3 = computeV2ReceiptDigest(receipt);
    entries.push({
      symbol_name: sym.name,
      spec_id: "7".repeat(64),
      abi_id: manifest.abi_id,
      artifact_blake3: sym.artifact_blake3,
      stmt_blake3: HEX_C,
      claim_id: claimId,
      independent_kernel_verified: true,
      release_receipt_blake3: receipt.receipt_blake3,
      release_receipt: receipt,
      lms_receipt_signature_hex: null,
      option_b_export: {
        ndjson_path: rel,
        target_theorem: "Demo.Thm",
        artifact_def: "noble_alpha_chunks",
        artifact_chunked: false,
        candidate_ssa_blake3: HEX_B,
      },
    });
  }
  const bundle = {
    schema: "noble-symbol-receipt-bundle/v1",
    spec_id: "7".repeat(64),
    contract_id: manifest.contract_id,
    abi_id: manifest.abi_id,
    so_blake3: manifest.so_blake3,
    bundle_blake3: "",
    signature_kind: "lms_shake_m32_h5_cnsa2",
    lms_signature_hex: "00".repeat(64),
    symbols: entries,
  };
  bundle.bundle_blake3 = computeSymbolReceiptBundleDigest(bundle);
  return { root, exportsDir, manifest, bundle };
}

function expectReject(fn, pattern) {
  assert.throws(fn, pattern);
}

test("byte pins with witness=none carry no spec assertion", () => {
  const { manifest } = fixture({ twoSymbols: false });
  const pins = buildSpecPinsManifest({ manifest, witness: "none" });
  assert.equal(pins.witness, "none");
  assert.equal(pins.symbol_receipts_blake3, null);
  for (const entry of Object.values(pins.symbols)) {
    assert.equal(entry.spec_id, null);
    assert.equal(entry.artifact_blake3.length, 64);
    assert.ok(Number.isInteger(entry.exec_offset));
  }
  expectReject(
    () => buildSpecPinsManifest({ manifest, witness: "symbol_receipts" }),
    /require the authenticated receipt bundle/,
  );
});

test("v2 envelope signs measured facts and explicit null optional evidence", () => {
  const signer = { signHex: () => "aa".repeat(64), publicKeyHex: () => HEX_A };
  const manifest = {
    spec_id: HEX_A,
    contract_id: HEX_B,
    abi_id: HEX_C,
    so_blake3: HEX_A,
    text_blake3: HEX_B,
    max_stack_bound_bytes: 264,
  };
  const envelope = buildBoundaryPackageEnvelopeV2(signer, 0, manifest);
  assert.equal(envelope.schema, "noble-lms-boundary-package-envelope/v2");
  for (const field of ["dossier_blake3", "impl_cert_blake3", "merkle_v2_blake3", "receipt_blake3", "claim_id"]) {
    assert.equal(envelope[field], null, `${field} must be explicit null, never an invented digest`);
  }
  assert.equal(envelope.so_blake3, manifest.so_blake3);
  expectReject(
    () => buildBoundaryPackageEnvelopeV2(signer, 0, manifest, { impl_cert_blake3: "xyz" }),
    /64 lowercase hex/,
  );
});

test("valid pair is accepted by the structural validator (positive control)", () => {
  const { manifest, bundle, exportsDir } = fixture({ twoSymbols: false });
  const result = validateSymbolReceiptEvidence({ bundle, manifest, exportsDir });
  assert.equal(result.symbols.length, 1);
  assert.equal(result.bundleBlake3, bundle.bundle_blake3);
});

test("partial receipt bundle (missing exported symbol) is refused", () => {
  const { manifest, bundle, exportsDir } = fixture({ twoSymbols: true });
  expectReject(
    () => validateSymbolReceiptEvidence({ bundle, manifest, exportsDir }),
    /has 1 symbols but the package exports 2|partial/,
  );
});

test("missing matched export is refused", () => {
  const { manifest, bundle, exportsDir } = fixture({ twoSymbols: false });
  rmSync(path.join(exportsDir, bundle.symbols[0].option_b_export.ndjson_path));
  expectReject(
    () => validateSymbolReceiptEvidence({ bundle, manifest, exportsDir }),
    /matched export is missing/,
  );
});

test("export digest mismatch is refused", () => {
  const { manifest, bundle, exportsDir } = fixture({ twoSymbols: false });
  const p = path.join(exportsDir, bundle.symbols[0].option_b_export.ndjson_path);
  writeFileSync(p, readFileSync(p, "utf8") + "\n");
  expectReject(
    () => validateSymbolReceiptEvidence({ bundle, manifest, exportsDir }),
    /export BLAKE3 .* != receipt export_blake3/,
  );
});

test("transport refuses a mismatched signed statement, stack bound or raw source", () => {
  for (const field of ["target_theorem_ast_blake3", "max_stack_bytes", "source"]) {
    const { evidenceDir, manifest, fakeWitness, pubkeyPath } = evidenceDirFixture();
    const profile = path.join(evidenceDir, "profiles", "noble_alpha.json");
    if (field === "source") writeFileSync(path.join(evidenceDir, "proof.nssa"), "wrong source");
    else writeFileSync(profile, JSON.stringify({ ...JSON.parse(readFileSync(profile, "utf8")), [field]: field === "max_stack_bytes" ? 0 : HEX_A }));
    expectReject(() => loadTransportEvidence({ evidenceDir, manifest, witnessBin: fakeWitness,
      independentPubkeyPath: pubkeyPath, spawnSync }), /theorem AST digest mismatch|stack bound mismatch|source digest mismatch/);
  }
});

test("bundle digest mismatch and artifact drift are refused", () => {
  const first = fixture({ twoSymbols: false });
  first.bundle.bundle_blake3 = "0".repeat(64);
  expectReject(
    () => validateSymbolReceiptEvidence(first),
    /receipt bundle digest mismatch/,
  );
  const second = fixture({ twoSymbols: false });
  second.bundle.symbols[0].artifact_blake3 = "9".repeat(64);
  second.bundle.bundle_blake3 = computeSymbolReceiptBundleDigest(second.bundle);
  expectReject(
    () => validateSymbolReceiptEvidence(second),
    /artifact_blake3 != manifest PF_X slice digest/,
  );
});

test("diagnostics-only statement_checked receipt cannot back a package", () => {
  const { manifest, bundle, exportsDir } = fixture({ twoSymbols: false });
  const rcpt = bundle.symbols[0].release_receipt;
  rcpt.verification_depth = "statement_checked";
  rcpt.receipt_blake3 = computeV2ReceiptDigest(rcpt);
  bundle.symbols[0].release_receipt_blake3 = rcpt.receipt_blake3;
  bundle.bundle_blake3 = computeSymbolReceiptBundleDigest(bundle);
  expectReject(
    () => validateSymbolReceiptEvidence({ bundle, manifest, exportsDir }),
    /diagnostics only/,
  );
});

test("auth-only verdict assertion rejects legacy proof claims and spec maps", () => {
  const base = {
    schema: "noble-witness-check-npkg/v1",
    status: AUTHENTICATED_UNREPLAYED_STATUS,
    authenticated: true,
    admitted: false,
    verified: false,
    live_replayed: false,
    independent_kernel_verified: false,
    exported_symbol_count: 2,
    authenticated_symbol_count: 2,
    replayed_symbol_count: 0,
    verified_symbol_count: 0,
    unverified_text_bytes: 0,
    abi_id: HEX_A,
    npkg_blake3: HEX_B,
    pinned_spec_ids: null,
    symbol_receipts: null,
  };
  assert.doesNotThrow(() => assertAuthenticatedUnreplayedVerdict(base));
  expectReject(
    () => assertAuthenticatedUnreplayedVerdict({ ...base, admitted: true }),
    /must NOT admit consumer proof authority/,
  );
  expectReject(
    () => assertAuthenticatedUnreplayedVerdict({ ...base, verified: true }),
    /must NOT claim a verified proof/,
  );
  expectReject(
    () => assertAuthenticatedUnreplayedVerdict({ ...base, pinned_spec_ids: { x: HEX_A } }),
    /must not claim a pinned spec map/,
  );
  expectReject(
    () => assertAuthenticatedUnreplayedVerdict({ ...base, unverified_text_bytes: 1 }),
    /0 unverified text bytes/,
  );
});

test("statement-checked verdict is diagnostics only and transport install never admits", () => {
  const verdict = {
    status: STATEMENT_CHECKED_UNADMITTED_STATUS,
    authenticated: true,
    admitted: false,
    verified: false,
    live_replayed: true,
    independent_kernel_verified: true,
    exported_symbol_count: 1,
    verified_symbol_count: 0,
    unverified_text_bytes: 0,
    symbol_receipts: {
      live_replayed: true,
      replay_is_diagnostic_only: true,
      exported_symbol_count: 1,
      replayed_symbol_count: 1,
      receipt_bound_symbol_count: 1,
      symbols: [{ symbol_name: "noble_alpha", live_replayed: true, per_symbol_lms_authenticated: true }],
    },
  };
  assert.doesNotThrow(() => assertStatementCheckedUnadmittedVerdict(verdict, { exportedSymbolCount: 1 }));
  const policy = assertTransportOnlyInstallVerdict(verdict, { exportedSymbolCount: 1 });
  assert.equal(policy.semantic_admission, false);
  assert.equal(policy.admission_policy, "authenticated_replay_diagnostic_only");
  expectReject(
    () => assertStatementCheckedUnadmittedVerdict({ ...verdict, admitted: true }),
    /must NOT admit/,
  );
});

test("standalone export replay is statement_checked and never verified", () => {
  const verdict = {
    status: "statement_replayed",
    admitted: false,
    verified: false,
    live_replayed: true,
    independent_kernel_verified: true,
    verification_depth: "statement_checked",
  };
  assert.doesNotThrow(() => assertOptionBStatementReplayedVerdict(verdict));
  expectReject(
    () => assertOptionBStatementReplayedVerdict({ ...verdict, verification_depth: "compilation_verified" }),
    /Expected values to be strictly equal/,
  );
  expectReject(
    () => assertOptionBStatementReplayedVerdict({ ...verdict, verified: true }),
    /Expected values to be strictly equal/,
  );
});

function evidenceDirFixture({ receiptOverride = null } = {}) {
  const { root, exportsDir, manifest, bundle } = fixture({ twoSymbols: false });
  const evidenceDir = path.join(root, "evidence");
  const storeWorldDir = path.join(evidenceDir, "storeworld");
  mkdirSync(storeWorldDir, { recursive: true });
  mkdirSync(path.join(evidenceDir, "exports"), { recursive: true });

  const signer = { signHex: () => "aa".repeat(64), publicKeyHex: () => HEX_A };
  const approval = buildBoundaryPackageEnvelopeV2(signer, 0, {
    spec_id: manifest.spec_id,
    contract_id: manifest.contract_id,
    abi_id: manifest.abi_id,
    so_blake3: manifest.so_blake3,
    text_blake3: HEX_B,
    max_stack_bound_bytes: 8,
  });
  writeFileSync(path.join(evidenceDir, "approval.json"), JSON.stringify(approval));
  writeFileSync(path.join(evidenceDir, "symbol-receipts.json"), JSON.stringify(bundle));
  mkdirSync(path.join(evidenceDir, "profiles"));
  writeFileSync(path.join(evidenceDir, "profiles", "noble_alpha.json"), JSON.stringify({
    spec_id: manifest.spec_id, contract_id: manifest.contract_id, abi_id: manifest.abi_id,
    target_theorem_ast_blake3: bundle.symbols[0].stmt_blake3, max_stack_bytes: 8,
  }));
  writeFileSync(path.join(evidenceDir, "proof.nssa"), "@pre true\n");
  writeFileSync(
    path.join(storeWorldDir, `${bundle.symbols[0].symbol_name}.json`),
    JSON.stringify({
      ssa_path: "proof.nssa",
      prog_def: "Demo.prog",
      entry_pre_def: "Demo.entryPre",
      nonvacuous_theorem: "Demo.nonvacuous",
    }),
  );
  // Rebuild the export where the validator expects it.
  fsCopy(
    path.join(exportsDir, bundle.symbols[0].option_b_export.ndjson_path),
    path.join(evidenceDir, "exports", bundle.symbols[0].option_b_export.ndjson_path),
  );
  const receipt = receiptOverride ?? bundle.symbols[0].release_receipt;
  const receiptPath = path.join(root, "rederived-receipt.json");
  writeFileSync(receiptPath, JSON.stringify(receipt));
  const fakeWitness = path.join(root, "fake-witness");
  writeFileSync(fakeWitness, `#!/bin/sh\nexec cat "${receiptPath}"\n`);
  chmodSync(fakeWitness, 0o755);
  const pubkeyPath = path.join(root, "independent-pubkey.json");
  writeFileSync(pubkeyPath, JSON.stringify({ lms_pubkey_hex: "ab".repeat(56) }));
  return { root, evidenceDir, manifest, fakeWitness, pubkeyPath, receipt };
}

function fsCopy(from, to) {
  writeFileSync(to, readFileSync(from));
}

test("evidence transport rederives receipts through the trusted CLI", () => {
  const { evidenceDir, manifest, fakeWitness, pubkeyPath } = evidenceDirFixture();
  const evidence = loadTransportEvidence({
    evidenceDir,
    manifest,
    witnessBin: fakeWitness,
    independentPubkeyPath: pubkeyPath,
    spawnSync,
  });
  assert.equal(evidence.rederived.length, 1);
  assert.equal(evidence.rederived[0].receipt_blake3, evidence.bundle.symbols[0].release_receipt_blake3);
});

test("evidence transport refuses a receipt the CLI does not rederive", () => {
  const { root, evidenceDir, manifest, fakeWitness, pubkeyPath } = evidenceDirFixture();
  const altered = JSON.parse(readFileSync(path.join(root, "rederived-receipt.json"), "utf8"));
  altered.claim_id = "9".repeat(64);
  writeFileSync(path.join(root, "rederived-receipt.json"), JSON.stringify(altered));
  expectReject(
    () =>
      loadTransportEvidence({
        evidenceDir,
        manifest,
        witnessBin: fakeWitness,
        independentPubkeyPath: pubkeyPath,
        spawnSync,
      }),
    /differs from the rederived trusted-CLI receipt/,
  );
});

test("evidence transport refuses a key pin inside the evidence directory", () => {
  const { evidenceDir, manifest, fakeWitness, pubkeyPath } = evidenceDirFixture();
  const inside = path.join(evidenceDir, "inside-pubkey.json");
  writeFileSync(inside, readFileSync(pubkeyPath));
  expectReject(
    () =>
      loadTransportEvidence({
        evidenceDir,
        manifest,
        witnessBin: fakeWitness,
        independentPubkeyPath: inside,
        spawnSync,
      }),
    /outside the evidence directory/,
  );
});

test("evidence transport refuses missing spec manifest or StoreWorld binding", () => {
  const missingSpec = evidenceDirFixture();
  rmSync(path.join(missingSpec.evidenceDir, "profiles", "noble_alpha.json"));
  expectReject(
    () =>
      loadTransportEvidence({
        evidenceDir: missingSpec.evidenceDir,
        manifest: missingSpec.manifest,
        witnessBin: missingSpec.fakeWitness,
        independentPubkeyPath: missingSpec.pubkeyPath,
        spawnSync,
      }),
    /missing signed spec profile manifest/,
  );

  const missingStoreWorld = evidenceDirFixture();
  const swDir = path.join(missingStoreWorld.evidenceDir, "storeworld");
  rmSync(path.join(swDir, `${missingStoreWorld.manifest.symbols[0].name}.json`));
  expectReject(
    () =>
      loadTransportEvidence({
        evidenceDir: missingStoreWorld.evidenceDir,
        manifest: missingStoreWorld.manifest,
        witnessBin: missingStoreWorld.fakeWitness,
        independentPubkeyPath: missingStoreWorld.pubkeyPath,
        spawnSync,
      }),
    /missing StoreWorld binding/,
  );
});
