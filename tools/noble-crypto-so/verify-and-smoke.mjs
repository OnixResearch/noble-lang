#!/usr/bin/env bun
/**
 * verify-and-smoke.mjs — authenticated-byte verification & live AMD Zen 5 suite.
 *
 * Gates:
 *   1. Deterministic `build-so.mjs` build of the 14-kernel `libnoble_crypto.npkg`
 *      (0 uncovered RX bytes, 0 padding) + Lean byte/stack extraction checks + parser
 *      negative controls.
 *   2. `noble-witness-check verify-package-so` and `verify-npkg` in static authentication
 *      mode: exact bytes and complete span authenticate, but the verdict is
 *      `authenticated_unreplayed` (`admitted=false`, `verified=false`) and NO witness is
 *      invented.
 *   3. Fail-closed negative controls: 1-bit tamper, `--require-replayed` on an unproven
 *      package, STT_GNU_IFUNC, and honest refusal of any legacy `verified` claim.
 *   4. Genuine StoreWorld evidence is exercised ONLY when an independent evidence directory
 *      is supplied: every receipt is rederived through the trusted witness CLI; the resulting
 *      replay verdict is `statement_checked_unadmitted` (diagnostics), never proof authority.
 *   5. Live AMD Zen 5 zero-copy mmap KATs + PROT_NONE/poisoned-stack ABI fuzz.
 *   6. Authenticated-byte distribution: atomic local slot swap + Iroh fail-closed transport.
 *
 * Usage:
 *   bun tools/noble-crypto-so/verify-and-smoke.mjs
 *   bun tools/noble-crypto-so/verify-and-smoke.mjs --stage verify-package-so --so-dir <DIR>
 *   bun tools/noble-crypto-so/verify-and-smoke.mjs --evidence-dir <DIR> --independent-pubkey-json <PATH>
 */

import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

import {
  blake3Hex,
  buildLibNobleCrypto,
  extractLeanChunksFromSource,
  extractLeanStaticStackBound,
  packLibNobleCryptoNpkg,
  verifySoMatchesLeanProofs,
} from "./build-so.mjs";
import {
  compileNpkgZeroCopyKatsBin,
  findClangBin,
  findIrohStoreBin,
  findWitnessCheckBin,
  runIrohHotSwapE2E,
  runNpkgZeroCopyKats,
  TestLmsSigner,
} from "./iroh-bundle-hotswap.mjs";
import {
  assertAuthenticatedUnreplayedVerdict,
  assertStatementCheckedUnadmittedVerdict,
  buildBoundaryPackageEnvelopeV2,
  buildSpecPinsManifest,
  loadTransportEvidence,
} from "./evidence-transport.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..", "..");

function runParserNegativeControls() {
  const withComments = `
    def sampleChunks : List (List UInt8) :=
    [
      -- 0xdead comment ignored
      /- 0xbeef block comment -/
      [0x53, 0xc3]
    ]
  `;
  const parsed = extractLeanChunksFromSource(withComments, "sampleChunks", "test");
  assert.deepEqual(Array.from(parsed), [0x53, 0xc3]);
  assert.throws(
    () => extractLeanChunksFromSource("def bad : List (List UInt8) := [[0x100]]", "bad", "test"),
    /Malformed UInt8 hex literal/,
  );
  assert.throws(
    () => extractLeanChunksFromSource("def bad2 : List (List UInt8) := [[0x53, foo]]", "bad2", "test"),
    /Malformed UInt8 hex literal/,
  );
}

function patchFirstSymbolToIfunc(elfBytes) {
  const mutated = new Uint8Array(elfBytes);
  const dv = new DataView(mutated.buffer);
  const phoff = Number(dv.getBigUint64(32, true));
  const phentsize = dv.getUint16(54, true);
  const phnum = dv.getUint16(56, true);
  let dynOff = -1;
  let dynSize = 0;
  for (let i = 0; i < phnum; i++) {
    const b = phoff + i * phentsize;
    if (dv.getUint32(b, true) === 2) {
      dynOff = Number(dv.getBigUint64(b + 8, true));
      dynSize = Number(dv.getBigUint64(b + 32, true));
      break;
    }
  }
  assert.ok(dynOff > 0, "PT_DYNAMIC not found");
  let symtabOff = -1;
  for (let off = 0; off < dynSize; off += 16) {
    const tag = dv.getBigInt64(dynOff + off, true);
    const val = Number(dv.getBigUint64(dynOff + off + 8, true));
    if (tag === 6n) { symtabOff = val; break; }
  }
  assert.ok(symtabOff > 0, "DT_SYMTAB not found");
  mutated[symtabOff + 24 + 4] = (1 << 4) | 10;
  return mutated;
}

function runVerifyPackageSoAuthGate({ soPath, manifest, elf, scratchDir, witnessBin, signer }) {
  const pubkeyHex = signer.publicKeyHex();
  const envelope = buildBoundaryPackageEnvelopeV2(signer, 0, manifest);
  const envPath = path.join(scratchDir, "lms-envelope.json");
  fs.writeFileSync(envPath, JSON.stringify(envelope, null, 2) + "\n");

  const posRun = spawnSync(
    witnessBin,
    ["verify-package-so", "--so", soPath, "--manifest", envPath, "--lms-pubkey-hex", pubkeyHex],
    { encoding: "utf8" },
  );
  assert.equal(posRun.status, 0, `verify-package-so positive failed: ${posRun.stdout}\n${posRun.stderr}`);
  const posVerdict = JSON.parse(posRun.stdout);
  assertAuthenticatedUnreplayedVerdict(posVerdict, {
    expectedAbiId: manifest.abi_id,
  });
  assert.equal(posVerdict.unverified_text_bytes, 0);
  assert.equal(posVerdict.trailing_padding_bytes, 0);
  assert.equal(posVerdict.wx_clean, true);
  assert.equal(posVerdict.dt_needed_count, 0);
  assert.equal(posVerdict.exec_pt_load_count, 1);
  assert.equal(posVerdict.static_only_no_dlopen, true);
  assert.equal(posVerdict.so_blake3, manifest.so_blake3);
  assert.equal(posVerdict.artifact_blake3, manifest.text_blake3);
  assert.equal(posVerdict.exported_symbol_count, manifest.kernel_count);
  assert.equal(posVerdict.authenticated_symbol_count, manifest.kernel_count);

  const reqReplayRun = spawnSync(
    witnessBin,
    ["verify-package-so", "--so", soPath, "--manifest", envPath, "--lms-pubkey-hex", pubkeyHex, "--require-replayed"],
    { encoding: "utf8" },
  );
  assert.notEqual(reqReplayRun.status, 0, "--require-replayed MUST fail closed without evidence");
  assert.match(`${reqReplayRun.stdout}\n${reqReplayRun.stderr}`, /E_WITNESS_LIVE_REPLAY_REQUIRED/);

  const tamperedPath = path.join(scratchDir, "libnoble_crypto_tampered.so");
  const tamperedElf = new Uint8Array(elf);
  tamperedElf[0x1000] ^= 0x01;
  fs.writeFileSync(tamperedPath, tamperedElf);
  const negRun = spawnSync(
    witnessBin,
    ["verify-package-so", "--so", tamperedPath, "--manifest", envPath, "--lms-pubkey-hex", pubkeyHex],
    { encoding: "utf8" },
  );
  assert.notEqual(negRun.status, 0, "1-bit tampered .so MUST be rejected");
  assert.match(`${negRun.stdout}\n${negRun.stderr}`, /E_WITNESS_SO_DIGEST_MISMATCH/);

  const ifuncElf = patchFirstSymbolToIfunc(elf);
  const ifuncPath = path.join(scratchDir, "libnoble_crypto_ifunc.so");
  fs.writeFileSync(ifuncPath, ifuncElf);
  assert.throws(() => verifySoMatchesLeanProofs(ifuncElf, manifest), /E_ELF_FORBIDDEN_IFUNC/);
  const ifuncManifest = { ...manifest, so_blake3: blake3Hex(ifuncElf) };
  const ifuncEnv = buildBoundaryPackageEnvelopeV2(signer, 2, ifuncManifest);
  const ifuncEnvPath = path.join(scratchDir, "lms-envelope-ifunc.json");
  fs.writeFileSync(ifuncEnvPath, JSON.stringify(ifuncEnv, null, 2) + "\n");
  const ifuncSignedRun = spawnSync(
    witnessBin,
    ["verify-package-so", "--so", ifuncPath, "--manifest", ifuncEnvPath, "--lms-pubkey-hex", pubkeyHex],
    { encoding: "utf8" },
  );
  assert.notEqual(ifuncSignedRun.status, 0, "Re-signed STT_GNU_IFUNC .so MUST be rejected");
  assert.match(`${ifuncSignedRun.stdout}\n${ifuncSignedRun.stderr}`, /E_WITNESS_ELF_IFUNC_FORBIDDEN/);

  return {
    schema: "noble-crypto-so-verify-package-auth-receipt/v2",
    passed: true,
    evidence_tier: "AUTHENTICATED_BYTES",
    semantic_admission: false,
    positive_verdict: posVerdict,
    artifacts: { envPath, pubkeyHex, soPath },
    negative_controls: {
      require_replayed_rejected: true,
      require_replayed_error_code: "E_WITNESS_LIVE_REPLAY_REQUIRED",
      one_bit_pf_x_tamper_rejected: true,
      one_bit_pf_x_error_code: "E_WITNESS_SO_DIGEST_MISMATCH",
      dynsym_ifunc_elf_auditor_rejected: true,
      dynsym_ifunc_resigned_witness_check_rejected: true,
      dynsym_ifunc_resigned_witness_check_error_code: "E_WITNESS_ELF_IFUNC_FORBIDDEN",
    },
    skipped: ["symbol_receipt_positive", "live_replay_positive"],
    skip_reason: "receipt and replay evidence require an independent --evidence-dir",
  };
}

function runVerifyNpkgAuthGate({ soPath, manifestPath, manifest, envPath, pubkeyHex, scratchDir, witnessBin }) {
  const pubkeyJsonPath = path.join(scratchDir, "lms-pubkey.json");
  fs.writeFileSync(pubkeyJsonPath, JSON.stringify({ lms_pubkey_hex: pubkeyHex }, null, 2) + "\n");

  const npkg = packLibNobleCryptoNpkg({
    soPath,
    manifestPath,
    witnessPath: null,
    approvalPath: envPath,
    outPath: path.join(scratchDir, "libnoble_crypto.npkg"),
  });

  const staticRun = spawnSync(
    witnessBin,
    ["verify-npkg", "--npkg", npkg.npkgPath, "--pubkey-json", pubkeyJsonPath],
    { encoding: "utf8" },
  );
  assert.equal(staticRun.status, 0, `verify-npkg auth positive failed: ${staticRun.stdout}\n${staticRun.stderr}`);
  const staticVerdict = JSON.parse(staticRun.stdout);
  assertAuthenticatedUnreplayedVerdict(staticVerdict, {
    expectedAbiId: manifest.abi_id,
    npkgBlake3: npkg.npkgBlake3,
    exportedSymbolCount: manifest.kernel_count,
  });
  assert.equal(staticVerdict.wx_clean, true);
  assert.equal(staticVerdict.so_blake3, manifest.so_blake3);
  assert.equal(staticVerdict.exec_text_blake3, manifest.text_blake3);

  const pinsPath = path.join(scratchDir, "spec-pins.json");
  fs.writeFileSync(pinsPath, JSON.stringify(buildSpecPinsManifest({ manifest, witness: "none" }), null, 2) + "\n");
  const keylessRun = spawnSync(
    witnessBin,
    ["verify-npkg", "--npkg", npkg.npkgPath, "--pinned-spec-manifest", pinsPath],
    { encoding: "utf8" },
  );
  assert.equal(keylessRun.status, 0, `verify-npkg keyless failed: ${keylessRun.stdout}\n${keylessRun.stderr}`);
  const keylessVerdict = JSON.parse(keylessRun.stdout);
  assertAuthenticatedUnreplayedVerdict(keylessVerdict, {
    expectedAbiId: manifest.abi_id,
    npkgBlake3: npkg.npkgBlake3,
    exportedSymbolCount: manifest.kernel_count,
  });
  assert.equal(keylessVerdict.auth_mode, "pinned_spec_id_zero_key");
  assert.equal(keylessVerdict.pinned_spec_ids, null, "no-witness pins must not claim a spec map");

  const reqReplayNeg = spawnSync(
    witnessBin,
    ["verify-npkg", "--npkg", npkg.npkgPath, "--pubkey-json", pubkeyJsonPath, "--require-replayed"],
    { encoding: "utf8" },
  );
  assert.notEqual(reqReplayNeg.status, 0, "verify-npkg --require-replayed on unproven .npkg MUST fail closed");
  assert.match(`${reqReplayNeg.stdout}\n${reqReplayNeg.stderr}`, /E_WITNESS_LIVE_REPLAY_REQUIRED/);

  const tamperedNpkgPath = path.join(scratchDir, "libnoble_crypto_tampered.npkg");
  const tamperedBytes = new Uint8Array(npkg.npkgBytes);
  tamperedBytes[npkg.packInfo.exec_text_off] ^= 0x01;
  fs.writeFileSync(tamperedNpkgPath, tamperedBytes);
  const negTamper = spawnSync(
    witnessBin,
    ["verify-npkg", "--npkg", tamperedNpkgPath, "--pubkey-json", pubkeyJsonPath],
    { encoding: "utf8" },
  );
  assert.notEqual(negTamper.status, 0, "1-bit tampered .npkg MUST be rejected by verify-npkg");
  assert.match(`${negTamper.stdout}\n${negTamper.stderr}`, /E_NPKG_|E_WITNESS_/);

  return {
    schema: "noble-crypto-npkg-verify-auth-receipt/v2",
    passed: true,
    evidence_tier: "AUTHENTICATED_BYTES",
    semantic_admission: false,
    npkg_path: npkg.npkgPath,
    npkg_blake3: npkg.npkgBlake3,
    npkg_size_bytes: npkg.npkgBytes.length,
    static_verdict: staticVerdict,
    keyless_verdict: keylessVerdict,
    negative_controls: {
      require_replayed_on_unproven_rejected: true,
      require_replayed_error_code: "E_WITNESS_LIVE_REPLAY_REQUIRED",
      one_bit_exec_text_tamper_rejected: true,
    },
  };
}

function runEvidenceGate({ evidenceDir, independentPubkeyJson, manifest, manifestPath, soPath, envPath, scratchDir, witnessBin }) {
  const evidence = loadTransportEvidence({
    evidenceDir,
    manifest,
    witnessBin,
    independentPubkeyPath: independentPubkeyJson,
    spawnSync,
  });
  assert.equal(evidence.approval.so_blake3, manifest.so_blake3);
  const packed = packLibNobleCryptoNpkg({
    soPath,
    manifestPath,
    witnessPath: path.join(evidenceDir, "symbol-receipts.json"),
    approvalPath: path.join(evidenceDir, "approval.json"),
    outPath: path.join(scratchDir, "libnoble_crypto_evidence.npkg"),
  });
  const offlineRun = spawnSync(
    witnessBin,
    ["verify-npkg", "--npkg", packed.npkgPath, "--pubkey-json", independentPubkeyJson],
    { encoding: "utf8" },
  );
  assert.equal(offlineRun.status, 0, `verify-npkg evidence offline failed: ${offlineRun.stdout}\n${offlineRun.stderr}`);
  const offlineVerdict = JSON.parse(offlineRun.stdout);
  assertAuthenticatedUnreplayedVerdict(offlineVerdict, {
    expectedAbiId: manifest.abi_id,
    npkgBlake3: packed.npkgBlake3,
    exportedSymbolCount: manifest.kernel_count,
  });
  assert.equal(offlineVerdict.symbol_receipts?.receipt_bound_symbol_count, manifest.kernel_count);

  // Detached-package static receipts: authenticated and receipt-bound, still not admitted.
  const pkgOfflineRun = spawnSync(
    witnessBin,
    [
      "verify-package-so",
      "--so", soPath,
      "--manifest", path.join(evidenceDir, "approval.json"),
      "--lms-pubkey-hex", evidence.pubkeyHex,
      "--symbol-receipts", path.join(evidenceDir, "symbol-receipts.json"),
    ],
    { encoding: "utf8" },
  );
  assert.equal(pkgOfflineRun.status, 0, `verify-package-so static receipts failed: ${pkgOfflineRun.stdout}\n${pkgOfflineRun.stderr}`);
  const pkgOfflineVerdict = JSON.parse(pkgOfflineRun.stdout);
  assertAuthenticatedUnreplayedVerdict(pkgOfflineVerdict, { expectedAbiId: manifest.abi_id });
  assert.equal(pkgOfflineVerdict.symbol_receipts?.receipt_bound_symbol_count, manifest.kernel_count);

  const liveRun = spawnSync(
    witnessBin,
    [
      "verify-npkg",
      "--npkg", packed.npkgPath,
      "--pubkey-json", independentPubkeyJson,
      "--symbol-exports-dir", evidence.exportsDir,
      "--require-replayed",
    ],
    { encoding: "utf8", timeout: 1_800_000 },
  );
  assert.equal(liveRun.status, 0, `verify-npkg evidence replay failed: ${liveRun.stdout}\n${liveRun.stderr}`);
  const liveVerdict = JSON.parse(liveRun.stdout);
  assertStatementCheckedUnadmittedVerdict(liveVerdict, {
    expectedAbiId: manifest.abi_id,
    npkgBlake3: packed.npkgBlake3,
    exportedSymbolCount: manifest.kernel_count,
  });
  assert.equal(liveVerdict.verification_depth ?? "statement_checked", "statement_checked");
  assert.equal(liveVerdict.symbol_receipts.receipt_bound_symbol_count, manifest.kernel_count);
  assert.equal(liveVerdict.symbol_receipts.replayed_symbol_count, manifest.kernel_count);

  const unpinnedRun = spawnSync(
    witnessBin,
    [
      "verify-npkg",
      "--npkg", packed.npkgPath,
      "--pubkey-json", independentPubkeyJson,
      "--symbol-exports-dir", evidence.exportsDir,
      "--nanoda-bin", process.env.NOBLE_FAKE_NANODA || path.join(__dirname, "no-such-nanoda"),
      "--require-replayed",
    ],
    { encoding: "utf8" },
  );
  assert.notEqual(unpinnedRun.status, 0, "unpinned --nanoda-bin MUST fail closed");

  return {
    schema: "noble-crypto-npkg-verify-evidence-receipt/v1",
    passed: true,
    evidence_tier: "STATEMENT_CHECKED",
    replay_is_diagnostic_only: true,
    semantic_admission: false,
    offline_verdict: offlineVerdict,
    package_offline_verdict: pkgOfflineVerdict,
    live_replay_verdict: liveVerdict,
    negative_controls: { unpinned_kernel_binary_rejected: true },
  };
}

function runZen5ProtNoneFuzz(soPath, scratchDir) {
  const clang = findClangBin();
  const fuzzSrc = path.join(__dirname, "zen5_prot_none_fuzz.c");
  const fuzzBin = path.join(scratchDir, "zen5_prot_none_fuzz");
  const cc = spawnSync(
    clang,
    ["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", fuzzSrc, "-ldl", "-o", fuzzBin],
    { encoding: "utf8" },
  );
  assert.equal(cc.status, 0, `clang compile zen5_prot_none_fuzz.c failed:\n${cc.stderr}`);
  const run = spawnSync(fuzzBin, [soPath], { encoding: "utf8" });
  assert.equal(run.status, 0, `zen5_prot_none_fuzz failed:\n${run.stdout}\n${run.stderr}`);
  const receipt = JSON.parse(run.stdout);
  assert.equal(receipt.passed, true);
  assert.ok(receipt.total_live_calls >= 9500);
  assert.equal(receipt.mismatches, 0);
  assert.equal(receipt.sigsegv, 0);
  assert.equal(receipt.callee_saved_clobbers, 0);
  assert.equal(receipt.canary_violations, 0);
  assert.ok(receipt.negative_controls_passed > 0);
  assert.equal(receipt.stack_poison_pattern, "0xA5A5A5A5DEADBEEF");
  return receipt;
}

const args = process.argv.slice(2);
let stage = "all";
let soDir = null;
let outJson = null;
let evidenceDir = null;
let independentPubkeyJson = null;
for (let i = 0; i < args.length; i++) {
  if (args[i] === "--stage" && args[i + 1]) stage = args[++i];
  else if (args[i] === "--so-dir" && args[i + 1]) soDir = args[++i];
  else if (args[i] === "--out-json" && args[i + 1]) outJson = args[++i];
  else if (args[i] === "--evidence-dir" && args[i + 1]) evidenceDir = args[++i];
  else if (args[i] === "--independent-pubkey-json" && args[i + 1]) independentPubkeyJson = args[++i];
  else {
    console.error(`Unknown or incomplete argument: ${args[i]}`);
    process.exit(2);
  }
}
if (!["all", "verify-package-so"].includes(stage) || (stage !== "all" && evidenceDir)) {
  console.error("Expected --stage all or verify-package-so; independent evidence requires all");
  process.exit(2);
}
if (Boolean(evidenceDir) !== Boolean(independentPubkeyJson)) {
  console.error("--evidence-dir and --independent-pubkey-json must be supplied together");
  process.exit(2);
}

const scratchDir = fs.mkdtempSync(path.join(os.tmpdir(), "noble-crypto-so-"));
try {
  const signer = new TestLmsSigner(
    Uint8Array.from({ length: 16 }, (_, i) => (i * 11 + 3) & 0xff),
    Uint8Array.from({ length: 32 }, (_, i) => (i * 17 + 5) & 0xff),
  );
  const witnessBin = findWitnessCheckBin();

  if (stage === "verify-package-so") {
    assert.ok(soDir, "--stage verify-package-so requires --so-dir <DIR>");
    const soPath = path.join(soDir, "libnoble_crypto.so");
    const manifestPath = path.join(soDir, "noble-crypto-manifest.json");
    const elf = new Uint8Array(fs.readFileSync(soPath));
    const manifest = JSON.parse(fs.readFileSync(manifestPath, "utf8"));
    runParserNegativeControls();
    verifySoMatchesLeanProofs(elf, manifest);
    for (const sym of manifest.symbols) {
      const proved = extractLeanStaticStackBound(
        path.join(REPO_ROOT, sym.lean_proof),
        sym.lean_prog,
        sym.lean_plan ?? null,
      );
      assert.ok(sym.stack_bound_bytes >= proved, `${sym.name} stack bound ${sym.stack_bound_bytes} < proved ${proved}`);
    }
    const verdict = runVerifyPackageSoAuthGate({ soPath, manifest, elf, scratchDir, witnessBin, signer });
    const payload = JSON.stringify(verdict, null, 2) + "\n";
    if (outJson) {
      fs.mkdirSync(path.dirname(outJson), { recursive: true });
      fs.writeFileSync(outJson, payload);
    }
    process.stdout.write(payload);
    process.exit(0);
  }

  runParserNegativeControls();
  const { soPath, manifestPath, manifest, elf, npkgBytes, npkgBlake3 } = buildLibNobleCrypto(scratchDir);
  assert.equal(blake3Hex(npkgBytes), npkgBlake3);
  assert.equal(manifest.kernel_count, 14);
  assert.equal(manifest.text_len_bytes, 12967);
  assert.equal(manifest.max_stack_bound_bytes, 264);
  assert.equal(manifest.uncovered_rx_bytes, 0);
  assert.equal(manifest.semantic_admission, false);
  assert.equal(manifest.inter_symbol_padding_bytes, 0);
  assert.equal(manifest.trailing_padding_bytes, 0);
  for (const sym of manifest.symbols) {
    const proved = extractLeanStaticStackBound(
      path.join(REPO_ROOT, sym.lean_proof),
      sym.lean_prog,
      sym.lean_plan ?? null,
    );
    assert.equal(sym.stack_bound_bytes, proved, `${sym.name} stack bound mismatch`);
  }
  const chachaSym = manifest.symbols.find((s) => s.name === "noble_chacha20_block");
  assert.equal(chachaSym.size_bytes, 534);
  assert.equal(chachaSym.stack_bound_bytes, 72);
  const polySym = manifest.symbols.find((s) => s.name === "noble_poly1305_mac");
  assert.equal(polySym.size_bytes, 454);
  assert.equal(polySym.stack_bound_bytes, 72);
  assert.equal(polySym.artifact_blake3, "5b6bd963acf8d62625898b476470d399ccfa0fc48e4d9dd7081526e9917203e9");
  const kemNttSym = manifest.symbols.find((s) => s.name === "noble_mlkem1024_ntt");
  assert.equal(kemNttSym.size_bytes, 1846);
  assert.equal(kemNttSym.stack_bound_bytes, 8);
  assert.equal(kemNttSym.artifact_blake3, "bb5acc27bef7f3c66466011a556898eb845b4fa56cf3ff33fae7f74c27387871");
  const dsaNttSym = manifest.symbols.find((s) => s.name === "noble_mldsa87_ntt");
  assert.equal(dsaNttSym.size_bytes, 2021);
  assert.equal(dsaNttSym.stack_bound_bytes, 8);
  assert.equal(dsaNttSym.artifact_blake3, "249dea12136df8736c033d91b2def745e2bd2e6b2362e10fe0914a2221414cda");
  const sha3Sym = manifest.symbols.find((s) => s.name === "noble_sha3_sponge_absorb_pad");
  assert.equal(sha3Sym.size_bytes, 246);
  assert.equal(sha3Sym.stack_bound_bytes, 8);
  const aeadSealSym = manifest.symbols.find((s) => s.name === "noble_aead_chacha20_poly1305_seal");
  assert.equal(aeadSealSym.size_bytes, 1673);
  assert.equal(aeadSealSym.stack_bound_bytes, 264);
  const aeadOpenSym = manifest.symbols.find((s) => s.name === "noble_aead_chacha20_poly1305_open");
  assert.equal(aeadOpenSym.size_bytes, 1829);
  assert.equal(aeadOpenSym.stack_bound_bytes, 264);
  const kemPipeSym = manifest.symbols.find((s) => s.name === "noble_mlkem1024_core_pipeline");
  assert.equal(kemPipeSym.size_bytes, 292);
  const dsaPipeSym = manifest.symbols.find((s) => s.name === "noble_mldsa87_verify_pipeline");
  assert.equal(dsaPipeSym.size_bytes, 244);
  const blake3Sym = manifest.symbols.find((s) => s.name === "noble_blake3_compress");
  assert.equal(blake3Sym.size_bytes, 427);
  assert.equal(blake3Sym.stack_bound_bytes, 8);
  assert.equal(blake3Sym.vaddr, 0x1000 + 12540);
  console.log(
    `[1/6] Built 14-kernel libnoble_crypto.npkg (${npkgBytes.length} B, blake3=${npkgBlake3.slice(0, 12)}) + .so (text=${manifest.text_len_bytes} B, unverified_rx=0 B, max_stack=${manifest.max_stack_bound_bytes} B)`,
  );

  const verifyGate = runVerifyPackageSoAuthGate({ soPath, manifest, elf, scratchDir, witnessBin, signer });
  const npkgVerifyGate = runVerifyNpkgAuthGate({
    soPath,
    manifestPath,
    manifest,
    envPath: verifyGate.artifacts.envPath,
    pubkeyHex: verifyGate.artifacts.pubkeyHex,
    scratchDir,
    witnessBin,
  });
  console.log(
    `[2/6] verify-package-so + verify-npkg static authentication PASS (status=${npkgVerifyGate.static_verdict.status}, authenticated=${npkgVerifyGate.static_verdict.authenticated}, admitted=${npkgVerifyGate.static_verdict.admitted}, verified=${npkgVerifyGate.static_verdict.verified}, symbols=${npkgVerifyGate.static_verdict.authenticated_symbol_count}/${npkgVerifyGate.static_verdict.exported_symbol_count})`,
  );
  console.log(
    `[3/6] Fail-closed controls PASS (require_replayed=${npkgVerifyGate.negative_controls.require_replayed_error_code}, npkg_tamper=rejected, so_tamper=${verifyGate.negative_controls.one_bit_pf_x_error_code}, ifunc=${verifyGate.negative_controls.dynsym_ifunc_resigned_witness_check_error_code})`,
  );

  let evidenceGate = null;
  if (evidenceDir) {
    evidenceGate = runEvidenceGate({
      evidenceDir,
      independentPubkeyJson,
      manifest,
      manifestPath,
      soPath,
      envPath: verifyGate.artifacts.envPath,
      scratchDir,
      witnessBin,
    });
    console.log(
      `[3b/6] Independent evidence transported + rederived: offline=${evidenceGate.offline_verdict.status}, replay=${evidenceGate.live_replay_verdict.status} (diagnostic only)`,
    );
  } else {
    console.log("[3b/6] SKIP independent receipt/replay evidence: no --evidence-dir supplied");
  }

  const katsBin = compileNpkgZeroCopyKatsBin(scratchDir);
  const katReceipt = runNpkgZeroCopyKats({
    npkgPath: npkgVerifyGate.npkg_path,
    tamperTmpDir: scratchDir,
    scratchDir,
    katsBin,
  });
  console.log(
    `[4/6] Live AMD Zen 5 zero-copy mmap (.npkg via noble_npkg.h, ZERO dlopen) KATs PASS (${katReceipt.kernels_verified} kernels; ${katReceipt.tamper_controls_checked} tamper controls rejected BEFORE mmap)`,
  );

  const fuzzReceipt = runZen5ProtNoneFuzz(soPath, scratchDir);
  console.log(
    `[5/6] Live AMD Zen 5 PROT_NONE + poisoned-stack ABI fuzz PASS (${fuzzReceipt.total_live_calls} calls, 0 mismatches, 0 SIGSEGV, ${fuzzReceipt.negative_controls_passed} negative controls)`,
  );

  const irohBin = findIrohStoreBin();
  const irohReceipt = await runIrohHotSwapE2E({
    workDir: path.join(scratchDir, "iroh-e2e"),
    witnessBin,
    irohBin,
    signer,
  });
  console.log(
    `[6/6] Authenticated-byte hot-swap PASS (abi_id=${irohReceipt.abi_id}, rev1=${irohReceipt.rev1_npkg_blake3.slice(0, 12)} -> tamper rejected (${irohReceipt.tamper_error_code}) -> rev2=${irohReceipt.rev2_npkg_blake3.slice(0, 12)}, quic_invalid_witness_rejected=${irohReceipt.iroh_quic_invalid_witness_rejected?.rejected})`,
  );

  if (outJson) {
    fs.mkdirSync(path.dirname(outJson), { recursive: true });
    fs.writeFileSync(
      outJson,
      JSON.stringify(
        {
          schema: "noble-crypto-so-verify-and-smoke/v2",
          manifest,
          evidence_tier: evidenceGate ? "STATEMENT_CHECKED" : "AUTHENTICATED_BYTES",
          semantic_admission: false,
          verify_npkg_gate: npkgVerifyGate,
          verify_package_so_gate: verifyGate,
          evidence_gate: evidenceGate,
          skipped: evidenceGate ? [] : ["independent_receipt_evidence", "live_replay_evidence"],
          npkg_zero_copy_kats: katReceipt,
          zen5_fuzz: fuzzReceipt,
          iroh_hotswap: irohReceipt,
        },
        null,
        2,
      ) + "\n",
    );
  }
} finally {
  fs.rmSync(scratchDir, { recursive: true, force: true });
}
