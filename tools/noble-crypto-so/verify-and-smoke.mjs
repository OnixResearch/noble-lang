#!/usr/bin/env bun
/**
 * verify-and-smoke.mjs — End-to-End Verification & Live AMD Zen 5 Silicon Suite
 * for 9-kernel `libnoble_crypto.npkg` (default container) + `libnoble_crypto.so`.
 *
 * Gates:
 *   1. Deterministic `build-so.mjs` build of 9-kernel `libnoble_crypto.npkg` (default)
 *      alongside `libnoble_crypto.so` + `noble-crypto-manifest.json`
 *      (0 unverified RX bytes, 0 padding) + Lean byte-for-byte & exact
 *      `swStaticStackBound` verification + parser negative controls (P1-2, P2-2)
 *   2. REAL `noble-witness-check verify-npkg` (primary single-file `.npkg` container
 *      embedding 9-symbol Option B receipts in `witness` and SP 800-208 LMS manifest in
 *      `approval`, static + `--require-replayed`) + `verify-package-so` (standalone `.so`
 *      compatibility) positive controls PASS
 *   3. Fail-closed negative controls across BOTH `verify-npkg` (1-bit `.npkg` tamper,
 *      unreplayed `--require-replayed`) and `verify-package-so`:
 *      - `--require-replayed` -> `E_WITNESS_LIVE_REPLAY_REQUIRED`
 *      - Missing 1 of 9 symbol receipts -> `E_WITNESS_SYMBOL_RECEIPT_MISSING`
 *      - 1-bit `.so`/`.npkg` PF_X tamper -> rejected fail-closed
 *      - `nanoda_stack_size_bytes != 8_388_608` -> `E_RELEASE_RECEIPT_STACK_LIMIT`
 *      - `independent_kernel_verified: false` -> `E_WITNESS_SYMBOL_RECEIPT_UNVERIFIED`
 *      - Wrong `trust_model` -> `E_RELEASE_RECEIPT_TRUST_MODEL`
 *      - `.dynsym` `STT_GNU_IFUNC` tamper -> `E_WITNESS_ELF_IFUNC_FORBIDDEN`
 *   4. Live AMD Zen 5 zero-copy `mmap` (`tools/noble-pack/include/noble_npkg.h`) KATs
 *      directly from `libnoble_crypto.npkg` across ALL 9 exported x86-64 kernels
 *      (ZERO `dlopen` / ZERO `ld-linux.so`) + fail-closed 1-bit `.npkg` tamper rejection
 *      BEFORE `mmap(..., PROT_EXEC)` (0 `PROT_EXEC` mmaps on tamper)
 *   5. Live AMD Zen 5 `PROT_NONE` guard-page + `0xA5A5A5A5DEADBEEF` poisoned-stack +
 *      6 callee-saved register (`rbx..r15`) >= 9,500-call ABI fuzzing suite
 *   6. Live `noble-iroh-store` publish -> QUIC serve/pull (default `--verify-mode npkg`) ->
 *      `verify-npkg`-gated atomic hot-swap (`rev1.npkg` -> reject 1-bit tamper -> `rev2.npkg`)
 *
 * Usage:
 *   bun tools/noble-crypto-so/verify-and-smoke.mjs
 *   bun tools/noble-crypto-so/verify-and-smoke.mjs --stage verify-package-so --so-dir <DIR> [--out-json <PATH>]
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
  computeV2ReceiptDigest,
  exportLeanSymbolOptBAsync,
  findClangBin,
  findIrohStoreBin,
  findPinnedLeanBinDir,
  findWitnessCheckBin,
  loadWitnessSelfDisclosure,
  OPTION_B_SMOKE_REPLAY_SCOPE,
  runIrohHotSwapE2E,
  runNpkgZeroCopyKats,
  signBoundaryPackageEnvelope,
  signLiveReplaySymbolReceiptBundle,
  signSymbolReceiptBundle,
  TestLmsSigner,
} from "./iroh-bundle-hotswap.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..", "..");

function runParserNegativeControls() {
  // Comment stripping + exact byte literal enforcement (audit-w11 P2-2)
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

  // 3-digit hex literal MUST be rejected fail-closed
  assert.throws(
    () => extractLeanChunksFromSource("def bad : List (List UInt8) := [[0x100]]", "bad", "test"),
    /Malformed UInt8 hex literal/,
  );
  // Non-hex stray token MUST be rejected fail-closed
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
  // Entry 1 st_info byte: STB_GLOBAL (1 << 4) | STT_GNU_IFUNC (10) = 0x1a
  mutated[symtabOff + 24 + 4] = (1 << 4) | 10;
  return mutated;
}

async function runVerifyPackageSoGate({ soPath, manifest, elf, scratchDir, witnessBin, signer, liveReplay = true }) {
  const pubkeyHex = signer.publicKeyHex();
  const envelope = signBoundaryPackageEnvelope(signer, 0, manifest, "verify-so");
  const envPath = path.join(scratchDir, "lms-envelope.json");
  fs.writeFileSync(envPath, JSON.stringify(envelope, null, 2) + "\n");

  // Positive control 1: detached-envelope mode (honest offline: admitted=false, verified=false)
  const posRun = spawnSync(
    witnessBin,
    ["verify-package-so", "--so", soPath, "--manifest", envPath, "--lms-pubkey-hex", pubkeyHex],
    { encoding: "utf8" },
  );
  assert.equal(posRun.status, 0, `verify-package-so positive failed: ${posRun.stdout}\n${posRun.stderr}`);
  const posVerdict = JSON.parse(posRun.stdout);
  assert.equal(posVerdict.status, "format_validated_unreplayed");
  assert.equal(posVerdict.admitted, false);
  assert.equal(posVerdict.verified, false);
  assert.equal(posVerdict.live_replayed, false);
  assert.equal(posVerdict.unverified_text_bytes, 0);
  assert.equal(posVerdict.trailing_padding_bytes, 0);
  assert.equal(posVerdict.wx_clean, true);
  assert.equal(posVerdict.dt_needed_count, 0);
  assert.equal(posVerdict.exec_pt_load_count, 1);
  assert.equal(posVerdict.static_only_no_dlopen, true);
  assert.equal(posVerdict.so_blake3, manifest.so_blake3);
  assert.equal(posVerdict.artifact_blake3, manifest.text_blake3);

  // Positive control 2: multi-symbol --symbol-receipts mode binding all exported .dynsym symbols
  const disclosure = loadWitnessSelfDisclosure(witnessBin);
  const symBundle = signSymbolReceiptBundle(signer, 3, envelope, manifest, disclosure);
  const symBundlePath = path.join(scratchDir, "symbol-receipts.json");
  fs.writeFileSync(symBundlePath, JSON.stringify(symBundle, null, 2) + "\n");
  const multiPosRun = spawnSync(
    witnessBin,
    [
      "verify-package-so",
      "--so", soPath,
      "--manifest", envPath,
      "--lms-pubkey-hex", pubkeyHex,
      "--symbol-receipts", symBundlePath,
    ],
    { encoding: "utf8" },
  );
  assert.equal(
    multiPosRun.status,
    0,
    `verify-package-so --symbol-receipts positive failed: ${multiPosRun.stdout}\n${multiPosRun.stderr}`,
  );
  const multiPosVerdict = JSON.parse(multiPosRun.stdout);
  assert.equal(multiPosVerdict.status, "offline_symbol_receipts_format_validated");
  assert.equal(multiPosVerdict.admitted, false);
  assert.equal(multiPosVerdict.verified, false);
  assert.equal(multiPosVerdict.verification_mode, "offline_lms_symbol_receipts_verified");
  assert.equal(multiPosVerdict.live_replayed, false);
  assert.equal(multiPosVerdict.independent_kernel_verified, false);
  assert.equal(multiPosVerdict.unverified_text_bytes, 0);
  assert.equal(multiPosVerdict.trailing_padding_bytes, 0);
  assert.equal(multiPosVerdict.symbol_receipts.exported_symbol_count, manifest.kernel_count);
  assert.equal(multiPosVerdict.symbol_receipts.verified_symbol_count, manifest.kernel_count);
  assert.equal(multiPosVerdict.symbol_receipts.all_exported_symbols_bound, true);
  assert.equal(multiPosVerdict.symbol_receipts.nanoda_stack_size_bytes, 8388608);

  // Negative control 0: --require-replayed MUST fail closed (never fabricates live_replayed=true)
  const reqReplayRun = spawnSync(
    witnessBin,
    [
      "verify-package-so",
      "--so", soPath,
      "--manifest", envPath,
      "--lms-pubkey-hex", pubkeyHex,
      "--symbol-receipts", symBundlePath,
      "--require-replayed",
    ],
    { encoding: "utf8" },
  );
  assert.notEqual(reqReplayRun.status, 0, "--require-replayed MUST fail closed");
  assert.match(`${reqReplayRun.stdout}\n${reqReplayRun.stderr}`, /E_WITNESS_LIVE_REPLAY_REQUIRED/);

  // Negative control 1: 1-bit tamper in PF_X executable bytes
  const tamperedPath = path.join(scratchDir, "libnoble_crypto_tampered.so");
  const tamperedElf = new Uint8Array(elf);
  tamperedElf[0x1000] ^= 0x01;
  fs.writeFileSync(tamperedPath, tamperedElf);
  const negRun = spawnSync(
    witnessBin,
    ["verify-package-so", "--so", tamperedPath, "--manifest", envPath, "--lms-pubkey-hex", pubkeyHex],
    { encoding: "utf8" },
  );
  assert.notEqual(negRun.status, 0, "1-bit tampered .so MUST be rejected!");
  const negOut = `${negRun.stdout}\n${negRun.stderr}`;
  assert.match(negOut, /E_WITNESS_SO_DIGEST_MISMATCH/, `Expected E_WITNESS_SO_DIGEST_MISMATCH, got: ${negOut}`);

  // Negative control 1b: 1-bit PF_X tamper EVEN IF outer envelope & bundle header are re-signed
  const tamperedText = tamperedElf.subarray(0x1000, 0x1000 + manifest.text_len_bytes);
  const tamperedManifest = {
    ...manifest,
    so_blake3: blake3Hex(tamperedElf),
    text_blake3: blake3Hex(tamperedText),
  };
  const tamperedEnv = signBoundaryPackageEnvelope(signer, 4, tamperedManifest, "tamper-resigned");
  const tamperedEnvPath = path.join(scratchDir, "lms-envelope-tampered.json");
  fs.writeFileSync(tamperedEnvPath, JSON.stringify(tamperedEnv, null, 2) + "\n");
  const tamperedBundle = signSymbolReceiptBundle(signer, 5, tamperedEnv, tamperedManifest, disclosure, symBundle.symbols);
  const tamperedBundlePath = path.join(scratchDir, "symbol-receipts-tampered.json");
  fs.writeFileSync(tamperedBundlePath, JSON.stringify(tamperedBundle, null, 2) + "\n");
  const negSymTamper = spawnSync(
    witnessBin,
    [
      "verify-package-so",
      "--so", tamperedPath,
      "--manifest", tamperedEnvPath,
      "--lms-pubkey-hex", pubkeyHex,
      "--symbol-receipts", tamperedBundlePath,
    ],
    { encoding: "utf8" },
  );
  assert.notEqual(negSymTamper.status, 0, "Re-signed tampered PF_X slice MUST fail symbol receipt binding");
  assert.match(`${negSymTamper.stdout}\n${negSymTamper.stderr}`, /E_WITNESS_SYMBOL_RECEIPT_MISMATCH/);

  // Negative control 1c: missing 1 of 9 symbol receipts -> E_WITNESS_SYMBOL_RECEIPT_MISSING
  const missingBundle = signSymbolReceiptBundle(
    signer, 6, envelope, manifest, disclosure, symBundle.symbols.slice(0, -1),
  );
  const missingBundlePath = path.join(scratchDir, "symbol-receipts-missing.json");
  fs.writeFileSync(missingBundlePath, JSON.stringify(missingBundle, null, 2) + "\n");
  const negMissing = spawnSync(
    witnessBin,
    [
      "verify-package-so",
      "--so", soPath,
      "--manifest", envPath,
      "--lms-pubkey-hex", pubkeyHex,
      "--symbol-receipts", missingBundlePath,
    ],
    { encoding: "utf8" },
  );
  assert.notEqual(negMissing.status, 0, "Missing symbol receipt MUST fail closed");
  assert.match(`${negMissing.stdout}\n${negMissing.stderr}`, /E_WITNESS_SYMBOL_RECEIPT_MISSING/);

  // Negative control 1d: nanoda_stack_size_bytes != 8_388_608 -> E_RELEASE_RECEIPT_STACK_LIMIT
  const badStackEntries = structuredClone(symBundle.symbols);
  badStackEntries[0].release_receipt.nanoda_stack_size_bytes = 4194304;
  badStackEntries[0].release_receipt.receipt_blake3 = computeV2ReceiptDigest(badStackEntries[0].release_receipt);
  badStackEntries[0].release_receipt_blake3 = badStackEntries[0].release_receipt.receipt_blake3;
  const badStackBundle = signSymbolReceiptBundle(signer, 7, envelope, manifest, disclosure, badStackEntries);
  const badStackPath = path.join(scratchDir, "symbol-receipts-bad-stack.json");
  fs.writeFileSync(badStackPath, JSON.stringify(badStackBundle, null, 2) + "\n");
  const negBadStack = spawnSync(
    witnessBin,
    [
      "verify-package-so",
      "--so", soPath,
      "--manifest", envPath,
      "--lms-pubkey-hex", pubkeyHex,
      "--symbol-receipts", badStackPath,
    ],
    { encoding: "utf8" },
  );
  assert.notEqual(negBadStack.status, 0, "Bad nanoda stack size MUST fail closed");
  assert.match(`${negBadStack.stdout}\n${negBadStack.stderr}`, /E_RELEASE_RECEIPT_STACK_LIMIT/);

  // Negative control 1e: independent_kernel_verified == false -> E_WITNESS_SYMBOL_RECEIPT_UNVERIFIED
  const unverEntries = structuredClone(symBundle.symbols);
  unverEntries[0].independent_kernel_verified = false;
  const unverBundle = signSymbolReceiptBundle(signer, 8, envelope, manifest, disclosure, unverEntries);
  const unverPath = path.join(scratchDir, "symbol-receipts-unverified.json");
  fs.writeFileSync(unverPath, JSON.stringify(unverBundle, null, 2) + "\n");
  const negUnver = spawnSync(
    witnessBin,
    [
      "verify-package-so",
      "--so", soPath,
      "--manifest", envPath,
      "--lms-pubkey-hex", pubkeyHex,
      "--symbol-receipts", unverPath,
    ],
    { encoding: "utf8" },
  );
  assert.notEqual(negUnver.status, 0, "independent_kernel_verified=false MUST fail closed");
  assert.match(`${negUnver.stdout}\n${negUnver.stderr}`, /E_WITNESS_SYMBOL_RECEIPT_UNVERIFIED/);

  // Negative control 1f: wrong trust_model -> E_RELEASE_RECEIPT_TRUST_MODEL
  const badTrustEntries = structuredClone(symBundle.symbols);
  badTrustEntries[0].release_receipt.trust_model = "unpinned-dev";
  badTrustEntries[0].release_receipt.receipt_blake3 = computeV2ReceiptDigest(badTrustEntries[0].release_receipt);
  badTrustEntries[0].release_receipt_blake3 = badTrustEntries[0].release_receipt.receipt_blake3;
  const badTrustBundle = signSymbolReceiptBundle(signer, 9, envelope, manifest, disclosure, badTrustEntries);
  const badTrustPath = path.join(scratchDir, "symbol-receipts-bad-trust.json");
  fs.writeFileSync(badTrustPath, JSON.stringify(badTrustBundle, null, 2) + "\n");
  const negBadTrust = spawnSync(
    witnessBin,
    [
      "verify-package-so",
      "--so", soPath,
      "--manifest", envPath,
      "--lms-pubkey-hex", pubkeyHex,
      "--symbol-receipts", badTrustPath,
    ],
    { encoding: "utf8" },
  );
  assert.notEqual(negBadTrust.status, 0, "Wrong trust_model MUST fail closed");
  assert.match(`${negBadTrust.stdout}\n${negBadTrust.stderr}`, /E_RELEASE_RECEIPT_TRUST_MODEL/);

  // Negative control 2: .dynsym STT_GNU_IFUNC tamper
  const ifuncElf = patchFirstSymbolToIfunc(elf);
  const ifuncPath = path.join(scratchDir, "libnoble_crypto_ifunc.so");
  fs.writeFileSync(ifuncPath, ifuncElf);

  // 2a. Un-resigned IFUNC tamper rejected by verify-package-so with E_WITNESS_SO_DIGEST_MISMATCH
  const ifuncUnresignedRun = spawnSync(
    witnessBin,
    ["verify-package-so", "--so", ifuncPath, "--manifest", envPath, "--lms-pubkey-hex", pubkeyHex],
    { encoding: "utf8" },
  );
  assert.notEqual(ifuncUnresignedRun.status, 0, "Un-resigned .dynsym IFUNC tamper MUST be rejected!");
  assert.match(`${ifuncUnresignedRun.stdout}\n${ifuncUnresignedRun.stderr}`, /E_WITNESS_SO_DIGEST_MISMATCH/);

  // 2b. Independent ELF64 cross-verifier rejects STT_GNU_IFUNC even if re-signed
  assert.throws(
    () => verifySoMatchesLeanProofs(ifuncElf, manifest),
    /E_ELF_FORBIDDEN_IFUNC/,
  );

  // 2c. Re-signed IFUNC .so checked against noble-witness-check (hard-enforced once P1-3 lands)
  const ifuncManifest = { ...manifest, so_blake3: blake3Hex(ifuncElf) };
  const ifuncEnvPath = path.join(scratchDir, "lms-envelope-ifunc.json");
  fs.writeFileSync(
    ifuncEnvPath,
    JSON.stringify(signBoundaryPackageEnvelope(signer, 2, ifuncManifest, "ifunc-neg"), null, 2) + "\n",
  );
  const ifuncSignedRun = spawnSync(
    witnessBin,
    ["verify-package-so", "--so", ifuncPath, "--manifest", ifuncEnvPath, "--lms-pubkey-hex", pubkeyHex],
    { encoding: "utf8" },
  );
  const ifuncSignedOut = `${ifuncSignedRun.stdout}\n${ifuncSignedRun.stderr}`;
  assert.notEqual(
    ifuncSignedRun.status,
    0,
    `Re-signed STT_GNU_IFUNC .so MUST be rejected by noble-witness-check, got exit 0: ${ifuncSignedOut}`,
  );
  assert.match(
    ifuncSignedOut,
    /E_WITNESS_ELF_IFUNC_FORBIDDEN/,
    `Expected E_WITNESS_ELF_IFUNC_FORBIDDEN for re-signed IFUNC .so, got: ${ifuncSignedOut}`,
  );
  const ifuncRejectedByWitnessCheck = true;
  const ifuncWitnessErrorCode = "E_WITNESS_ELF_IFUNC_FORBIDDEN";

  // Positive control 3 + Live Replay Negative Controls: per-symbol byte-identity `rfl`
  // Option B transport smoke replay across ALL 9 exported `.dynsym` symbols of libnoble_crypto.so
  // (`nanoda_bin` strict 8 MiB + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`),
  // distinct from the full per-module semantic triple-kernel proofs in `verification/gpu-lower/proofs/`.
  let liveReplayedVerdict = null;
  let liveReplayNegativeControls = null;
  let liveBundlePath = null;
  let liveExportsDir = null;
  if (liveReplay) {
    const leanDir = findPinnedLeanBinDir();
    const leanWorkDir = path.join(scratchDir, "live-replay-lean");
    liveExportsDir = path.join(scratchDir, "live-replay-exports");
    fs.mkdirSync(leanWorkDir, { recursive: true });
    fs.mkdirSync(liveExportsDir, { recursive: true });

    const perSymbolExports = await Promise.all(
      manifest.symbols.map((sym) => {
        const codeBytes = elf.subarray(sym.vaddr, sym.vaddr + sym.size_bytes);
        assert.equal(blake3Hex(codeBytes), sym.artifact_blake3, `${sym.name} PF_X slice mismatch`);
        const specId = blake3Hex(Buffer.from(`spec:${sym.name}:${sym.nssa_blake3}`));
        const candSsa = sym.nssa_blake3;
        return exportLeanSymbolOptBAsync({
          leanWorkDir,
          exportsDir: liveExportsDir,
          sym,
          codeBytes,
          envelope,
          specId,
          candidateSsaBlake3: candSsa,
          leanDir,
        });
      }),
    );

    const liveBundle = signLiveReplaySymbolReceiptBundle(
      signer,
      10,
      envelope,
      manifest,
      disclosure,
      perSymbolExports,
    );
    liveBundlePath = path.join(scratchDir, "live-symbol-receipts.json");
    fs.writeFileSync(liveBundlePath, JSON.stringify(liveBundle, null, 2) + "\n");

    const livePosRun = spawnSync(
      witnessBin,
      [
        "verify-package-so",
        "--so", soPath,
        "--manifest", envPath,
        "--lms-pubkey-hex", pubkeyHex,
        "--symbol-receipts", liveBundlePath,
        "--symbol-exports-dir", liveExportsDir,
        "--require-replayed",
      ],
      { encoding: "utf8" },
    );
    assert.equal(
      livePosRun.status,
      0,
      `verify-package-so --require-replayed positive failed: ${livePosRun.stdout}\n${livePosRun.stderr}`,
    );
    liveReplayedVerdict = JSON.parse(livePosRun.stdout);
    assert.equal(liveReplayedVerdict.status, "verified_live_replayed");
    assert.equal(liveReplayedVerdict.admitted, true);
    assert.equal(liveReplayedVerdict.verified, true);
    assert.equal(liveReplayedVerdict.live_replayed, true);
    assert.equal(liveReplayedVerdict.independent_kernel_verified, true);
    assert.equal(liveReplayedVerdict.verification_mode, "live_option_b_dual_kernel_replayed");
    assert.equal(liveReplayedVerdict.unverified_text_bytes, 0);
    assert.equal(liveReplayedVerdict.trailing_padding_bytes, 0);
    assert.equal(liveReplayedVerdict.wx_clean, true);
    assert.equal(liveReplayedVerdict.dt_needed_count, 0);
    assert.equal(liveReplayedVerdict.symbol_receipts.exported_symbol_count, manifest.kernel_count);
    assert.equal(liveReplayedVerdict.symbol_receipts.verified_symbol_count, manifest.kernel_count);
    assert.equal(liveReplayedVerdict.symbol_receipts.all_exported_symbols_bound, true);
    assert.equal(liveReplayedVerdict.symbol_receipts.live_replayed, true);
    assert.equal(liveReplayedVerdict.symbol_receipts.nanoda_stack_size_bytes, 8388608);
    assert.equal(
      liveReplayedVerdict.symbol_receipts.pinned_kernel_sha256s.nanoda_sha256,
      disclosure.pinned_toolchain.nanoda_sha256,
    );
    assert.equal(
      liveReplayedVerdict.symbol_receipts.pinned_kernel_sha256s.con_ron_sha256,
      disclosure.pinned_toolchain.con_ron_sha256,
    );
    for (const symVerdict of liveReplayedVerdict.symbol_receipts.symbols) {
      assert.equal(symVerdict.live_replayed, true);
      assert.ok(symVerdict.con_ron_declarations_checked > 0);
      assert.ok(symVerdict.nanoda_declarations_checked > 0);
      assert.equal(symVerdict.leanchecker_paranoid_passed, true);
    }

    // Live negative 1: path traversal `..` in option_b_export.ndjson_path -> E_WITNESS_EXPORT_PATH_FORBIDDEN
    const travEntries = structuredClone(liveBundle.symbols);
    travEntries[0].option_b_export.ndjson_path = "../live-replay-exports/" + travEntries[0].option_b_export.ndjson_path;
    const travBundle = signSymbolReceiptBundle(signer, 11, envelope, manifest, disclosure, travEntries);
    const travBundlePath = path.join(scratchDir, "live-symbol-receipts-traversal.json");
    fs.writeFileSync(travBundlePath, JSON.stringify(travBundle, null, 2) + "\n");
    const negTrav = spawnSync(
      witnessBin,
      [
        "verify-package-so",
        "--so", soPath,
        "--manifest", envPath,
        "--lms-pubkey-hex", pubkeyHex,
        "--symbol-receipts", travBundlePath,
        "--symbol-exports-dir", liveExportsDir,
        "--require-replayed",
      ],
      { encoding: "utf8" },
    );
    assert.notEqual(negTrav.status, 0, "Path traversal export MUST fail closed");
    assert.match(`${negTrav.stdout}\n${negTrav.stderr}`, /E_WITNESS_EXPORT_PATH_FORBIDDEN/);

    // Live negative 2: 1-bit tamper in NDJSON export -> E_WITNESS_LIVE_REPLAY_FAILED
    const firstNdjsonName = liveBundle.symbols[0].option_b_export.ndjson_path;
    const firstNdjsonBytes = new Uint8Array(fs.readFileSync(path.join(liveExportsDir, firstNdjsonName)));
    firstNdjsonBytes[12] ^= 0x01;
    const tamperedNdjsonName = "tampered_first.ndjson";
    fs.writeFileSync(path.join(liveExportsDir, tamperedNdjsonName), firstNdjsonBytes);
    const tamNdEntries = structuredClone(liveBundle.symbols);
    tamNdEntries[0].option_b_export.ndjson_path = tamperedNdjsonName;
    const tamNdBundle = signSymbolReceiptBundle(signer, 12, envelope, manifest, disclosure, tamNdEntries);
    const tamNdBundlePath = path.join(scratchDir, "live-symbol-receipts-ndjson-tamper.json");
    fs.writeFileSync(tamNdBundlePath, JSON.stringify(tamNdBundle, null, 2) + "\n");
    const negNdTamper = spawnSync(
      witnessBin,
      [
        "verify-package-so",
        "--so", soPath,
        "--manifest", envPath,
        "--lms-pubkey-hex", pubkeyHex,
        "--symbol-receipts", tamNdBundlePath,
        "--symbol-exports-dir", liveExportsDir,
        "--require-replayed",
      ],
      { encoding: "utf8" },
    );
    assert.notEqual(negNdTamper.status, 0, "1-bit NDJSON tamper MUST fail closed");
    assert.match(`${negNdTamper.stdout}\n${negNdTamper.stderr}`, /E_WITNESS_LIVE_REPLAY_FAILED/);

    // Live negative 3: unpinned --nanoda-bin (wrong binary SHA-256) -> E_WITNESS_UNPINNED_KERNEL
    const negUnpinned = spawnSync(
      witnessBin,
      [
        "verify-package-so",
        "--so", soPath,
        "--manifest", envPath,
        "--lms-pubkey-hex", pubkeyHex,
        "--symbol-receipts", liveBundlePath,
        "--symbol-exports-dir", liveExportsDir,
        "--nanoda-bin", path.join(leanDir, "con-ron"),
        "--require-replayed",
      ],
      { encoding: "utf8" },
    );
    assert.notEqual(negUnpinned.status, 0, "Unpinned --nanoda-bin MUST fail closed");
    assert.match(`${negUnpinned.stdout}\n${negUnpinned.stderr}`, /E_WITNESS_UNPINNED_KERNEL/);

    liveReplayNegativeControls = {
      export_path_traversal_rejected: true,
      export_path_traversal_error_code: "E_WITNESS_EXPORT_PATH_FORBIDDEN",
      ndjson_one_bit_tamper_rejected: true,
      ndjson_one_bit_tamper_error_code: "E_WITNESS_LIVE_REPLAY_FAILED",
      unpinned_kernel_binary_rejected: true,
      unpinned_kernel_binary_error_code: "E_WITNESS_UNPINNED_KERNEL",
    };
  }

  return {
    schema: "noble-crypto-so-verify-package-receipt/v1",
    passed: true,
    live_replay_scope: OPTION_B_SMOKE_REPLAY_SCOPE,
    positive_verdict: posVerdict,
    multisymbol_admitted_verdict: multiPosVerdict,
    live_replayed_verdict: liveReplayedVerdict,
    artifacts: {
      envPath,
      symBundlePath,
      liveBundlePath,
      liveExportsDir,
      pubkeyHex,
    },
    negative_controls: {
      require_replayed_rejected: true,
      require_replayed_error_code: "E_WITNESS_LIVE_REPLAY_REQUIRED",
      missing_symbol_receipt_rejected: true,
      missing_symbol_receipt_error_code: "E_WITNESS_SYMBOL_RECEIPT_MISSING",
      one_bit_pf_x_tamper_rejected: true,
      one_bit_pf_x_error_code: "E_WITNESS_SO_DIGEST_MISMATCH",
      resigned_symbol_slice_tamper_rejected: true,
      resigned_symbol_slice_error_code: "E_WITNESS_SYMBOL_RECEIPT_MISMATCH",
      bad_nanoda_stack_rejected: true,
      bad_nanoda_stack_error_code: "E_RELEASE_RECEIPT_STACK_LIMIT",
      unverified_receipt_flag_rejected: true,
      unverified_receipt_flag_error_code: "E_WITNESS_SYMBOL_RECEIPT_UNVERIFIED",
      wrong_trust_model_rejected: true,
      wrong_trust_model_error_code: "E_RELEASE_RECEIPT_TRUST_MODEL",
      dynsym_ifunc_unresigned_rejected: true,
      dynsym_ifunc_elf_auditor_rejected: true,
      dynsym_ifunc_resigned_witness_check_rejected: ifuncRejectedByWitnessCheck,
      dynsym_ifunc_resigned_witness_check_error_code: ifuncWitnessErrorCode,
      ...(liveReplayNegativeControls ?? {}),
    },
  };
}

function runVerifyNpkgGate({
  soPath,
  manifestPath,
  manifest,
  envPath,
  symBundlePath,
  liveBundlePath,
  liveExportsDir,
  pubkeyHex,
  scratchDir,
  witnessBin,
  liveReplay = true,
}) {
  const pubkeyJsonPath = path.join(scratchDir, "lms-pubkey.json");
  fs.writeFileSync(pubkeyJsonPath, JSON.stringify({ lms_pubkey_hex: pubkeyHex }, null, 2) + "\n");

  // 1. Pack static self-contained .npkg (witness=9-symbol offline receipts, approval=LMS envelope)
  const staticNpkg = packLibNobleCryptoNpkg({
    soPath,
    manifestPath,
    witnessPath: symBundlePath,
    approvalPath: envPath,
    outPath: path.join(scratchDir, "libnoble_crypto_static.npkg"),
  });

  const staticRun = spawnSync(
    witnessBin,
    ["verify-npkg", "--npkg", staticNpkg.npkgPath, "--pubkey-json", pubkeyJsonPath],
    { encoding: "utf8" },
  );
  assert.equal(staticRun.status, 0, `verify-npkg static positive failed: ${staticRun.stdout}\n${staticRun.stderr}`);
  const staticVerdict = JSON.parse(staticRun.stdout);
  assert.equal(staticVerdict.schema, "noble-witness-check-npkg/v1");
  assert.equal(staticVerdict.status, "verified_static_unreplayed");
  assert.equal(staticVerdict.admitted, true);
  assert.equal(staticVerdict.verified, true);
  assert.equal(staticVerdict.live_replayed, false);
  assert.equal(staticVerdict.unverified_text_bytes, 0);
  assert.equal(staticVerdict.wx_clean, true);
  assert.equal(staticVerdict.npkg_blake3, staticNpkg.npkgBlake3);
  assert.equal(staticVerdict.abi_id, manifest.abi_id);
  assert.equal(staticVerdict.so_blake3, manifest.so_blake3);
  assert.equal(staticVerdict.exec_text_blake3, manifest.text_blake3);
  assert.equal(staticVerdict.exported_symbol_count, manifest.kernel_count);
  assert.equal(staticVerdict.verified_symbol_count, manifest.kernel_count);

  // Negative control: static .npkg with --require-replayed MUST fail closed
  const reqReplayNeg = spawnSync(
    witnessBin,
    ["verify-npkg", "--npkg", staticNpkg.npkgPath, "--pubkey-json", pubkeyJsonPath, "--require-replayed"],
    { encoding: "utf8" },
  );
  assert.notEqual(reqReplayNeg.status, 0, "verify-npkg --require-replayed on static .npkg MUST fail closed");
  assert.match(`${reqReplayNeg.stdout}\n${reqReplayNeg.stderr}`, /E_WITNESS_LIVE_REPLAY_REQUIRED/);

  // 2. Pack primary self-contained libnoble_crypto.npkg (with live Option B receipts when liveReplay=true)
  const primaryNpkg = packLibNobleCryptoNpkg({
    soPath,
    manifestPath,
    witnessPath: liveReplay && liveBundlePath ? liveBundlePath : symBundlePath,
    approvalPath: envPath,
    outPath: path.join(scratchDir, "libnoble_crypto.npkg"),
  });

  let liveVerdict = null;
  if (liveReplay) {
    const liveRun = spawnSync(
      witnessBin,
      [
        "verify-npkg",
        "--npkg", primaryNpkg.npkgPath,
        "--pubkey-json", pubkeyJsonPath,
        "--symbol-exports-dir", liveExportsDir,
        "--require-replayed",
      ],
      { encoding: "utf8" },
    );
    assert.equal(
      liveRun.status,
      0,
      `verify-npkg --require-replayed positive failed: ${liveRun.stdout}\n${liveRun.stderr}`,
    );
    liveVerdict = JSON.parse(liveRun.stdout);
    assert.equal(liveVerdict.schema, "noble-witness-check-npkg/v1");
    assert.equal(liveVerdict.status, "verified_live_replayed");
    assert.equal(liveVerdict.admitted, true);
    assert.equal(liveVerdict.verified, true);
    assert.equal(liveVerdict.live_replayed, true);
    assert.equal(liveVerdict.independent_kernel_verified, true);
    assert.equal(liveVerdict.unverified_text_bytes, 0);
    assert.equal(liveVerdict.wx_clean, true);
    assert.equal(liveVerdict.npkg_blake3, primaryNpkg.npkgBlake3);
    assert.equal(liveVerdict.abi_id, manifest.abi_id);
    assert.equal(liveVerdict.so_blake3, manifest.so_blake3);
    assert.equal(liveVerdict.exec_text_blake3, manifest.text_blake3);
    assert.equal(liveVerdict.exported_symbol_count, manifest.kernel_count);
    assert.equal(liveVerdict.verified_symbol_count, manifest.kernel_count);
  }

  // Negative control: 1-bit tamper in primary .npkg exec_text MUST fail closed
  const tamperedNpkgPath = path.join(scratchDir, "libnoble_crypto_tampered.npkg");
  const tamperedBytes = new Uint8Array(primaryNpkg.npkgBytes);
  tamperedBytes[primaryNpkg.packInfo.exec_text_off] ^= 0x01;
  fs.writeFileSync(tamperedNpkgPath, tamperedBytes);
  const negTamper = spawnSync(
    witnessBin,
    ["verify-npkg", "--npkg", tamperedNpkgPath, "--pubkey-json", pubkeyJsonPath],
    { encoding: "utf8" },
  );
  assert.notEqual(negTamper.status, 0, "1-bit tampered .npkg MUST be rejected by verify-npkg");
  const negTamperOut = `${negTamper.stdout}\n${negTamper.stderr}`;
  assert.match(negTamperOut, /E_NPKG_|E_WITNESS_/);

  return {
    schema: "noble-crypto-npkg-verify-receipt/v1",
    passed: true,
    npkg_path: primaryNpkg.npkgPath,
    npkg_blake3: primaryNpkg.npkgBlake3,
    npkg_size_bytes: primaryNpkg.npkgBytes.length,
    static_verdict: staticVerdict,
    live_replayed_verdict: liveVerdict,
    negative_controls: {
      require_replayed_on_static_rejected: true,
      one_bit_exec_text_tamper_rejected: true,
    },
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
  assert.ok(receipt.total_live_calls >= 9500, `expected >= 9500 live calls, got ${receipt.total_live_calls}`);
  assert.equal(receipt.mismatches, 0);
  assert.equal(receipt.sigsegv, 0);
  assert.equal(receipt.callee_saved_clobbers, 0);
  assert.equal(receipt.canary_violations, 0);
  assert.ok(receipt.negative_controls_passed > 0);
  assert.equal(receipt.stack_poison_pattern, "0xA5A5A5A5DEADBEEF");
  return receipt;
}

// ---------------------------------------------------------------------------
// CLI Entrypoint
// ---------------------------------------------------------------------------
const args = process.argv.slice(2);
let stage = "all";
let soDir = null;
let outJson = null;
let liveReplay = true;
for (let i = 0; i < args.length; i++) {
  if (args[i] === "--stage" && args[i + 1]) stage = args[++i];
  else if (args[i] === "--so-dir" && args[i + 1]) soDir = args[++i];
  else if (args[i] === "--out-json" && args[i + 1]) outJson = args[++i];
  else if (args[i] === "--live-replay") liveReplay = true;
  else if (args[i] === "--no-live-replay") liveReplay = false;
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
    const verdict = await runVerifyPackageSoGate({ soPath, manifest, elf, scratchDir, witnessBin, signer, liveReplay });
    const payload = JSON.stringify(verdict, null, 2) + "\n";
    if (outJson) {
      fs.mkdirSync(path.dirname(outJson), { recursive: true });
      fs.writeFileSync(outJson, payload);
    }
    process.stdout.write(payload);
    process.exit(0);
  }

  // Full 6-gate E2E run
  runParserNegativeControls();
  const { soPath, manifestPath, manifest, elf, npkgPath, npkgBytes, npkgBlake3 } = buildLibNobleCrypto(scratchDir);
  assert.ok(npkgPath && fs.existsSync(npkgPath), "buildLibNobleCrypto must emit libnoble_crypto.npkg by default");
  assert.equal(blake3Hex(npkgBytes), npkgBlake3);
  assert.equal(manifest.kernel_count, 14);
  assert.equal(manifest.text_len_bytes, 12967, "Wave 20 14-kernel PF_X text must equal 12,967 B");
  assert.equal(manifest.max_stack_bound_bytes, 264, "Wave 20 max stack bound must equal 264 B");
  assert.equal(manifest.unverified_rx_bytes, 0);
  assert.equal(manifest.inter_symbol_padding_bytes, 0);
  assert.equal(manifest.trailing_padding_bytes, 0);
  for (const sym of manifest.symbols) {
    const proved = extractLeanStaticStackBound(
      path.join(REPO_ROOT, sym.lean_proof),
      sym.lean_prog,
      sym.lean_plan ?? null,
    );
    assert.equal(sym.stack_bound_bytes, proved, `${sym.name} stack bound mismatch`);
    assert.ok(sym.stack_bound_bytes >= proved);
  }
  const chachaSym = manifest.symbols.find((s) => s.name === "noble_chacha20_block");
  assert.equal(chachaSym.size_bytes, 534, "noble_chacha20_block size must equal 534 B");
  assert.equal(chachaSym.stack_bound_bytes, 72, "noble_chacha20_block stack bound must equal proved 72 B");
  const polySym = manifest.symbols.find((s) => s.name === "noble_poly1305_mac");
  assert.equal(polySym.size_bytes, 454, "noble_poly1305_mac size must equal 454 B");
  assert.equal(polySym.stack_bound_bytes, 72, "noble_poly1305_mac stack bound must equal proved 72 B");
  assert.equal(
    polySym.artifact_blake3,
    "5b6bd963acf8d62625898b476470d399ccfa0fc48e4d9dd7081526e9917203e9",
    "noble_poly1305_mac artifact BLAKE3 must match proved poly1305FastChunks",
  );
  const kemNttSym = manifest.symbols.find((s) => s.name === "noble_mlkem1024_ntt");
  assert.equal(kemNttSym.size_bytes, 1846, "noble_mlkem1024_ntt size must equal 1,846 B");
  assert.equal(kemNttSym.stack_bound_bytes, 8, "noble_mlkem1024_ntt stack bound must equal proved 8 B");
  assert.equal(
    kemNttSym.artifact_blake3,
    "bb5acc27bef7f3c66466011a556898eb845b4fa56cf3ff33fae7f74c27387871",
    "noble_mlkem1024_ntt artifact BLAKE3 must match proved mlkem1024NttAvx2Chunks",
  );
  const dsaNttSym = manifest.symbols.find((s) => s.name === "noble_mldsa87_ntt");
  assert.equal(dsaNttSym.size_bytes, 2021, "noble_mldsa87_ntt size must equal 2,021 B");
  assert.equal(dsaNttSym.stack_bound_bytes, 8, "noble_mldsa87_ntt stack bound must equal proved 8 B");
  assert.equal(
    dsaNttSym.artifact_blake3,
    "249dea12136df8736c033d91b2def745e2bd2e6b2362e10fe0914a2221414cda",
    "noble_mldsa87_ntt artifact BLAKE3 must match proved mlDsa87NttAvx2Chunks",
  );
  const sha3Sym = manifest.symbols.find((s) => s.name === "noble_sha3_sponge_absorb_pad");
  assert.equal(sha3Sym.size_bytes, 246, "noble_sha3_sponge_absorb_pad size must equal 246 B");
  assert.equal(sha3Sym.stack_bound_bytes, 8, "noble_sha3_sponge_absorb_pad stack bound must equal proved 8 B");
  const aeadSealSym = manifest.symbols.find((s) => s.name === "noble_aead_chacha20_poly1305_seal");
  assert.equal(aeadSealSym.size_bytes, 1673, "noble_aead_chacha20_poly1305_seal size must equal 1,673 B");
  assert.equal(aeadSealSym.stack_bound_bytes, 264, "noble_aead_chacha20_poly1305_seal stack bound must equal proved 264 B");
  const aeadOpenSym = manifest.symbols.find((s) => s.name === "noble_aead_chacha20_poly1305_open");
  assert.equal(aeadOpenSym.size_bytes, 1829, "noble_aead_chacha20_poly1305_open size must equal 1,829 B");
  assert.equal(aeadOpenSym.stack_bound_bytes, 264, "noble_aead_chacha20_poly1305_open stack bound must equal proved 264 B");
  const kemPipeSym = manifest.symbols.find((s) => s.name === "noble_mlkem1024_core_pipeline");
  assert.equal(kemPipeSym.size_bytes, 292, "noble_mlkem1024_core_pipeline size must equal 292 B");
  assert.equal(kemPipeSym.stack_bound_bytes, 176, "noble_mlkem1024_core_pipeline stack bound must equal proved 176 B");
  const dsaPipeSym = manifest.symbols.find((s) => s.name === "noble_mldsa87_verify_pipeline");
  assert.equal(dsaPipeSym.size_bytes, 244, "noble_mldsa87_verify_pipeline size must equal 244 B");
  assert.equal(dsaPipeSym.stack_bound_bytes, 176, "noble_mldsa87_verify_pipeline stack bound must equal proved 176 B");
  const blake3Sym = manifest.symbols.find((s) => s.name === "noble_blake3_compress");
  assert.ok(blake3Sym, "manifest must export noble_blake3_compress");
  assert.equal(blake3Sym.size_bytes, 427, "noble_blake3_compress size must equal 427 B");
  assert.equal(blake3Sym.stack_bound_bytes, 8, "noble_blake3_compress stack bound must equal proved 8 B");
  assert.equal(blake3Sym.vaddr, 0x1000 + 12540, "noble_blake3_compress must be appended right after 12,540 B prefix");
  assert.equal(blake3Sym.isa_required, "x86_64+avx2+avx512f+avx512vl");
  console.log(
    `[1/6] Built 14-kernel libnoble_crypto.npkg (${npkgBytes.length} B, blake3=${npkgBlake3.slice(0, 12)}) + libnoble_crypto.so (${elf.length} B, text=${manifest.text_len_bytes} B, unverified_rx=0 B, max_stack=${manifest.max_stack_bound_bytes} B)`,
  );

  const verifyGate = await runVerifyPackageSoGate({ soPath, manifest, elf, scratchDir, witnessBin, signer, liveReplay });
  const npkgVerifyGate = runVerifyNpkgGate({
    soPath,
    manifestPath,
    manifest,
    envPath: verifyGate.artifacts.envPath,
    symBundlePath: verifyGate.artifacts.symBundlePath,
    liveBundlePath: verifyGate.artifacts.liveBundlePath,
    liveExportsDir: verifyGate.artifacts.liveExportsDir,
    pubkeyHex: verifyGate.artifacts.pubkeyHex,
    scratchDir,
    witnessBin,
    liveReplay,
  });
  console.log(
    `[2/6] noble-witness-check verify-npkg (default self-contained .npkg) + verify-package-so POSITIVE PASS (${OPTION_B_SMOKE_REPLAY_SCOPE}):`,
  );
  console.log(JSON.stringify(npkgVerifyGate.live_replayed_verdict ?? npkgVerifyGate.static_verdict, null, 2));
  console.log(
    `[3/6] Fail-closed negative controls PASS (npkg_tamper=rejected, npkg_require_replayed=rejected, so_require_replayed=${verifyGate.negative_controls.require_replayed_error_code}, missing_receipt=${verifyGate.negative_controls.missing_symbol_receipt_error_code}, 1-bit_tamper=${verifyGate.negative_controls.one_bit_pf_x_error_code}/${verifyGate.negative_controls.resigned_symbol_slice_error_code}, bad_stack=${verifyGate.negative_controls.bad_nanoda_stack_error_code}, unverified_flag=${verifyGate.negative_controls.unverified_receipt_flag_error_code}, bad_trust=${verifyGate.negative_controls.wrong_trust_model_error_code}, ifunc=${verifyGate.negative_controls.dynsym_ifunc_resigned_witness_check_error_code})`,
  );

  const katsBin = compileNpkgZeroCopyKatsBin(scratchDir);
  const katReceipt = runNpkgZeroCopyKats({
    npkgPath: npkgVerifyGate.npkg_path,
    tamperTmpDir: scratchDir,
    scratchDir,
    katsBin,
  });
  console.log(
    `[4/6] Live AMD Zen 5 zero-copy mmap (.npkg via noble_npkg.h, ZERO dlopen) KATs PASS (all ${katReceipt.kernels_verified} kernels matched BLAKE3 + RFC 8439 + FIPS 202/203/204 + FO + DSA gate + SHA3 sponge absorb/pad; ${katReceipt.tamper_controls_checked} tamper controls rejected BEFORE mmap, 0 PROT_EXEC mmaps)`,
  );

  const fuzzReceipt = runZen5ProtNoneFuzz(soPath, scratchDir);
  console.log(
    `[5/6] Live AMD Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack ABI fuzz PASS (${fuzzReceipt.total_live_calls} calls, 0 mismatches, 0 SIGSEGV, 0 callee-saved clobbers, ${fuzzReceipt.negative_controls_passed} negative controls)`,
  );

  const irohBin = findIrohStoreBin();
  const irohReceipt = await runIrohHotSwapE2E({
    workDir: path.join(scratchDir, "iroh-e2e"),
    witnessBin,
    irohBin,
    signer,
    liveReplay,
  });
  console.log(
    `[6/6] Live noble-iroh-store QUIC (default --verify-mode npkg) + atomic .npkg hot-swap PASS (abi_id=${irohReceipt.abi_id}, rev1=${irohReceipt.rev1_npkg_blake3.slice(0, 12)} -> tamper rejected (${irohReceipt.tamper_error_code}) -> rev2=${irohReceipt.rev2_npkg_blake3.slice(0, 12)}, quic_candidates_seen=${irohReceipt.live_iroh_quic.quic_candidates_seen})`,
  );

  if (outJson) {
    fs.mkdirSync(path.dirname(outJson), { recursive: true });
    fs.writeFileSync(
      outJson,
      JSON.stringify(
        {
          manifest,
          verify_npkg_gate: npkgVerifyGate,
          verify_package_so_gate: verifyGate,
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
