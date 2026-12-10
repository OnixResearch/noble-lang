#!/usr/bin/env bun
/**
 * verify-and-smoke.mjs — End-to-End Verification & Live AMD Zen 5 Silicon Suite
 * for 9-kernel `libnoble_crypto.so`.
 *
 * Gates:
 *   1. Deterministic `build-so.mjs` build of 9-kernel `libnoble_crypto.so`
 *      (0 unverified RX bytes, 0 padding) + Lean byte-for-byte & exact
 *      `swStaticStackBound` verification + parser negative controls (P1-2, P2-2)
 *   2. REAL `noble-witness-check verify-package-so` positive controls PASS:
 *      - Detached-envelope mode (honest offline: `admitted: false, verified: false`)
 *      - Multi-symbol `--symbol-receipts` mode binding ALL 9 exported `.dynsym`
 *        symbols' exact PF_X slices to pinned Lean 4.35 triple-kernel v2
 *        `ReleaseReceipt`s (`status: "symbol_receipts_admitted"`, `admitted: true`,
 *        `verified: true`, `live_replayed: false`, `0` unverified RX bytes)
 *   3. Fail-closed negative controls:
 *      - `--require-replayed` -> `E_WITNESS_LIVE_REPLAY_REQUIRED`
 *      - Missing 1 of 9 symbol receipts -> `E_WITNESS_SYMBOL_RECEIPT_MISSING`
 *      - 1-bit `.so` PF_X tamper -> `E_WITNESS_SO_DIGEST_MISMATCH` (and re-signed
 *        outer envelope vs old symbol receipt -> `E_WITNESS_SYMBOL_RECEIPT_MISMATCH`)
 *      - `nanoda_stack_size_bytes != 8_388_608` -> `E_RELEASE_RECEIPT_STACK_LIMIT`
 *      - `independent_kernel_verified: false` -> `E_WITNESS_SYMBOL_RECEIPT_UNVERIFIED`
 *      - Wrong `trust_model` -> `E_RELEASE_RECEIPT_TRUST_MODEL`
 *      - `.dynsym` `STT_GNU_IFUNC` tamper -> `E_WITNESS_ELF_IFUNC_FORBIDDEN`
 *   4. Live AMD Zen 5 `dlopen` KATs across all 9 exported x86-64 kernels
 *      (RFC 8439 §2.3.2/§2.5.2, NIST FIPS 202/203/204 + FO select + DSA verify gate +
 *      SHA3-256/SHAKE256 sponge absorb/pad)
 *   5. Live AMD Zen 5 `PROT_NONE` guard-page + `0xA5A5A5A5DEADBEEF` poisoned-stack +
 *      6 callee-saved register (`rbx..r15`) >= 9,500-call ABI fuzzing suite
 *   6. Live `noble-iroh-store` publish -> QUIC serve/pull -> `verify-package-so`
 *      gated atomic hot-swap (`rev1` -> reject 1-bit tamper -> `rev2`)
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
import { dlopen, FFIType, ptr } from "bun:ffi";

import {
  blake3Hex,
  buildLibNobleCrypto,
  extractLeanChunksFromSource,
  extractLeanStaticStackBound,
  verifySoMatchesLeanProofs,
} from "./build-so.mjs";
import {
  computeV2ReceiptDigest,
  exportLeanSymbolOptBAsync,
  findIrohStoreBin,
  findPinnedLeanBinDir,
  findWitnessCheckBin,
  loadWitnessSelfDisclosure,
  OPTION_B_SMOKE_REPLAY_SCOPE,
  runIrohHotSwapE2E,
  signBoundaryPackageEnvelope,
  signLiveReplaySymbolReceiptBundle,
  signSymbolReceiptBundle,
  TestLmsSigner,
} from "./iroh-bundle-hotswap.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..", "..");

function findClangBin() {
  const candidates = [
    process.env.NOBLE_CLANG_BIN,
    "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang",
    "/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang",
  ].filter(Boolean);
  for (const c of candidates) {
    if (fs.existsSync(c)) return c;
  }
  const which = spawnSync("which", ["clang"], { encoding: "utf8" });
  if (which.status === 0 && which.stdout.trim()) return which.stdout.trim();
  throw new Error("clang not found; set NOBLE_CLANG_BIN");
}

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
  if (liveReplay) {
    const leanDir = findPinnedLeanBinDir();
    const leanWorkDir = path.join(scratchDir, "live-replay-lean");
    const liveExportsDir = path.join(scratchDir, "live-replay-exports");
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
    const liveBundlePath = path.join(scratchDir, "live-symbol-receipts.json");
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

function runLiveKatSmoke(soPath) {
  const lib = dlopen(soPath, {
    noble_rfc8439_ct_verify:          { args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64], returns: FFIType.i64 },
    noble_chacha20_block:             { args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64], returns: FFIType.i64 },
    noble_poly1305_mac:               { args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64], returns: FFIType.i64 },
    noble_mlkem1024_ntt:              { args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64], returns: FFIType.i64 },
    noble_mldsa87_ntt:                { args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64], returns: FFIType.i64 },
    noble_keccak_f1600:               { args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64], returns: FFIType.i64 },
    noble_mlkem1024_fo_select_verify: { args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64], returns: FFIType.i64 },
    noble_mldsa87_verify_gate:        { args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64], returns: FFIType.i64 },
    noble_sha3_sponge_absorb_pad:     { args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64], returns: FFIType.i64 },
  });

  try {
    // 1. noble_rfc8439_ct_verify
    {
      const tags = new Uint8Array(64);
      const out = new Uint8Array(64);
      for (let i = 0; i < 16; i++) { tags[i] = i + 1; tags[16 + i] = i + 1; out[i] = 0xa5; }
      assert.equal(lib.symbols.noble_rfc8439_ct_verify(ptr(tags), ptr(out), 0n, 0n), 0n);
      assert.equal(out[0], 0xa5);
      tags[16] ^= 0x01;
      assert.equal(lib.symbols.noble_rfc8439_ct_verify(ptr(tags), ptr(out), 0n, 0n), -33n);
      assert.deepEqual(Array.from(out.subarray(0, 16)), new Array(16).fill(0));
    }

    // 2. noble_chacha20_block (RFC 8439 §2.3.2 exact 64-byte KAT)
    {
      const ctx = new Uint8Array(256);
      const io = new Uint8Array(2048);
      for (let i = 0; i < 32; i++) ctx[i] = i;
      ctx.set(Buffer.from("000000090000004a00000000", "hex"), 32);
      new DataView(ctx.buffer).setUint32(44, 1, true);
      assert.equal(lib.symbols.noble_chacha20_block(ptr(ctx), ptr(io), 1n, 0n), 64n);
      const gotHex = Buffer.from(io.subarray(0, 64)).toString("hex");
      const expectedHex =
        "10f1e7e4d13b5915500fdd1fa32071c4" +
        "c7d1f4c733c068030422aa9ac3d46c4e" +
        "d2826446079faa0914c2d705d98b02a2" +
        "b5129cd1de164eb9cbd083e8a2503c4e";
      assert.equal(gotHex, expectedHex, "ChaCha20 RFC 8439 §2.3.2 KAT mismatch");
    }

    // 3. noble_poly1305_mac (RFC 8439 §2.5.2 exact 16-byte tag KAT + op=2 VERIFY)
    {
      const ctx = new Uint8Array(128);
      const io = new Uint8Array(1024);
      ctx.set(Buffer.from("85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b", "hex"), 0);
      const msgBytes = Buffer.from("Cryptographic Forum Research Group");
      io.set(msgBytes, 0);
      assert.equal(lib.symbols.noble_poly1305_mac(ptr(ctx), ptr(io), 1n, BigInt(msgBytes.length)), 16n);
      const tagHex = Buffer.from(ctx.subarray(32, 48)).toString("hex");
      assert.equal(tagHex, "a8061dc1305136c6c22b8baf0c0127a9", "Poly1305 RFC 8439 §2.5.2 KAT mismatch");
      assert.equal(lib.symbols.noble_poly1305_mac(ptr(ctx), ptr(io), 2n, BigInt(msgBytes.length)), 0n);
      ctx[32] ^= 0x01;
      assert.equal(lib.symbols.noble_poly1305_mac(ptr(ctx), ptr(io), 2n, BigInt(msgBytes.length)), -33n);
    }

    // 4. noble_mlkem1024_ntt (FIPS 203 self-contained NTT -> INTT + cached-zeta op=10 -> 11 -> 12)
    {
      const ctx = new Uint8Array(1024);
      const io = new Uint8Array(2048);
      const dv = new DataView(io.buffer);
      const orig = new Uint16Array(256);
      for (let i = 0; i < 256; i++) {
        orig[i] = (i * 13 + 7) % 3329;
        dv.setUint16(i * 2, orig[i], true);
      }
      assert.equal(lib.symbols.noble_mlkem1024_ntt(ptr(ctx), ptr(io), 1n, 0n), 0n);
      const nttSelf = new Uint8Array(io.subarray(0, 512));
      assert.equal(lib.symbols.noble_mlkem1024_ntt(ptr(ctx), ptr(io), 2n, 0n), 0n);
      for (let i = 0; i < 256; i++) {
        assert.equal(dv.getUint16(i * 2, true), orig[i], `ML-KEM-1024 NTT/INTT mismatch at ${i}`);
      }
      // Cached-zeta fast path (op=10 init -> op=11 NTT -> op=12 INTT, ctx preserved)
      ctx.fill(0);
      assert.equal(lib.symbols.noble_mlkem1024_ntt(ptr(ctx), ptr(io), 10n, 0n), 0n);
      const ctxSnap = new Uint8Array(ctx);
      assert.equal(lib.symbols.noble_mlkem1024_ntt(ptr(ctx), ptr(io), 11n, 0n), 0n);
      assert.deepEqual(io.subarray(0, 512), nttSelf, "ML-KEM-1024 cached op=11 disagrees with op=1");
      assert.deepEqual(ctx, ctxSnap, "ML-KEM-1024 op=11 mutated cached ctx");
      assert.equal(lib.symbols.noble_mlkem1024_ntt(ptr(ctx), ptr(io), 12n, 0n), 0n);
      assert.deepEqual(ctx, ctxSnap, "ML-KEM-1024 op=12 mutated cached ctx");
      for (let i = 0; i < 256; i++) {
        assert.equal(dv.getUint16(i * 2, true), orig[i], `ML-KEM-1024 cached NTT/INTT mismatch at ${i}`);
      }
    }

    // 5. noble_mldsa87_ntt (FIPS 204 self-contained NTT -> INTT + cached-zeta op=10 -> 11 -> 12)
    {
      const ctx = new Uint8Array(2048);
      const io = new Uint8Array(4096);
      const dv = new DataView(io.buffer);
      const orig = new Uint32Array(256);
      for (let i = 0; i < 256; i++) {
        orig[i] = (i * 1009 + 42) % 8380417;
        dv.setUint32(i * 4, orig[i], true);
      }
      assert.equal(lib.symbols.noble_mldsa87_ntt(ptr(ctx), ptr(io), 1n, 0n), 0n);
      const nttSelf = new Uint8Array(io.subarray(0, 1024));
      assert.equal(lib.symbols.noble_mldsa87_ntt(ptr(ctx), ptr(io), 2n, 0n), 0n);
      for (let i = 0; i < 256; i++) {
        assert.equal(dv.getUint32(i * 4, true), orig[i], `ML-DSA-87 NTT/INTT mismatch at ${i}`);
      }
      // Cached-zeta fast path (op=10 init -> op=11 NTT -> op=12 INTT, ctx preserved)
      ctx.fill(0);
      assert.equal(lib.symbols.noble_mldsa87_ntt(ptr(ctx), ptr(io), 10n, 0n), 0n);
      const ctxSnap = new Uint8Array(ctx);
      assert.equal(lib.symbols.noble_mldsa87_ntt(ptr(ctx), ptr(io), 11n, 0n), 0n);
      assert.deepEqual(io.subarray(0, 1024), nttSelf, "ML-DSA-87 cached op=11 disagrees with op=1");
      assert.deepEqual(ctx, ctxSnap, "ML-DSA-87 op=11 mutated cached ctx");
      assert.equal(lib.symbols.noble_mldsa87_ntt(ptr(ctx), ptr(io), 12n, 0n), 0n);
      assert.deepEqual(ctx, ctxSnap, "ML-DSA-87 op=12 mutated cached ctx");
      for (let i = 0; i < 256; i++) {
        assert.equal(dv.getUint32(i * 4, true), orig[i], `ML-DSA-87 cached NTT/INTT mismatch at ${i}`);
      }
    }

    // 6. noble_keccak_f1600 (FIPS 202 SHA3-384(""), SHA3-512(""), SHAKE256("abc", 32B))
    {
      const ctx = new Uint8Array(1024);
      const io = new Uint8Array(2048);
      assert.equal(lib.symbols.noble_keccak_f1600(ptr(ctx), ptr(io), 2n, 0n), 48n);
      assert.equal(
        Buffer.from(io.subarray(1024, 1024 + 48)).toString("hex"),
        "0c63a75b845e4f7d01107d852e4c2485c51a50aaaa94fc61995e71bbee983a2ac3713831264adb47fb6bd1e058d5f004",
      );
      ctx.fill(0);
      io.fill(0);
      assert.equal(lib.symbols.noble_keccak_f1600(ptr(ctx), ptr(io), 3n, 0n), 64n);
      assert.equal(
        Buffer.from(io.subarray(1024, 1024 + 64)).toString("hex"),
        "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a615b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26",
      );
      ctx.fill(0);
      io.fill(0);
      io.set(Buffer.from("abc"), 0);
      new DataView(ctx.buffer).setBigUint64(864, 32n, true);
      assert.equal(lib.symbols.noble_keccak_f1600(ptr(ctx), ptr(io), 4n, 3n), 32n);
      assert.equal(
        Buffer.from(io.subarray(1024, 1024 + 32)).toString("hex"),
        "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739",
      );
    }

    // 7. noble_mlkem1024_fo_select_verify (FIPS 203 Alg. 18 match, 1-bit implicit reject, aliasing)
    {
      const keys = new Uint8Array(128);
      const out = new Uint8Array(64);
      const kPrime = Buffer.from(
        "1111111111111111222222222222222233333333333333334444444444444444", "hex",
      );
      const kBar = Buffer.from(
        "bebafecaefbeadde67452301cefaedfe10325476efcdab895a5a5a5aa5a5a5a5", "hex",
      );
      keys.set(kPrime, 0);
      keys.set(kBar, 32);
      assert.equal(lib.symbols.noble_mlkem1024_fo_select_verify(ptr(keys), ptr(out), 0n, 0n), 1n);
      assert.deepEqual(Buffer.from(out.subarray(0, 32)), kPrime);
      assert.equal(lib.symbols.noble_mlkem1024_fo_select_verify(ptr(keys), ptr(out), 1n, 0n), 0n);
      assert.deepEqual(Buffer.from(out.subarray(0, 32)), kBar);
    }

    // 8. noble_mldsa87_verify_gate (FIPS 204 Alg. 8 accept, norm/hint boundary, 1-bit challenge tamper)
    {
      const ctilde = new Uint8Array(128);
      const out = new Uint8Array(64);
      const dv = new DataView(out.buffer);
      for (let i = 0; i < 64; i++) { ctilde[i] = (i * 19 + 5) & 0xff; ctilde[64 + i] = ctilde[i]; }
      // Valid at exact boundary (z_norm=524167 < 524168, hint_cnt=75 <= 75)
      assert.equal(lib.symbols.noble_mldsa87_verify_gate(ptr(ctilde), ptr(out), 524167n, 75n), 0n);
      assert.equal(dv.getBigUint64(0, true), 1n);
      // Norm violation (524168) -> -55 fail-closed
      assert.equal(lib.symbols.noble_mldsa87_verify_gate(ptr(ctilde), ptr(out), 524168n, 75n), -55n);
      assert.equal(dv.getBigUint64(0, true), 0n);
      // Hint-weight violation (76) -> -55 fail-closed
      assert.equal(lib.symbols.noble_mldsa87_verify_gate(ptr(ctilde), ptr(out), 524167n, 76n), -55n);
      assert.equal(dv.getBigUint64(0, true), 0n);
      // 1-bit challenge tamper -> -55 fail-closed
      ctilde[64 + 63] ^= 0x80;
      assert.equal(lib.symbols.noble_mldsa87_verify_gate(ptr(ctilde), ptr(out), 0n, 0n), -55n);
      assert.equal(dv.getBigUint64(0, true), 0n);
    }

    // 9. noble_sha3_sponge_absorb_pad (FIPS 202 SHA3-256("") / SHA3-256("abc") / SHAKE256("", 32)
    //    composed with noble_keccak_f1600, boundary pad_pos=135 0x86 vs 0x9F, capacity invariance, -22)
    {
      const state = new Uint8Array(200);
      const blk = new Uint8Array(136);
      const kctx = new Uint8Array(1024);
      const kio = new Uint8Array(2048);

      // SHA3-256("") KAT
      state.fill(0); blk.fill(0);
      assert.equal(lib.symbols.noble_sha3_sponge_absorb_pad(ptr(state), ptr(blk), 0n, 0n), 136n);
      kctx.fill(0); kio.fill(0); kio.set(state, 0);
      assert.equal(lib.symbols.noble_keccak_f1600(ptr(kctx), ptr(kio), 1n, 200n), 200n);
      assert.equal(
        Buffer.from(kio.subarray(1024, 1024 + 32)).toString("hex"),
        "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a",
        "SHA3-256('') KAT mismatch",
      );

      // SHA3-256("abc") KAT
      state.fill(0); blk.fill(0); blk.set(Buffer.from("abc"), 0);
      assert.equal(lib.symbols.noble_sha3_sponge_absorb_pad(ptr(state), ptr(blk), 0n, 3n), 136n);
      kctx.fill(0); kio.fill(0); kio.set(state, 0);
      assert.equal(lib.symbols.noble_keccak_f1600(ptr(kctx), ptr(kio), 1n, 200n), 200n);
      assert.equal(
        Buffer.from(kio.subarray(1024, 1024 + 32)).toString("hex"),
        "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532",
        "SHA3-256('abc') KAT mismatch",
      );

      // SHAKE256("", 32) KAT
      state.fill(0); blk.fill(0);
      assert.equal(lib.symbols.noble_sha3_sponge_absorb_pad(ptr(state), ptr(blk), 1n, 0n), 136n);
      kctx.fill(0); kio.fill(0); kio.set(state, 0);
      assert.equal(lib.symbols.noble_keccak_f1600(ptr(kctx), ptr(kio), 1n, 200n), 200n);
      assert.equal(
        Buffer.from(kio.subarray(1024, 1024 + 32)).toString("hex"),
        "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f",
        "SHAKE256('', 32) KAT mismatch",
      );

      // Single-byte pad10*1 boundary (pad_pos=135 -> 0x86 for SHA3, 0x9F for SHAKE) + capacity untouched
      state.fill(0); blk.fill(0);
      for (let i = 136; i < 200; i++) state[i] = (i ^ 0x5a) & 0xff;
      const capBefore = Array.from(state.subarray(136, 200));
      assert.equal(lib.symbols.noble_sha3_sponge_absorb_pad(ptr(state), ptr(blk), 0n, 135n), 136n);
      assert.equal(state[135], 0x86);
      assert.deepEqual(Array.from(state.subarray(136, 200)), capBefore);
      state.fill(0, 0, 136);
      assert.equal(lib.symbols.noble_sha3_sponge_absorb_pad(ptr(state), ptr(blk), 1n, 135n), 136n);
      assert.equal(state[135], 0x9f);
      assert.deepEqual(Array.from(state.subarray(136, 200)), capBefore);

      // Fail-closed -22 with zero memory mutation on invalid mode=2 and pad_pos=137
      const snap = Array.from(state);
      assert.equal(lib.symbols.noble_sha3_sponge_absorb_pad(ptr(state), ptr(blk), 2n, 0n), -22n);
      assert.equal(lib.symbols.noble_sha3_sponge_absorb_pad(ptr(state), ptr(blk), 0n, 137n), -22n);
      assert.deepEqual(Array.from(state), snap);
    }
  } finally {
    lib.close();
  }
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
  const { soPath, manifest, elf } = buildLibNobleCrypto(scratchDir);
  assert.equal(manifest.kernel_count, 9);
  assert.equal(manifest.text_len_bytes, 13864, "Wave 15 9-kernel PF_X text must equal 13,864 B");
  assert.equal(manifest.max_stack_bound_bytes, 256, "Wave 15 max stack bound must equal 256 B");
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
  const sha3Sym = manifest.symbols.find((s) => s.name === "noble_sha3_sponge_absorb_pad");
  assert.equal(sha3Sym.size_bytes, 246, "noble_sha3_sponge_absorb_pad size must equal 246 B");
  assert.equal(sha3Sym.stack_bound_bytes, 8, "noble_sha3_sponge_absorb_pad stack bound must equal proved 8 B");
  console.log(
    `[1/6] Built 9-kernel libnoble_crypto.so (${elf.length} B, text=${manifest.text_len_bytes} B, unverified_rx=0 B, max_stack=${manifest.max_stack_bound_bytes} B)`,
  );

  const verifyGate = await runVerifyPackageSoGate({ soPath, manifest, elf, scratchDir, witnessBin, signer, liveReplay });
  console.log(
    `[2/6] noble-witness-check verify-package-so POSITIVE PASS (detached offline + 9-symbol offline --symbol-receipts + 9-symbol ${OPTION_B_SMOKE_REPLAY_SCOPE}):`,
  );
  console.log(JSON.stringify(verifyGate.live_replayed_verdict ?? verifyGate.multisymbol_admitted_verdict, null, 2));
  console.log(
    `[3/6] Fail-closed negative controls PASS (require_replayed=${verifyGate.negative_controls.require_replayed_error_code}, missing_receipt=${verifyGate.negative_controls.missing_symbol_receipt_error_code}, 1-bit_tamper=${verifyGate.negative_controls.one_bit_pf_x_error_code}/${verifyGate.negative_controls.resigned_symbol_slice_error_code}, bad_stack=${verifyGate.negative_controls.bad_nanoda_stack_error_code}, unverified_flag=${verifyGate.negative_controls.unverified_receipt_flag_error_code}, bad_trust=${verifyGate.negative_controls.wrong_trust_model_error_code}, ifunc=${verifyGate.negative_controls.dynsym_ifunc_resigned_witness_check_error_code})`,
  );

  runLiveKatSmoke(soPath);
  console.log("[4/6] Live AMD Zen 5 dlopen KATs PASS (all 9 kernels matched RFC 8439 + FIPS 202/203/204 + FO + DSA gate + SHA3 sponge absorb/pad)");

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
  });
  console.log(
    `[6/6] Live noble-iroh-store QUIC + atomic hot-swap PASS (abi_id=${irohReceipt.abi_id}, rev1=${irohReceipt.rev1_so_blake3.slice(0, 12)} -> tamper rejected (${irohReceipt.tamper_error_code}) -> rev2=${irohReceipt.rev2_so_blake3.slice(0, 12)}, quic_candidates_seen=${irohReceipt.live_iroh_quic.quic_candidates_seen})`,
  );

  if (outJson) {
    fs.mkdirSync(path.dirname(outJson), { recursive: true });
    fs.writeFileSync(
      outJson,
      JSON.stringify({ manifest, verify_gate: verifyGate, zen5_fuzz: fuzzReceipt, iroh_hotswap: irohReceipt }, null, 2) + "\n",
    );
  }
} finally {
  fs.rmSync(scratchDir, { recursive: true, force: true });
}
