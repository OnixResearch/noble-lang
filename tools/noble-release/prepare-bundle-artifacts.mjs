#!/usr/bin/env bun
/**
 * prepare-bundle-artifacts.mjs — Deterministic stage helper for the Noble
 * consumer release bundle.
 *
 * Builds the 14-symbol proof-carrying `libnoble_crypto.npkg` (`12,967 B` `.text`,
 * `0 B` unverified RX, `264 B` max stack) embedding:
 *   - 14-symbol Option B release receipt bundle (`witness` section)
 *   - SP 800-208 LMS_SHAKE_M32_H5 boundary approval envelope (`approval` section)
 * and writes:
 *   - `<stage-dir>/lib/libnoble_crypto.npkg`
 *   - `<stage-dir>/pins/spec-pins.json`        (exact `noble-pinned-spec-manifest/v1` schema)
 *   - `<stage-dir>/pins/dev-ci-lms-pubkey.json` (honestly labeled dev/CI test key)
 *
 * Also provides a portable zero-dependency BLAKE3 file digest mode for `BLAKE3SUMS`:
 *   bun tools/noble-release/prepare-bundle-artifacts.mjs --blake3-file <PATH>
 *
 * Usage:
 *   bun tools/noble-release/prepare-bundle-artifacts.mjs \
 *     --stage-dir <DIR> --witness-bin <PATH> --pack-bin <PATH>
 */

import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";

import {
  blake3Hex,
  buildLibNobleCrypto,
  packLibNobleCryptoNpkg,
} from "../noble-crypto-so/build-so.mjs";
import {
  loadWitnessSelfDisclosure,
  signBoundaryPackageEnvelope,
  signSymbolReceiptBundle,
  TestLmsSigner,
} from "../noble-crypto-so/iroh-bundle-hotswap.mjs";

const args = process.argv.slice(2);
let stageDir = null;
let witnessBin = null;
let packBin = null;
let blake3File = null;

for (let i = 0; i < args.length; i++) {
  if (args[i] === "--stage-dir" && args[i + 1]) stageDir = args[++i];
  else if (args[i] === "--witness-bin" && args[i + 1]) witnessBin = args[++i];
  else if (args[i] === "--pack-bin" && args[i + 1]) packBin = args[++i];
  else if (args[i] === "--blake3-file" && args[i + 1]) blake3File = args[++i];
  else {
    console.error(`Unknown argument: ${args[i]}`);
    process.exit(2);
  }
}

if (blake3File) {
  const bytes = new Uint8Array(fs.readFileSync(blake3File));
  process.stdout.write(`${blake3Hex(bytes)}\n`);
  process.exit(0);
}

if (!stageDir || !witnessBin || !packBin) {
  console.error(
    "Usage: bun tools/noble-release/prepare-bundle-artifacts.mjs --stage-dir <DIR> --witness-bin <PATH> --pack-bin <PATH> | --blake3-file <PATH>",
  );
  process.exit(2);
}

const scratchDir = fs.mkdtempSync(path.join(os.tmpdir(), "noble-release-stage-"));
try {
  // 1. Build verbatim Lean-proved 14-symbol libnoble_crypto.so + manifest
  const { soPath, manifestPath, manifest } = buildLibNobleCrypto(scratchDir, {
    emitNpkg: false,
  });
  assert.equal(manifest.kernel_count, 14, `expected 14 kernels, got ${manifest.kernel_count}`);
  assert.equal(manifest.text_len_bytes, 12967, `expected 12,967 B .text, got ${manifest.text_len_bytes}`);
  assert.equal(manifest.unverified_rx_bytes, 0, "unverified_rx_bytes MUST be 0");
  assert.equal(manifest.inter_symbol_padding_bytes, 0, "inter_symbol_padding_bytes MUST be 0");
  assert.equal(manifest.trailing_padding_bytes, 0, "trailing_padding_bytes MUST be 0");
  assert.equal(manifest.max_stack_bound_bytes, 264, `expected 264 B max stack, got ${manifest.max_stack_bound_bytes}`);

  // 2. Deterministic dev/CI SP 800-208 LMS_SHAKE_M32_H5 signer (explicitly labeled non-HSM)
  const signer = new TestLmsSigner(
    Uint8Array.from({ length: 16 }, (_, i) => (i * 11 + 3) & 0xff),
    Uint8Array.from({ length: 32 }, (_, i) => (i * 17 + 5) & 0xff),
  );
  const pubkeyHex = signer.publicKeyHex();
  const disclosure = loadWitnessSelfDisclosure(witnessBin);

  const envelope = signBoundaryPackageEnvelope(signer, 0, manifest, "release-consumer-v0.1-alpha");
  const envPath = path.join(scratchDir, "lms-envelope.json");
  fs.writeFileSync(envPath, JSON.stringify(envelope, null, 2) + "\n");

  const symBundle = signSymbolReceiptBundle(signer, 1, envelope, manifest, disclosure);
  const symBundlePath = path.join(scratchDir, "symbol-receipts.json");
  fs.writeFileSync(symBundlePath, JSON.stringify(symBundle, null, 2) + "\n");

  // 3. Pack single-file page-aligned libnoble_crypto.npkg with embedded witness + approval
  const libDir = path.join(stageDir, "lib");
  const pinsDir = path.join(stageDir, "pins");
  fs.mkdirSync(libDir, { recursive: true });
  fs.mkdirSync(pinsDir, { recursive: true });

  const npkgOutPath = path.join(libDir, "libnoble_crypto.npkg");
  const packed = packLibNobleCryptoNpkg({
    soPath,
    manifestPath,
    witnessPath: symBundlePath,
    approvalPath: envPath,
    outPath: npkgOutPath,
    noblePackBin: packBin,
  });

  // 4. Write honestly-labeled dev/CI LMS pubkey pin
  const pubkeyObj = {
    schema: "noble-lms-pubkey/v1",
    algorithm: "NIST SP 800-208 LMS_SHAKE_M32_H5",
    key_role: "dev_ci_test_only",
    warning:
      "Deterministic dev/CI LMS test key for alpha release packaging (NOT a hardware HSM root). " +
      "For keyless zero-trust verification, pin pins/spec-pins.json (--pinned-spec-manifest) " +
      "or re-sign with your own hardware root key.",
    lms_pubkey_hex: pubkeyHex,
  };
  const pubkeyPath = path.join(pinsDir, "dev-ci-lms-pubkey.json");
  fs.writeFileSync(pubkeyPath, JSON.stringify(pubkeyObj, null, 2) + "\n");

  // 5. Write exact keyless `noble-pinned-spec-manifest/v1` pin file (strict schema, sorted symbols)
  const sortedSymbols = {};
  for (const entry of [...symBundle.symbols].sort((a, b) =>
    a.symbol_name < b.symbol_name ? -1 : a.symbol_name > b.symbol_name ? 1 : 0,
  )) {
    sortedSymbols[entry.symbol_name] = entry.spec_id;
  }
  const specPinsObj = {
    schema: "noble-pinned-spec-manifest/v1",
    abi_id: manifest.abi_id,
    contract_id: manifest.contract_id,
    symbols: sortedSymbols,
  };
  const specPinsPath = path.join(pinsDir, "spec-pins.json");
  fs.writeFileSync(specPinsPath, JSON.stringify(specPinsObj, null, 2) + "\n");

  // 6. Self-verify freshly packed .npkg via standalone noble-witness-check
  //    (BOTH Post-Quantum SP 800-208 LMS AND Keyless BLAKE3 --pinned-spec-manifest)
  const verifyRun = spawnSync(
    witnessBin,
    ["verify-npkg", "--npkg", npkgOutPath, "--pubkey-json", pubkeyPath],
    { encoding: "utf8" },
  );
  assert.equal(
    verifyRun.status,
    0,
    `noble-witness-check verify-npkg (LMS) failed:\n${verifyRun.stdout}\n${verifyRun.stderr}`,
  );
  const verdict = JSON.parse(verifyRun.stdout);
  assert.equal(verdict.admitted, true);
  assert.equal(verdict.verified, true);
  assert.equal(verdict.unverified_text_bytes, 0);
  assert.equal(verdict.wx_clean, true);
  assert.equal(verdict.exported_symbol_count, 14);
  assert.equal(verdict.verified_symbol_count, 14);
  assert.equal(verdict.abi_id, manifest.abi_id);
  assert.equal(verdict.npkg_blake3, packed.npkgBlake3);

  const keylessRun = spawnSync(
    witnessBin,
    ["verify-npkg", "--npkg", npkgOutPath, "--pinned-spec-manifest", specPinsPath],
    { encoding: "utf8" },
  );
  assert.equal(
    keylessRun.status,
    0,
    `noble-witness-check verify-npkg (--pinned-spec-manifest) failed:\n${keylessRun.stdout}\n${keylessRun.stderr}`,
  );
  const keylessVerdict = JSON.parse(keylessRun.stdout);
  assert.equal(keylessVerdict.auth_mode, "pinned_spec_id_zero_key");
  assert.equal(keylessVerdict.admitted, true);
  assert.equal(keylessVerdict.verified, true);
  assert.equal(keylessVerdict.unverified_text_bytes, 0);
  assert.equal(keylessVerdict.exported_symbol_count, 14);
  assert.equal(keylessVerdict.verified_symbol_count, 14);
  assert.equal(keylessVerdict.abi_id, manifest.abi_id);
  assert.equal(keylessVerdict.npkg_blake3, packed.npkgBlake3);

  console.log(
    JSON.stringify(
      {
        npkg_path: npkgOutPath,
        npkg_size_bytes: packed.npkgBytes.length,
        npkg_blake3: packed.npkgBlake3,
        text_len_bytes: manifest.text_len_bytes,
        unverified_rx_bytes: manifest.unverified_rx_bytes,
        max_stack_bound_bytes: manifest.max_stack_bound_bytes,
        exported_symbol_count: verdict.exported_symbol_count,
        abi_id: manifest.abi_id,
        contract_id: manifest.contract_id,
        spec_pins_path: specPinsPath,
        dev_ci_pubkey_path: pubkeyPath,
      },
      null,
      2,
    ),
  );
} finally {
  fs.rmSync(scratchDir, { recursive: true, force: true });
}
