/**
 * evidence-transport.mjs — honest transport of *externally produced* proof evidence.
 *
 * The release pipeline may authenticate bytes, bind an independently produced receipt to an
 * exact exported symbol, and carry matched Option B exports. It MUST NOT author receipts,
 * theorem statements, axiom lists, certificate identifiers or "verified" flags: those exist
 * only in `noble-pcc` output. This module therefore offers:
 *
 *   1. A v2 boundary envelope that signs only measured facts and commits to *absent* optional
 *      evidence with an explicit `null` (never a fabricated digest).
 *   2. A strict validator for a complete, self-contained evidence directory produced elsewhere
 *      (trusted witness CLI / `noble-pcc`). Missing, extra, partial or mismatched evidence is a
 *      hard failure; nothing is synthesized.
 *   3. Byte-pin manifest builders that either declare `witness: "none"` (no spec ids, hence no
 *      claimed spec map) or carry spec ids from an authenticated receipt bundle.
 *   4. Verdict assertions for the verifier's honest tiers:
 *        - `authenticated_unreplayed`  : exact bytes + full span authenticated, NOT admitted.
 *        - `statement_checked_unadmitted` : generic export replay, diagnostics only.
 *        - `statement_replayed` : standalone generic export check, diagnostics only.
 *      A package/export checker never yields consumer proof authority.
 */

import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";

import { blake3Hex } from "./build-so.mjs";

export const BOUNDARY_ENVELOPE_SCHEMA_V2 = "noble-lms-boundary-package-envelope/v2";
export const BOUNDARY_ENVELOPE_SIGNING_DOMAIN_V2 = "noble-lms-boundary-package/v2";
export const NPKG_PINNED_SPEC_MANIFEST_SCHEMA = "noble-pinned-spec-manifest/v2";

export const AUTHENTICATED_UNREPLAYED_STATUS = "authenticated_unreplayed";
export const STATEMENT_CHECKED_UNADMITTED_STATUS = "statement_checked_unadmitted";
export const STATEMENT_REPLAYED_STATUS = "statement_replayed";
export const STATEMENT_CHECKED_DEPTH = "statement_checked";

/// Producer label for native bytes that are authenticated and dispatched but have no theorem
/// binding the exact compiled bytes to a successful (and failing) execution/spec result.
/// Every shipping payload is `AUTHENTICATED_BYTES` until an independent consumer certification
/// exists. `UNVERIFIED_NATIVE_BYTES` is reserved for build output that is not authenticated.
export const AUTHENTICATED_BYTES_TIER = "AUTHENTICATED_BYTES";
export const UNVERIFIED_NATIVE_BYTES_TIER = "UNVERIFIED_NATIVE_BYTES";

export const TRANSPORT_EVIDENCE_FILES = Object.freeze({
  approval: "approval.json",
  receipts: "symbol-receipts.json",
  profilesDir: "profiles",
  exportsDir: "exports",
  storeWorldDir: "storeworld",
});

export const RELEASE_RECEIPT_SCHEMA = "noble-pcc-release-receipt/v2";

const OPTIONAL_ENVELOPE_FIELDS = Object.freeze([
  "dossier_blake3",
  "impl_cert_blake3",
  "merkle_v2_blake3",
  "receipt_blake3",
  "claim_id",
]);

function u64le(v) {
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, BigInt(v), true);
  return b;
}

function concatBytes(parts) {
  const total = parts.reduce((acc, p) => acc + p.length, 0);
  const out = new Uint8Array(total);
  let off = 0;
  for (const p of parts) {
    out.set(p, off);
    off += p.length;
  }
  return out;
}

export function assertHex32(value, label) {
  assert.equal(typeof value, "string", `${label} must be a hex string`);
  assert.match(value, /^[0-9a-f]{64}$/, `${label} must be 64 lowercase hex characters, got "${value}"`);
  return value;
}

function assertOptionalHex32(value, label) {
  if (value === null || value === undefined) return null;
  return assertHex32(value, label);
}

function encodeTaggedDigest(value) {
  if (value === null || value === undefined) return Uint8Array.from([0]);
  return concatBytes([Uint8Array.from([1]), Buffer.from(value, "hex")]);
}

/**
 * Canonical `"noble-lms-boundary-package/v2"` signing message. Every digest slot is tagged with
 * a presence byte so an absent optional certificate is signed as ABSENT rather than as an
 * invented 32-byte value:
 *
 *   domain
 *   [tagged spec_id] [tagged contract_id] [tagged abi_id]
 *   [tagged dossier_blake3] [tagged so_blake3] [tagged impl_cert_blake3]
 *   [tagged merkle_v2_blake3]
 *   0x00 || u64le(static_stack_bound_bytes)
 *   [tagged receipt_blake3] [tagged symbol_text_blake3] [tagged claim_id]
 *
 * tagged(x) = 0x00 when x is null; 0x01 || 32-byte x otherwise.
 */
export function canonicalBoundaryEnvelopeV2SigningMessage(inputs) {
  const parts = [new TextEncoder().encode(BOUNDARY_ENVELOPE_SIGNING_DOMAIN_V2)];
  for (const field of [
    "spec_id",
    "contract_id",
    "abi_id",
    "dossier_blake3",
    "so_blake3",
    "impl_cert_blake3",
    "merkle_v2_blake3",
  ]) {
    parts.push(encodeTaggedDigest(inputs[field]));
  }
  parts.push(Uint8Array.from([0]), u64le(inputs.static_stack_bound_bytes));
  for (const field of ["receipt_blake3", "symbol_text_blake3", "claim_id"]) {
    parts.push(encodeTaggedDigest(inputs[field]));
  }
  return concatBytes(parts);
}

/**
 * Build and sign a boundary envelope carrying only facts the caller can measure. Optional
 * evidence digests are accepted only when the caller supplies them (e.g. a receipt minted by
 * the trusted witness CLI); every other optional field is committed as explicit `null`.
 */
export function buildBoundaryPackageEnvelopeV2(signer, leafQ, manifest, optionalEvidence = {}) {
  const optional = {};
  for (const field of OPTIONAL_ENVELOPE_FIELDS) {
    const value = optionalEvidence[field] ?? null;
    optional[field] = assertOptionalHex32(value, `boundary envelope ${field}`);
  }
  const inputs = {
    spec_id: assertHex32(manifest.spec_id, "manifest.spec_id"),
    contract_id: assertHex32(manifest.contract_id, "manifest.contract_id"),
    abi_id: assertHex32(manifest.abi_id, "manifest.abi_id"),
    so_blake3: assertHex32(manifest.so_blake3, "manifest.so_blake3"),
    symbol_text_blake3: assertHex32(manifest.text_blake3, "manifest.text_blake3"),
    static_stack_bound_bytes: manifest.max_stack_bound_bytes,
    ...optional,
  };
  assert.ok(Number.isSafeInteger(inputs.static_stack_bound_bytes) && inputs.static_stack_bound_bytes >= 0);
  const msg = canonicalBoundaryEnvelopeV2SigningMessage(inputs);
  const nonce = Uint8Array.from({ length: 32 }, (_, i) => (0x42 + leafQ + i) & 0xff);
  return {
    schema: BOUNDARY_ENVELOPE_SCHEMA_V2,
    signature_kind: "lms_shake_m32_h5_cnsa2",
    ...inputs,
    lms_signature_hex: signer.signHex(leafQ, nonce, msg),
  };
}

/**
 * Canonical `"noble-pcc-release-receipt-digest/v2"` digest, including the optional
 * `verification_depth` / `statement_authority` fields exactly as `noble-pcc` digests them.
 * Used only to CHECK an externally produced receipt; this module never mints one.
 */
export function computeV2ReceiptDigest(rcpt) {
  const enc = new TextEncoder();
  const parts = [enc.encode("noble-pcc-release-receipt-digest/v2"), Uint8Array.from([0])];
  for (const key of [
    "schema",
    "subject_kind",
    "trust_model",
    "artifact_blake3",
    "claim_id",
    "source_closure_blake3",
    "base_closure_blake3",
    "export_blake3",
    "lean_binary_sha256",
    "libleanshared_sha256",
    "leanexport_sha256",
    "nanoda_sha256",
    "con_ron_sha256",
    "leanchecker_paranoid_sha256",
  ]) {
    const b = enc.encode(String(rcpt[key]));
    parts.push(u64le(b.length), b, Uint8Array.from([0]));
  }
  parts.push(u64le(rcpt.nanoda_stack_size_bytes));
  parts.push(u64le(rcpt.con_ron_declarations_checked));
  parts.push(u64le(rcpt.axioms.length));
  for (const ax of rcpt.axioms) {
    const b = enc.encode(String(ax));
    parts.push(u64le(b.length), b, Uint8Array.from([0]));
  }
  for (const [field, present] of [
    ["verification_depth", rcpt.verification_depth],
    ["statement_authority", rcpt.statement_authority],
  ]) {
    if (present === null || present === undefined) continue;
    const tag = enc.encode(String(present));
    parts.push(enc.encode(`${field}\0`), u64le(tag.length), tag, Uint8Array.from([0]));
  }
  return blake3Hex(concatBytes(parts));
}

export function computeSymbolReceiptBundleDigest(bundle) {
  const enc = new TextEncoder();
  const sorted = [...bundle.symbols].sort((a, b) =>
    a.symbol_name < b.symbol_name ? -1 : a.symbol_name > b.symbol_name ? 1 : 0,
  );
  const parts = [enc.encode("noble-symbol-receipt-bundle-digest/v1"), Uint8Array.from([0])];
  for (const field of [bundle.schema, bundle.spec_id, bundle.contract_id, bundle.abi_id, bundle.so_blake3]) {
    const b = enc.encode(String(field));
    parts.push(u64le(b.length), b, Uint8Array.from([0]));
  }
  parts.push(u64le(sorted.length));
  for (const s of sorted) {
    for (const field of [
      s.symbol_name,
      s.spec_id,
      s.abi_id,
      s.artifact_blake3,
      s.stmt_blake3,
      s.claim_id,
      s.release_receipt_blake3,
      s.lms_receipt_signature_hex ?? "",
    ]) {
      const b = enc.encode(String(field));
      parts.push(u64le(b.length), b, Uint8Array.from([0]));
    }
    parts.push(Uint8Array.from([s.independent_kernel_verified ? 1 : 0]));
  }
  return blake3Hex(concatBytes(parts));
}

function readJsonFile(filePath, label) {
  let raw;
  try {
    raw = fs.readFileSync(filePath, "utf8");
  } catch (e) {
    throw new Error(`${label} is missing or unreadable at ${filePath}: ${e.message}`);
  }
  try {
    return JSON.parse(raw);
  } catch (e) {
    throw new Error(`${label} at ${filePath} is not valid JSON: ${e.message}`);
  }
}

function assertRelativeExportPath(relPath, symbolName) {
  if (typeof relPath !== "string" || relPath.length === 0) {
    throw new Error(`symbol ${symbolName}: option_b_export.ndjson_path must be a non-empty string`);
  }
  if (path.isAbsolute(relPath) || relPath.split(/[\\/]/).includes("..") || relPath.includes("\0")) {
    throw new Error(`symbol ${symbolName}: option_b_export.ndjson_path escapes the exports directory: ${relPath}`);
  }
  return relPath;
}

/**
 * Validate a complete symbol-receipt bundle and its matched Option B exports.
 *
 * Every check is a *pairing* check: the bundle is an input, never an output. Any missing symbol,
 * extra symbol, digest drift, non-replayable receipt, missing export or mismatched theorem AST is
 * a hard failure before anything is packed.
 */
function evidencePath(root, rel, name) {
  const file = path.join(root, assertRelativeExportPath(rel, name));
  if (!fs.existsSync(file)) throw new Error(`symbol ${name}: matched export is missing or evidence file absent: ${rel}`);
  const real = fs.realpathSync(file);
  const inside = path.relative(fs.realpathSync(root), real);
  if (inside === ".." || inside.startsWith(`..${path.sep}`) || path.isAbsolute(inside) || !fs.statSync(real).isFile()) {
    throw new Error(`symbol ${name}: evidence path escapes its directory or is not a regular file: ${rel}`);
  }
  return real;
}

// Structural pairing only. The Rust verifier owns AST decoding, comparison against the
// consumer-built target, signed profile authentication, and replay of the actual export.
export function validateSymbolReceiptEvidence({ bundle, manifest, exportsDir }) {
  assert.ok(bundle && typeof bundle === "object", "symbol receipt bundle must be an object");
  assert.equal(bundle.schema, "noble-symbol-receipt-bundle/v1");
  assert.equal(bundle.signature_kind, "lms_shake_m32_h5_cnsa2");
  assertHex32(bundle.spec_id, "receipt bundle spec_id");
  assertHex32(bundle.contract_id, "receipt bundle contract_id");
  assertHex32(bundle.abi_id, "receipt bundle abi_id");
  assertHex32(bundle.so_blake3, "receipt bundle so_blake3");
  assertHex32(bundle.bundle_blake3, "receipt bundle bundle_blake3");
  if (typeof bundle.lms_signature_hex !== "string" || bundle.lms_signature_hex.length === 0) {
    throw new Error("receipt bundle is missing its LMS signature; only an independently signed bundle may be transported");
  }
  assert.equal(bundle.spec_id, manifest.spec_id, "receipt bundle spec_id mismatch");
  assert.equal(bundle.contract_id, manifest.contract_id, "receipt bundle contract_id mismatch");
  assert.ok(manifest.symbols.length > 0, "empty symbol roster");
  if (bundle.abi_id !== manifest.abi_id) {
    throw new Error(`receipt bundle abi_id ${bundle.abi_id} != manifest abi_id ${manifest.abi_id}`);
  }
  if (bundle.so_blake3 !== manifest.so_blake3) {
    throw new Error(`receipt bundle so_blake3 ${bundle.so_blake3} != manifest so_blake3 ${manifest.so_blake3}`);
  }
  const recomputedBundle = computeSymbolReceiptBundleDigest(bundle);
  if (recomputedBundle !== bundle.bundle_blake3) {
    throw new Error(`receipt bundle digest mismatch: declared ${bundle.bundle_blake3}, recomputed ${recomputedBundle}`);
  }
  const layout = new Map(manifest.symbols.map((s) => [s.name, s]));
  if (bundle.symbols.length !== manifest.symbols.length) {
    throw new Error(
      `receipt bundle has ${bundle.symbols.length} symbols but the package exports ${manifest.symbols.length}`,
    );
  }
  const seen = new Set();
  const normalized = [];
  for (const entry of bundle.symbols) {
    const name = entry.symbol_name;
    if (!layout.has(name)) throw new Error(`receipt bundle contains unknown symbol ${name}`);
    if (seen.has(name)) throw new Error(`receipt bundle contains duplicate symbol ${name}`);
    seen.add(name);
    const sym = layout.get(name);
    if (entry.abi_id !== manifest.abi_id) throw new Error(`symbol ${name}: abi_id mismatch`);
    assertHex32(entry.spec_id, `symbol ${name} spec_id`);
    assertHex32(entry.stmt_blake3, `symbol ${name} stmt_blake3`);
    assertHex32(entry.claim_id, `symbol ${name} claim_id`);
    assertHex32(entry.artifact_blake3, `symbol ${name} artifact_blake3`);
    if (entry.artifact_blake3 !== sym.artifact_blake3) {
      throw new Error(`symbol ${name}: receipt artifact_blake3 != manifest PF_X slice digest`);
    }
    if (entry.independent_kernel_verified !== true) {
      throw new Error(`symbol ${name}: receipt does not declare independent kernel verification`);
    }
    const rcpt = entry.release_receipt;
    if (!rcpt || typeof rcpt !== "object") throw new Error(`symbol ${name}: missing release_receipt`);
    if (entry.release_receipt_blake3 !== rcpt.receipt_blake3) {
      throw new Error(`symbol ${name}: entry release_receipt_blake3 does not match receipt.receipt_blake3`);
    }
    const recomputedReceipt = computeV2ReceiptDigest(rcpt);
    if (recomputedReceipt !== rcpt.receipt_blake3) {
      throw new Error(`symbol ${name}: receipt self-digest mismatch (declared ${rcpt.receipt_blake3}, recomputed ${recomputedReceipt})`);
    }
    if (rcpt.artifact_blake3 !== sym.artifact_blake3) {
      throw new Error(`symbol ${name}: receipt artifact_blake3 != manifest PF_X slice digest`);
    }
    if (rcpt.claim_id !== entry.claim_id) {
      throw new Error(`symbol ${name}: receipt claim_id does not match the bundle entry`);
    }
    if (rcpt.verification_depth === STATEMENT_CHECKED_DEPTH) {
      throw new Error(
        `symbol ${name}: receipt depth is ${STATEMENT_CHECKED_DEPTH} (diagnostics only); it cannot back a package receipt`,
      );
    }
    if (rcpt.statement_authority !== "consumer_generated" || !["compilation_verified", "spec_verified"].includes(rcpt.verification_depth)) {
      throw new Error(`symbol ${name}: receipt requires consumer_generated authority and a certified depth`);
    }
    const exp = entry.option_b_export;
    if (!exp || typeof exp !== "object") {
      throw new Error(`symbol ${name}: missing option_b_export metadata; a receipt without its matched export is partial evidence`);
    }
    if (typeof exp.target_theorem !== "string" || exp.target_theorem.length === 0) {
      throw new Error(`symbol ${name}: option_b_export.target_theorem is empty`);
    }
    if (typeof exp.artifact_def !== "string" || exp.artifact_def.length === 0) {
      throw new Error(`symbol ${name}: option_b_export.artifact_def is empty`);
    }
    assertHex32(exp.candidate_ssa_blake3, `symbol ${name} normalized SSA digest`);
    const ndjsonPath = evidencePath(exportsDir, exp.ndjson_path, name);
    const ndjson = fs.readFileSync(ndjsonPath);
    const exportBlake3 = blake3Hex(ndjson);
    if (exportBlake3 !== rcpt.export_blake3) {
      throw new Error(`symbol ${name}: export BLAKE3 ${exportBlake3} != receipt export_blake3 ${rcpt.export_blake3}`);
    }
    normalized.push({ entry, symbol: sym, exportBlake3, ndjsonPath });
  }
  for (const sym of manifest.symbols) {
    if (!seen.has(sym.name)) {
      throw new Error(`receipt bundle is partial: exported symbol ${sym.name} has no receipt`);
    }
  }
  normalized.sort((a, b) => (a.entry.symbol_name < b.entry.symbol_name ? -1 : 1));
  return {
    bundle,
    bundleBlake3: bundle.bundle_blake3,
    symbols: normalized,
  };
}

function stableStringify(value) {
  if (Array.isArray(value)) return `[${value.map(stableStringify).join(",")}]`;
  if (value && typeof value === "object") {
    const keys = Object.keys(value).sort();
    return `{${keys.map((k) => `${JSON.stringify(k)}:${stableStringify(value[k])}`).join(",")}}`;
  }
  return JSON.stringify(value);
}

function readJsonOutsideEvidence(evidenceDir, filePath, label) {
  const evidenceReal = fs.realpathSync(evidenceDir);
  if (!fs.existsSync(filePath)) throw new Error(`${label} key pin is missing at ${filePath}`);
  const real = fs.realpathSync(filePath);
  const rel = path.relative(evidenceReal, real);
  if (rel === "" || (rel !== ".." && !rel.startsWith(`..${path.sep}`) && !path.isAbsolute(rel))) {
    throw new Error(`${label} key pin must be supplied independently, outside the evidence directory (got ${filePath})`);
  }
  return readJsonFile(filePath, label);
}

function lmsPubkeyHex(pubkeyJson) {
  const hex = pubkeyJson.lms_pubkey_hex ?? pubkeyJson.pubkey_hex;
  if (typeof hex !== "string" || !/^[0-9a-f]+$/i.test(hex)) {
    throw new Error("independent LMS pubkey JSON has no lms_pubkey_hex/pubkey_hex field");
  }
  return hex.toLowerCase();
}

function witnessCliArgsForStoreWorld({ sym, storeWorld, specManifestPath, pubkeyHex }) {
  const exp = sym.entry.option_b_export;
  const args = [
    "verify-option-b-export",
    "--ndjson", sym.ndjsonPath,
    "--manifest", specManifestPath,
    "--lms-pubkey-hex", pubkeyHex,
    "--target-theorem", exp.target_theorem,
    "--artifact-def", exp.artifact_def,
    "--artifact-len", String(sym.symbol.size_bytes),
    "--candidate-ssa-blake3", exp.candidate_ssa_blake3,
    "--expected-prop-merkle", sym.entry.stmt_blake3,
    "--artifact-blake3", sym.symbol.artifact_blake3,
    "--ssa", storeWorld.ssa_path,
    "--prog-def", storeWorld.prog_def,
    "--entry-pre-def", storeWorld.entry_pre_def,
    "--nonvacuous-theorem", storeWorld.nonvacuous_theorem,
    "--live-replay",
  ];
  if (exp.artifact_chunked) args.push("--artifact-chunked");
  if (storeWorld.spec_def || storeWorld.spec_ast_blake3) {
    if (!storeWorld.spec_def || !storeWorld.spec_ast_blake3) {
      throw new Error(`symbol ${sym.entry.symbol_name}: spec_def and spec_ast_blake3 must be supplied together`);
    }
    args.push("--spec-def", storeWorld.spec_def, "--spec-ast-blake3", storeWorld.spec_ast_blake3);
  }
  // Toolchain, timeout and expected statement must never come from the evidence.
  return args;
}

/**
 * Load a complete externally produced StoreWorld evidence directory and REDERIVE every receipt
 * through the trusted witness CLI (`verify-option-b-export --nonvacuous-theorem ... --live-replay`).
 *
 * The LMS key pin must live outside the evidence directory: evidence cannot authenticate itself.
 * A receipt that cannot be rederived byte-for-byte fails closed; untrusted records are never
 * copied into a package on the strength of a self-digest.
 */
export function loadTransportEvidence({
  evidenceDir,
  manifest,
  witnessBin,
  independentPubkeyPath,
  spawnSync,
}) {
  if (!fs.existsSync(evidenceDir) || !fs.statSync(evidenceDir).isDirectory()) {
    throw new Error(`transport evidence directory does not exist: ${evidenceDir}`);
  }
  if (typeof witnessBin !== "string" || !fs.existsSync(witnessBin)) {
    throw new Error(`trusted witness CLI is required to rederive receipts: ${witnessBin}`);
  }
  const pubkeyJson = readJsonOutsideEvidence(evidenceDir, independentPubkeyPath, "LMS pubkey");
  const pubkeyHex = lmsPubkeyHex(pubkeyJson);
  const files = TRANSPORT_EVIDENCE_FILES;
  const approvalPath = path.join(evidenceDir, files.approval);
  const receiptsPath = path.join(evidenceDir, files.receipts);
  const profilesDir = path.join(evidenceDir, files.profilesDir);
  const exportsDir = path.join(evidenceDir, files.exportsDir);
  const storeWorldDir = path.join(evidenceDir, files.storeWorldDir);
  for (const [label, p] of [
    ["approval envelope", approvalPath],
    ["symbol receipts", receiptsPath],
  ]) {
    if (!fs.existsSync(p)) throw new Error(`transport evidence is partial: missing ${label} at ${p}`);
  }
  for (const [label, p] of [["exports", exportsDir], ["StoreWorld evidence", storeWorldDir], ["signed spec profiles", profilesDir]]) {
    if (!fs.existsSync(p) || !fs.statSync(p).isDirectory()) {
      throw new Error(`transport evidence is partial: missing ${label} directory at ${p}`);
    }
  }
  const approval = readJsonFile(approvalPath, "approval envelope");
  if (approval.schema !== BOUNDARY_ENVELOPE_SCHEMA_V2) {
    throw new Error(
      `approval envelope schema ${approval.schema} is not ${BOUNDARY_ENVELOPE_SCHEMA_V2}; legacy envelopes with invented certificate fields are not transportable`,
    );
  }
  if (approval.abi_id !== manifest.abi_id || approval.so_blake3 !== manifest.so_blake3) {
    throw new Error("approval envelope identity disagrees with the manifest");
  }
  assert.equal(approval.spec_id, manifest.spec_id, "approval spec mismatch");
  assert.equal(approval.contract_id, manifest.contract_id, "approval contract mismatch");
  const bundle = readJsonFile(receiptsPath, "symbol receipts");
  const validated = validateSymbolReceiptEvidence({ bundle, manifest, exportsDir });

  const rederived = [];
  for (const sym of validated.symbols) {
    const name = sym.entry.symbol_name;
    assert.match(name, /^[A-Za-z_][A-Za-z0-9_]*$/, "invalid StoreWorld symbol");
    const wPath = path.join(storeWorldDir, `${name}.json`);
    if (!fs.existsSync(wPath)) {
      throw new Error(`transport evidence is partial: missing StoreWorld binding for ${sym.entry.symbol_name}`);
    }
    const storeWorld = readJsonFile(evidencePath(evidenceDir, path.relative(evidenceDir, wPath), name), `StoreWorld binding for ${name}`);
    const profilePath = path.join(profilesDir, `${name}.json`);
    if (!fs.existsSync(profilePath)) throw new Error(`missing signed spec profile manifest for ${name}`);
    const specManifestPath = evidencePath(evidenceDir, path.relative(evidenceDir, profilePath), name);
    const profile = readJsonFile(specManifestPath, `signed spec profile for ${name}`);
    assert.equal(profile.spec_id, sym.entry.spec_id, `symbol ${name}: profile spec mismatch`);
    assert.equal(profile.abi_id, manifest.abi_id, `symbol ${name}: profile ABI mismatch`);
    assert.equal(profile.contract_id, manifest.contract_id, `symbol ${name}: profile contract mismatch`);
    assert.equal(profile.target_theorem_ast_blake3, sym.entry.stmt_blake3, `symbol ${name}: theorem AST digest mismatch`);
    assert.ok(Number.isSafeInteger(sym.symbol.stack_bound_bytes) && sym.symbol.stack_bound_bytes >= 0);
    assert.equal(profile.max_stack_bytes, sym.symbol.stack_bound_bytes, `symbol ${name}: stack bound mismatch`);
    for (const field of ["ssa_path", "prog_def", "entry_pre_def", "nonvacuous_theorem"]) {
      if (typeof storeWorld[field] !== "string" || storeWorld[field].length === 0) {
        throw new Error(`symbol ${sym.entry.symbol_name}: StoreWorld binding is missing ${field}`);
      }
    }
    // The packaging manifest hashes raw source. The Rust parser independently checks
    // the alpha-normalized digest in the export; the two hashes are not interchangeable.
    storeWorld.ssa_path = evidencePath(evidenceDir, storeWorld.ssa_path, name);
    assert.equal(blake3Hex(fs.readFileSync(storeWorld.ssa_path)), sym.symbol.nssa_blake3, `symbol ${name}: source digest mismatch`);
    const args = witnessCliArgsForStoreWorld({
      sym,
      storeWorld,
      specManifestPath,
      pubkeyHex,
    });
    const run = spawnSync(witnessBin, args, { encoding: "utf8", timeout: 1_800_000 });
    if (run.status !== 0) {
      throw new Error(
        `trusted witness CLI failed to rederive receipt for ${sym.entry.symbol_name} (exit ${run.status}): ${run.stdout}\n${run.stderr}`,
      );
    }
    let receipt;
    try {
      receipt = JSON.parse(run.stdout);
    } catch (e) {
      throw new Error(`trusted witness CLI emitted non-JSON for ${sym.entry.symbol_name}: ${e.message}`);
    }
    if (receipt.schema !== RELEASE_RECEIPT_SCHEMA) {
      throw new Error(
        `trusted witness CLI emitted schema ${receipt.schema} for ${sym.entry.symbol_name}, expected ${RELEASE_RECEIPT_SCHEMA}`,
      );
    }
    if (receipt.statement_authority !== "consumer_generated") {
      throw new Error(`symbol ${sym.entry.symbol_name}: rederived receipt is not consumer_generated`);
    }
    if (receipt.verification_depth !== "compilation_verified" && receipt.verification_depth !== "spec_verified") {
      throw new Error(`symbol ${sym.entry.symbol_name}: rederived receipt depth ${receipt.verification_depth} is not a consumer obligation`);
    }
    if (stableStringify(receipt) !== stableStringify(sym.entry.release_receipt)) {
      throw new Error(
        `symbol ${sym.entry.symbol_name}: transported receipt differs from the rederived trusted-CLI receipt`,
      );
    }
    if (receipt.export_blake3 !== sym.exportBlake3) {
      throw new Error(`symbol ${sym.entry.symbol_name}: rederived receipt export_blake3 disagrees with the matched export`);
    }
    rederived.push({ symbol_name: sym.entry.symbol_name, receipt, receipt_blake3: receipt.receipt_blake3 });
  }
  return {
    pubkeyJson,
    pubkeyHex,
    pubkeyPath: independentPubkeyPath,
    approval,
    bundle,
    validated,
    exportsDir,
    profilesDir,
    rederived,
  };
}

/** Byte pins v2: explicit no-witness (no spec ids invented) or receipt-bound spec ids. */
export function buildSpecPinsManifest({ manifest, bundle = null, witness }) {
  assert.ok(witness === "none" || witness === "symbol_receipts");
  if (witness === "symbol_receipts" && !bundle) {
    throw new Error("pins with witness=symbol_receipts require the authenticated receipt bundle");
  }
  const layout = new Map(manifest.symbols.map((s) => [s.name, s]));
  const byName = new Map();
  const sortedSymbols = {};
  for (const entry of [...manifest.symbols].sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0))) {
    const sym = layout.get(entry.name);
    const execOffset = sym.vaddr - manifest.text_vaddr;
    assert.ok(Number.isInteger(execOffset) && execOffset >= 0, `bad exec_offset for ${entry.name}`);
    let specId = null;
    if (witness === "symbol_receipts") {
      const rcptEntry = bundle.symbols.find((s) => s.symbol_name === entry.name);
      if (!rcptEntry) throw new Error(`pins: receipt bundle has no symbol ${entry.name}`);
      specId = assertHex32(rcptEntry.spec_id, `pins ${entry.name} spec_id`);
    }
    byName.set(entry.name, specId);
    sortedSymbols[entry.name] = {
      spec_id: specId,
      artifact_blake3: sym.artifact_blake3,
      exec_offset: execOffset,
    };
  }
  return {
    schema: NPKG_PINNED_SPEC_MANIFEST_SCHEMA,
    abi_id: manifest.abi_id,
    contract_id: manifest.contract_id,
    witness,
    symbol_receipts_blake3: witness === "symbol_receipts" ? bundle.bundle_blake3 : null,
    symbols: sortedSymbols,
  };
}

function assertCommonSpanFields(verdict, expected) {
  assert.equal(verdict.authenticated, true, "verdict must report authenticated=true");
  assert.equal(verdict.admitted, false, "generic package/export checking must NOT admit consumer proof authority");
  assert.equal(verdict.verified, false, "generic package/export checking must NOT claim a verified proof");
  assert.equal(verdict.unverified_text_bytes, 0, "authenticated span coverage must have 0 unverified text bytes");
  if (expected.abiId) assert.equal(verdict.abi_id, expected.abiId, "abi_id mismatch");
  if (expected.npkgBlake3) assert.equal(verdict.npkg_blake3, expected.npkgBlake3, "npkg_blake3 mismatch");
}

/**
 * Assert a static package verdict: exact bytes and complete span authenticated, nothing replayed
 * or proven. Rejects verdicts that claim admission, proof verification or a spec map without a
 * witness.
 */
export function assertAuthenticatedUnreplayedVerdict(verdict, expected = {}) {
  assert.equal(verdict.status, AUTHENTICATED_UNREPLAYED_STATUS);
  assertCommonSpanFields(verdict, expected);
  assert.equal(verdict.live_replayed, false, "static verdict must report live_replayed=false");
  assert.equal(verdict.independent_kernel_verified, false, "static verdict must report independent_kernel_verified=false");
  assert.equal(verdict.verified_symbol_count, 0, "static verdict must report verified_symbol_count=0");
  assert.equal(verdict.replayed_symbol_count, 0, "static verdict must report replayed_symbol_count=0");
  if (expected.exportedSymbolCount !== undefined) {
    assert.equal(verdict.exported_symbol_count, expected.exportedSymbolCount, "exported_symbol_count mismatch");
    if (verdict.authenticated_symbol_count !== undefined) {
      assert.equal(verdict.authenticated_symbol_count, expected.exportedSymbolCount, "authenticated_symbol_count mismatch");
    }
  }
  if (verdict.symbol_receipts) {
    assert.equal(verdict.live_replayed, false);
    assert.equal(verdict.symbol_receipts.live_replayed, false, "receipt-bearing static verdict must not claim replay");
    assert.equal(verdict.symbol_receipts.replayed_symbol_count ?? 0, 0);
    if (expected.exportedSymbolCount !== undefined) {
      const bound = verdict.symbol_receipts.receipt_bound_symbol_count ?? verdict.symbol_receipts.verified_symbol_count;
      assert.equal(bound, expected.exportedSymbolCount, "static receipts must cover every exported symbol");
    }
  } else {
    assert.ok(
      verdict.pinned_spec_ids === null || verdict.pinned_spec_ids === undefined,
      "no-witness verdict must not claim a pinned spec map",
    );
  }
  if (verdict.verification_depth !== undefined) {
    assert.notEqual(verdict.verification_depth, "spec_verified", "static authentication is not a spec proof");
    assert.notEqual(verdict.verification_depth, "compilation_verified", "static authentication is not a compilation proof");
  }
}

/**
 * Assert a live generic-replay package verdict: every exported symbol replayed, but explicitly
 * diagnostics only (never consumer proof authority).
 */
export function assertStatementCheckedUnadmittedVerdict(verdict, expected = {}) {
  assert.equal(verdict.status, STATEMENT_CHECKED_UNADMITTED_STATUS);
  assertCommonSpanFields(verdict, expected);
  assert.equal(verdict.live_replayed, true, "replay verdict must report live_replayed=true");
  assert.equal(verdict.independent_kernel_verified, true, "replay verdict must report independent_kernel_verified=true");
  assert.equal(verdict.verified_symbol_count, 0, "generic replay must not claim symbol proof admissions");
  assert.ok(verdict.symbol_receipts, "replay verdict must carry the symbol receipt summary");
  assert.equal(verdict.symbol_receipts.replay_is_diagnostic_only, true, "replay must be labelled diagnostics-only");
  assert.equal(verdict.symbol_receipts.live_replayed, true, "summary must report live_replayed=true");
  if (expected.exportedSymbolCount !== undefined) {
    assert.equal(verdict.symbol_receipts.exported_symbol_count, expected.exportedSymbolCount);
    assert.equal(verdict.symbol_receipts.replayed_symbol_count, expected.exportedSymbolCount);
  }
  for (const sym of verdict.symbol_receipts.symbols ?? []) {
    assert.equal(sym.live_replayed, true, `symbol ${sym.symbol_name} was not replayed`);
    assert.equal(sym.per_symbol_lms_authenticated, true, `symbol ${sym.symbol_name} receipt is not LMS-authenticated`);
  }
}

/** Assert a standalone `verify-option-b-export` replay verdict: diagnostics only. */
export function assertOptionBStatementReplayedVerdict(verdict) {
  assert.equal(verdict.status, STATEMENT_REPLAYED_STATUS);
  assert.equal(verdict.admitted, false);
  assert.equal(verdict.verified, false);
  assert.equal(verdict.live_replayed, true);
  assert.equal(verdict.independent_kernel_verified, true);
  assert.equal(verdict.verification_depth, STATEMENT_CHECKED_DEPTH);
}

/**
 * The only install policy this repository's demos may use for generic replay: atomic transport
 * install of authenticated bytes plus a diagnostic statement replay, with no semantic admission.
 */
export function assertTransportOnlyInstallVerdict(verdict, expected = {}) {
  assertStatementCheckedUnadmittedVerdict(verdict, expected);
  return {
    admission_policy: "authenticated_replay_diagnostic_only",
    semantic_admission: false,
    verification_depth: STATEMENT_CHECKED_DEPTH,
  };
}
