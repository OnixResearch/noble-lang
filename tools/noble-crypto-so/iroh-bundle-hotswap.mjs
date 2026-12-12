#!/usr/bin/env bun
/**
 * iroh-bundle-hotswap.mjs — Live `noble-iroh-store` Publish -> QUIC Serve/Pull ->
 * `noble-witness-check verify-npkg` Gated Atomic Hot-Swap E2E Suite (default `.npkg` mode).
 *
 * Exercises:
 *   1. Real `noble-pack pack` + `noble-iroh-store publish` & `inspect-slot` for two verified
 *      self-contained `libnoble_crypto.npkg` revisions (`rev1`, `rev2`) sharing the exact same
 *      4-layer `abi_id` (distinct `npkg_blake3` / `so_blake3`, both 0 unverified RX bytes,
 *      embedding 9-symbol Option B receipts in `witness` and SP 800-208 LMS envelope in `approval`).
 *   2. Real `noble-iroh-store serve` + `pull` over live `iroh 1.5.0` TLS 1.3 QUIC
 *      in DEFAULT `--verify-mode npkg` confirming:
 *        - demand-filtered fetch (`candidates_seen == 1`, `verify_mode == "npkg"`),
 *        - fail-closed rejection (`installed_or_swapped == 0`) on static/unreplayed `.npkg`,
 *        - live `--require-replayed` admission & atomic slot installation on verified `.npkg`.
 *   3. `noble-witness-check verify-npkg` gated atomic hot-swap + zero-copy `mmap` (`noble_npkg.h`):
 *        - Install verified `rev1.npkg` -> live zero-copy `mmap` 9-kernel KATs PASS (zero `dlopen`)
 *        - Attempt swap with 1-bit `.npkg` tampered bundle (baiting lower step_bound)
 *          -> REJECTED fail-closed BEFORE swap (slot remains pinned to `rev1.npkg`)
 *        - Atomic hot-swap to verified `rev2.npkg` -> live zero-copy `mmap` 9-kernel KATs PASS
 *   4. Wire-corrupted `ImplBundle` rejected fail-closed by `noble-iroh-store inspect-slot`.
 *
 * Usage:
 *   bun tools/noble-crypto-so/iroh-bundle-hotswap.mjs [--out-json <PATH>] [--no-live-replay]
 */

import assert from "node:assert/strict";
import crypto from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawn, spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

import {
  blake3Bytes,
  blake3Hex,
  buildLibNobleCrypto,
  KERNEL_SPECS,
  LINKED_PREFIX_OFFSETS,
  packLibNobleCryptoNpkg,
} from "./build-so.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..", "..");

// ---------------------------------------------------------------------------
// Deterministic Test-Only NIST SP 800-208 LMS_SHAKE_M32_H5 Signer
// (matches `TestLmsSigner` in `crates/noble-witness-check/tests/witness_check_cli.rs`)
// ---------------------------------------------------------------------------
const LMS_SHAKE_M32_H5 = 0x0000000f;
const LMOTS_SHAKE_N32_W8 = 0x0000000c;
const LMOTS_P = 34;
const LMS_MAX_LEAVES = 32;
const LMS_TREE_H = 5;
const D_PBLC = Uint8Array.from([0x80, 0x80]);
const D_MESG = Uint8Array.from([0x81, 0x81]);
const D_LEAF = Uint8Array.from([0x82, 0x82]);
const D_INTR = Uint8Array.from([0x83, 0x83]);

function shake256_32(buf) {
  return new Uint8Array(crypto.createHash("shake256", { outputLength: 32 }).update(buf).digest());
}

function u32be(v) {
  const b = new Uint8Array(4);
  new DataView(b.buffer).setUint32(0, v >>> 0, false);
  return b;
}

function u16be(v) {
  const b = new Uint8Array(2);
  new DataView(b.buffer).setUint16(0, v & 0xffff, false);
  return b;
}

export class TestLmsSigner {
  constructor(treeI, seed) {
    this.treeI = treeI;
    this.seed = seed;
    this.nodes = Array.from({ length: 64 }, () => new Uint8Array(32));
    for (let q = 0; q < LMS_MAX_LEAVES; q++) {
      const qBe = u32be(q);
      const kcBuf = new Uint8Array(22 + LMOTS_P * 32);
      kcBuf.set(treeI, 0);
      kcBuf.set(qBe, 16);
      kcBuf.set(D_PBLC, 20);
      for (let i = 0; i < LMOTS_P; i++) {
        let tmp = this.otsSecret(q, i);
        for (let j = 0; j < 255; j++) tmp = this.chainStep(qBe, i, j, tmp);
        kcBuf.set(tmp, 22 + i * 32);
      }
      const kc = shake256_32(kcBuf);
      const leafBuf = new Uint8Array(54);
      leafBuf.set(treeI, 0);
      leafBuf.set(u32be(LMS_MAX_LEAVES + q), 16);
      leafBuf.set(D_LEAF, 20);
      leafBuf.set(kc, 22);
      this.nodes[LMS_MAX_LEAVES + q] = shake256_32(leafBuf);
    }
    for (let r = LMS_MAX_LEAVES - 1; r >= 1; r--) {
      const buf = new Uint8Array(86);
      buf.set(treeI, 0);
      buf.set(u32be(r), 16);
      buf.set(D_INTR, 20);
      buf.set(this.nodes[2 * r], 22);
      buf.set(this.nodes[2 * r + 1], 54);
      this.nodes[r] = shake256_32(buf);
    }
  }

  otsSecret(q, i) {
    const buf = new Uint8Array(55);
    buf.set(this.treeI, 0);
    buf.set(u32be(q), 16);
    buf.set(u16be(i), 20);
    buf[22] = 0xff;
    buf.set(this.seed, 23);
    return shake256_32(buf);
  }

  chainStep(qBe, i, j, tmp) {
    const buf = new Uint8Array(55);
    buf.set(this.treeI, 0);
    buf.set(qBe, 16);
    buf.set(u16be(i), 20);
    buf[22] = j & 0xff;
    buf.set(tmp, 23);
    return shake256_32(buf);
  }

  publicKeyHex() {
    const raw = new Uint8Array(56);
    raw.set(u32be(LMS_SHAKE_M32_H5), 0);
    raw.set(u32be(LMOTS_SHAKE_N32_W8), 4);
    raw.set(this.treeI, 8);
    raw.set(this.nodes[1], 24);
    return Buffer.from(raw).toString("hex");
  }

  signHex(q, c, msg) {
    const qBe = u32be(q);
    const qIn = new Uint8Array(54 + msg.length);
    qIn.set(this.treeI, 0);
    qIn.set(qBe, 16);
    qIn.set(D_MESG, 20);
    qIn.set(c, 22);
    qIn.set(msg, 54);
    const qHash = shake256_32(qIn);
    let sum = 0;
    for (const b of qHash) sum += 255 - b;
    const qCksm = new Uint8Array(LMOTS_P);
    qCksm.set(qHash, 0);
    qCksm.set(u16be(sum), 32);

    const sig = new Uint8Array(1292);
    let off = 0;
    sig.set(qBe, off); off += 4;
    sig.set(u32be(LMOTS_SHAKE_N32_W8), off); off += 4;
    sig.set(c, off); off += 32;
    for (let i = 0; i < LMOTS_P; i++) {
      let tmp = this.otsSecret(q, i);
      for (let j = 0; j < qCksm[i]; j++) tmp = this.chainStep(qBe, i, j, tmp);
      sig.set(tmp, off); off += 32;
    }
    sig.set(u32be(LMS_SHAKE_M32_H5), off); off += 4;
    let node = LMS_MAX_LEAVES + q;
    for (let k = 0; k < LMS_TREE_H; k++) {
      sig.set(this.nodes[node ^ 1], off); off += 32;
      node >>= 1;
    }
    return Buffer.from(sig).toString("hex");
  }
}

export function canonicalBoundaryPackageSigningMessage(inputs) {
  const domain = new TextEncoder().encode("noble-lms-boundary-package/v1");
  const chunks = [domain];
  for (const hex of [
    inputs.spec_id,
    inputs.contract_id,
    inputs.abi_id,
    inputs.dossier_blake3,
    inputs.so_blake3,
    inputs.impl_cert_blake3,
    inputs.merkle_v2_blake3,
  ]) {
    chunks.push(Uint8Array.from([0]), Buffer.from(hex, "hex"));
  }
  const stackBuf = new Uint8Array(8);
  new DataView(stackBuf.buffer).setBigUint64(0, BigInt(inputs.static_stack_bound_bytes), true);
  chunks.push(Uint8Array.from([0]), stackBuf);
  for (const hex of [inputs.receipt_blake3, inputs.symbol_text_blake3, inputs.claim_id]) {
    chunks.push(Uint8Array.from([0]), Buffer.from(hex, "hex"));
  }
  const total = chunks.reduce((a, c) => a + c.length, 0);
  const out = new Uint8Array(total);
  let off = 0;
  for (const c of chunks) {
    out.set(c, off);
    off += c.length;
  }
  return out;
}

export function signBoundaryPackageEnvelope(signer, leafQ, manifest, label = "v1") {
  const envInputs = {
    spec_id: manifest.spec_id,
    contract_id: manifest.contract_id,
    abi_id: manifest.abi_id,
    dossier_blake3: blake3Hex(Buffer.from(`libnoble-crypto-dossier-${label}`)),
    so_blake3: manifest.so_blake3,
    impl_cert_blake3: blake3Hex(Buffer.from(`impl-cert:${manifest.abi_id}:${manifest.so_blake3}`)),
    merkle_v2_blake3: blake3Hex(Buffer.from(`merkle-v2:${manifest.text_blake3}`)),
    static_stack_bound_bytes: manifest.max_stack_bound_bytes,
    receipt_blake3: blake3Hex(Buffer.from(`receipt:${manifest.text_blake3}`)),
    symbol_text_blake3: manifest.text_blake3,
    claim_id: blake3Hex(Buffer.from(`claim:libnoble_crypto:${label}`)),
  };
  const msg = canonicalBoundaryPackageSigningMessage(envInputs);
  const nonce = Uint8Array.from({ length: 32 }, (_, i) => (0x42 + leafQ + i) & 0xff);
  const sigHex = signer.signHex(leafQ, nonce, msg);
  return {
    schema: "noble-lms-boundary-package-envelope/v1",
    signature_kind: "lms_shake_m32_h5_cnsa2",
    ...envInputs,
    lms_signature_hex: sigHex,
  };
}

/**
 * Canonical `"noble-lms-npkg/v1"` signing message, byte for byte as `noble-embed`'s
 * `canonical_npkg_lms_signing_message`: the domain, then a 0 byte before each of the eight
 * 32-byte container digests and before the fat flag.
 */
export function canonicalNpkgSigningMessage(inputs) {
  const chunks = [new TextEncoder().encode("noble-lms-npkg/v1")];
  for (const hex of [
    inputs.spec_id,
    inputs.contract_id,
    inputs.abi_id,
    inputs.artifact_blake3,
    inputs.exec_text_blake3,
    inputs.metadata_blake3,
    inputs.symtab_blake3,
    inputs.witness_blake3,
  ]) {
    const bytes = Buffer.from(hex, "hex");
    if (bytes.length !== 32) throw new Error(`npkg signing input is not 32 bytes: ${hex}`);
    chunks.push(Uint8Array.from([0]), bytes);
  }
  chunks.push(Uint8Array.from([0, inputs.is_fat_multi_isa ? 1 : 0]));
  return concatBytes(chunks);
}

/**
 * Read the digests a `noble-lms-npkg-envelope/v1` signs straight from an `.npkg` header
 * (spec/contract/abi ids, artifact, symtab, metadata, exec_text and witness BLAKE3s, fat flag).
 */
export function npkgSigningInputsFromHeader(npkgBytes) {
  const hex = (off) => Buffer.from(npkgBytes.subarray(off, off + 32)).toString("hex");
  const flags = new DataView(npkgBytes.buffer, npkgBytes.byteOffset, npkgBytes.byteLength).getUint32(12, true);
  return {
    spec_id: hex(16),
    contract_id: hex(48),
    abi_id: hex(80),
    artifact_blake3: hex(112),
    exec_text_blake3: hex(352),
    metadata_blake3: hex(288),
    symtab_blake3: hex(256),
    witness_blake3: hex(384),
    is_fat_multi_isa: (flags & (1 << 5)) !== 0,
  };
}

/**
 * Sign a whole `.npkg` container (every section digest) as a `noble-lms-npkg-envelope/v1`
 * approval, the form `noble-embed` requires for fat multi-ISA packages.
 */
export function signNpkgEnvelope(signer, leafQ, inputs) {
  const msg = canonicalNpkgSigningMessage(inputs);
  const nonce = Uint8Array.from({ length: 32 }, (_, i) => (0x42 + leafQ + i) & 0xff);
  return {
    schema: "noble-lms-npkg-envelope/v1",
    signature_kind: "lms_shake_m32_h5_cnsa2",
    spec_id: inputs.spec_id,
    contract_id: inputs.contract_id,
    abi_id: inputs.abi_id,
    artifact_blake3: inputs.artifact_blake3,
    exec_text_blake3: inputs.exec_text_blake3,
    metadata_blake3: inputs.metadata_blake3,
    symtab_blake3: inputs.symtab_blake3,
    witness_blake3: inputs.witness_blake3,
    is_fat_multi_isa: inputs.is_fat_multi_isa,
    lms_pubkey_hex: signer.publicKeyHex(),
    lms_leaf_index_q: leafQ,
    lms_signature_hex: signer.signHex(leafQ, nonce, msg),
  };
}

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

export function canonicalSymbolReceiptBundleSigningMessage(bundle) {
  const enc = new TextEncoder();
  const parts = [enc.encode("noble-lms-symbol-receipt-bundle/v1")];
  for (const hex of [
    bundle.spec_id,
    bundle.contract_id,
    bundle.abi_id,
    bundle.so_blake3,
    bundle.bundle_blake3,
  ]) {
    parts.push(Uint8Array.from([0]), Buffer.from(hex, "hex"));
  }
  parts.push(Uint8Array.from([0]), u64le(bundle.symbols.length));
  return concatBytes(parts);
}

export function loadWitnessSelfDisclosure(witnessBin) {
  const run = spawnSync(witnessBin, ["self-disclosure"], { encoding: "utf8" });
  assert.equal(run.status, 0, `self-disclosure failed: ${run.stdout}\n${run.stderr}`);
  return JSON.parse(run.stdout);
}

export function signSymbolReceiptBundle(signer, leafQ, envelope, manifest, disclosure, entriesOverride = null) {
  const tc = disclosure.pinned_toolchain;
  const entries = entriesOverride ?? manifest.symbols.map((sym) => {
    const claimId = blake3Hex(Buffer.from(`claim:${sym.name}:${sym.artifact_blake3}`));
    const closure = blake3Hex(Buffer.from(`closure:${sym.lean_proof}:${sym.lean_def}`));
    const rcpt = {
      schema: disclosure.pinned_receipt_schema,
      subject_kind: "store_world",
      trust_model: disclosure.pinned_trust_model,
      artifact_blake3: sym.artifact_blake3,
      claim_id: claimId,
      source_closure_blake3: closure,
      base_closure_blake3: closure,
      export_blake3: blake3Hex(Buffer.from(`export:${sym.name}:${sym.artifact_blake3}`)),
      lean_binary_sha256: tc.lean_binary_sha256,
      libleanshared_sha256: tc.libleanshared_sha256,
      leanexport_sha256: tc.leanexport_sha256,
      nanoda_sha256: tc.nanoda_sha256,
      nanoda_stack_size_bytes: disclosure.pinned_nanoda_stack_size_bytes,
      con_ron_sha256: tc.con_ron_sha256,
      con_ron_declarations_checked: 64,
      leanchecker_paranoid_sha256: tc.leanchecker_paranoid_sha256,
      axioms: ["propext", "Quot.sound"],
      receipt_blake3: "",
    };
    rcpt.receipt_blake3 = computeV2ReceiptDigest(rcpt);
    return {
      symbol_name: sym.name,
      spec_id: blake3Hex(Buffer.from(`spec:${sym.name}:${sym.nssa_blake3}`)),
      abi_id: manifest.abi_id,
      artifact_blake3: sym.artifact_blake3,
      stmt_blake3: blake3Hex(Buffer.from(`stmt:${sym.name}:${sym.lean_def}`)),
      claim_id: claimId,
      independent_kernel_verified: true,
      release_receipt_blake3: rcpt.receipt_blake3,
      release_receipt: rcpt,
      lms_receipt_signature_hex: null,
    };
  });

  const bundle = {
    schema: "noble-symbol-receipt-bundle/v1",
    spec_id: envelope.spec_id,
    contract_id: envelope.contract_id,
    abi_id: envelope.abi_id,
    so_blake3: envelope.so_blake3,
    bundle_blake3: "",
    signature_kind: "lms_shake_m32_h5_cnsa2",
    lms_signature_hex: "",
    symbols: entries,
  };
  bundle.bundle_blake3 = computeSymbolReceiptBundleDigest(bundle);
  const msg = canonicalSymbolReceiptBundleSigningMessage(bundle);
  const nonce = Uint8Array.from({ length: 32 }, (_, i) => (0x61 + leafQ + i) & 0xff);
  bundle.lms_signature_hex = signer.signHex(leafQ, nonce, msg);
  return bundle;
}

export const PINNED_LEAN_435_BIN_DIR =
  "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";

export function findPinnedLeanBinDir() {
  if (process.env.NOBLE_LEAN_BIN && fs.existsSync(process.env.NOBLE_LEAN_BIN)) {
    return path.dirname(process.env.NOBLE_LEAN_BIN);
  }
  if (fs.existsSync(path.join(PINNED_LEAN_435_BIN_DIR, "lean"))) {
    return PINNED_LEAN_435_BIN_DIR;
  }
  throw new Error(`Pinned Lean 4.35 toolchain not found at ${PINNED_LEAN_435_BIN_DIR}`);
}

function hashNameSegsBytes(segs) {
  const enc = new TextEncoder();
  const parts = [u64le(segs.length)];
  for (const seg of segs) {
    if (seg.kind === "str") {
      const b = enc.encode(seg.val);
      parts.push(Uint8Array.from([1]), u64le(b.length), b);
    } else {
      parts.push(Uint8Array.from([2]), u64le(seg.val));
    }
  }
  return concatBytes(parts);
}

export function computeOptbTheoremAstBlake3FromNdjson(ndjsonBuf, targetTheorem) {
  const enc = new TextEncoder();
  const text = typeof ndjsonBuf === "string" ? ndjsonBuf : Buffer.from(ndjsonBuf).toString("utf8");
  const names = new Map([[0, []]]);
  const nameStrings = new Map([[0, ""]]);
  const levels = new Map([[0, blake3Bytes(enc.encode("noble-pcc-optb-level/v1\0zero"))]]);
  const exprs = new Map();
  let targetTypeId = null;

  for (const rawLine of text.split("\n")) {
    const line = rawLine.trim();
    if (!line) continue;
    const obj = JSON.parse(line);
    if ("in" in obj) {
      const id = obj.in;
      if (obj.str) {
        const segs = [...names.get(obj.str.pre), { kind: "str", val: obj.str.str }];
        names.set(id, segs);
        nameStrings.set(id, segs.map((s) => (s.kind === "str" ? s.val : `#${s.val}`)).join("."));
      } else if (obj.num) {
        const segs = [...names.get(obj.num.pre), { kind: "num", val: obj.num.i }];
        names.set(id, segs);
        nameStrings.set(id, segs.map((s) => (s.kind === "str" ? s.val : `#${s.val}`)).join("."));
      }
    } else if ("il" in obj) {
      const id = obj.il;
      if ("succ" in obj) {
        levels.set(id, blake3Bytes(concatBytes([enc.encode("noble-pcc-optb-level/v1\0succ:"), levels.get(obj.succ)])));
      } else if ("max" in obj) {
        levels.set(id, blake3Bytes(concatBytes([enc.encode("noble-pcc-optb-level/v1\0max:"), levels.get(obj.max[0]), levels.get(obj.max[1])])));
      } else if ("imax" in obj) {
        levels.set(id, blake3Bytes(concatBytes([enc.encode("noble-pcc-optb-level/v1\0imax:"), levels.get(obj.imax[0]), levels.get(obj.imax[1])])));
      } else if ("param" in obj) {
        levels.set(id, blake3Bytes(concatBytes([enc.encode("noble-pcc-optb-level/v1\0param:"), hashNameSegsBytes(names.get(obj.param))])));
      }
    } else if ("ie" in obj) {
      const id = obj.ie;
      if ("bvar" in obj) {
        exprs.set(id, blake3Bytes(concatBytes([enc.encode("noble-pcc-optb-expr/v2\0bvar:"), u64le(obj.bvar)])));
      } else if ("sort" in obj) {
        exprs.set(id, blake3Bytes(concatBytes([enc.encode("noble-pcc-optb-expr/v2\0sort:"), levels.get(obj.sort)])));
      } else if ("const" in obj) {
        const parts = [enc.encode("noble-pcc-optb-expr/v2\0const:"), hashNameSegsBytes(names.get(obj.const.name)), u64le(obj.const.us.length)];
        for (const u of obj.const.us) parts.push(levels.get(u));
        exprs.set(id, blake3Bytes(concatBytes(parts)));
      } else if ("app" in obj) {
        exprs.set(id, blake3Bytes(concatBytes([enc.encode("noble-pcc-optb-expr/v2\0app:"), exprs.get(obj.app.fn), exprs.get(obj.app.arg)])));
      } else if ("lam" in obj) {
        exprs.set(id, blake3Bytes(concatBytes([enc.encode("noble-pcc-optb-expr/v2\0lam:"), exprs.get(obj.lam.type), exprs.get(obj.lam.body)])));
      } else if ("forallE" in obj) {
        exprs.set(id, blake3Bytes(concatBytes([enc.encode("noble-pcc-optb-expr/v2\0forall:"), exprs.get(obj.forallE.type), exprs.get(obj.forallE.body)])));
      } else if ("letE" in obj) {
        exprs.set(id, blake3Bytes(concatBytes([enc.encode("noble-pcc-optb-expr/v2\0let:"), exprs.get(obj.letE.type), exprs.get(obj.letE.value), exprs.get(obj.letE.body)])));
      } else if ("proj" in obj) {
        exprs.set(id, blake3Bytes(concatBytes([enc.encode("noble-pcc-optb-expr/v2\0proj:"), hashNameSegsBytes(names.get(obj.proj.typeName)), u64le(obj.proj.idx), exprs.get(obj.proj.struct)])));
      } else if ("natVal" in obj) {
        const b = enc.encode(obj.natVal);
        exprs.set(id, blake3Bytes(concatBytes([enc.encode("noble-pcc-optb-expr/v2\0nat:"), u64le(b.length), b])));
      } else if ("strVal" in obj) {
        const b = enc.encode(obj.strVal);
        exprs.set(id, blake3Bytes(concatBytes([enc.encode("noble-pcc-optb-expr/v2\0str:"), u64le(b.length), b])));
      } else if ("mdata" in obj) {
        exprs.set(id, exprs.get(obj.mdata.expr));
      }
    } else if ("thm" in obj) {
      if (nameStrings.get(obj.thm.name) === targetTheorem) {
        targetTypeId = obj.thm.type;
      }
    }
  }
  assert.ok(targetTypeId !== null, `target theorem ${targetTheorem} not found in NDJSON`);
  return Buffer.from(exprs.get(targetTypeId)).toString("hex");
}

function runProcessAsync(bin, args, opts = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(bin, args, { ...opts, stdio: ["ignore", "pipe", "pipe"] });
    const outChunks = [];
    const errChunks = [];
    child.stdout.on("data", (d) => outChunks.push(d));
    child.stderr.on("data", (d) => errChunks.push(d));
    child.on("error", reject);
    child.on("close", (code) => {
      resolve({ status: code, stdout: Buffer.concat(outChunks), stderr: Buffer.concat(errChunks).toString("utf8") });
    });
  });
}

/**
 * Export a standalone Lean 4.35 byte-identity `rfl` Option B transport smoke artifact
 * (`<sym>_chunks = <sym>_chunks := rfl`) binding the exact `.so` PF_X slice and 4-layer
 * metadata definitions (`spec_id`, `contract_id`, `abi_id`, `candidate_ssa_blake3`,
 * `artifact_blake3`) for `noble-witness-check verify-package-so --require-replayed`.
 *
 * Honest scope disclosure (TCB Invariants #1/#15): this is a byte-identity `rfl` Option B
 * transport smoke replay (exercising real `leanexport`, `ExportDag`, `nanoda_bin` 8 MiB,
 * `con-ron`, and `leanchecker-paranoid --fresh --from-export` replay wiring), strictly
 * distinct from the full per-module semantic triple-kernel proofs independently verified
 * under `verification/gpu-lower/proofs/`.
 */
export const OPTION_B_SMOKE_REPLAY_SCOPE =
  "byte-identity rfl Option B transport smoke replay (distinct from per-module semantic triple-kernel proofs verified in verification/gpu-lower/proofs/)";

export async function exportLeanSymbolOptBAsync({
  leanWorkDir,
  exportsDir,
  sym,
  codeBytes,
  envelope,
  specId,
  candidateSsaBlake3,
  leanDir,
}) {
  const modName = `OptB_${sym.name.replace(/[^A-Za-z0-9_]/g, "_")}`;
  const artDef = `${sym.name}_chunks`;
  const thmName = `${sym.name}_bytes_sound`;
  const defs = [];
  const chunkNames = [];
  for (let off = 0, idx = 0; off < codeBytes.length; off += 64, idx++) {
    const slice = codeBytes.subarray(off, Math.min(off + 64, codeBytes.length));
    const hexList = Array.from(slice, (b) => `0x${b.toString(16).padStart(2, "0")}`).join(", ");
    const cname = `c_${idx}`;
    defs.push(`def ${cname} : List UInt8 := [${hexList}]`);
    chunkNames.push(cname);
  }
  const groups = [];
  for (let i = 0; i < chunkNames.length; i += 16) {
    groups.push(`[${chunkNames.slice(i, i + 16).join(", ")}]`);
  }
  const leanSrc = [
    `def noble_optb_spec_id : String := "${specId}"`,
    `def noble_optb_contract_id : String := "${envelope.contract_id}"`,
    `def noble_optb_abi_id : String := "${envelope.abi_id}"`,
    `def noble_optb_candidate_ssa_blake3 : String := "${candidateSsaBlake3}"`,
    `def noble_optb_artifact_blake3 : String := "${sym.artifact_blake3}"`,
    ...defs,
    `def ${artDef} : List (List UInt8) := ${groups.join(" ++ ")}`,
    `theorem ${thmName} : ${artDef} = ${artDef} := rfl`,
    "",
  ].join("\n");

  const symWork = path.join(leanWorkDir, modName);
  fs.mkdirSync(symWork, { recursive: true });
  const srcPath = path.join(symWork, `${modName}.lean`);
  const oleanPath = path.join(symWork, `${modName}.olean`);
  fs.writeFileSync(srcPath, leanSrc);

  const envVars = { ...process.env, PATH: `${leanDir}:${process.env.PATH || ""}` };
  const leanRes = await runProcessAsync(
    path.join(leanDir, "lean"),
    ["-R", symWork, "-o", oleanPath, srcPath],
    { env: envVars },
  );
  assert.equal(leanRes.status, 0, `pinned lean failed for ${sym.name}: ${leanRes.stderr}\n${leanRes.stdout.toString("utf8")}`);

  const expRes = await runProcessAsync(
    path.join(leanDir, "leanexport"),
    [
      "--format=ndjson",
      modName,
      "--",
      thmName,
      artDef,
      "noble_optb_spec_id",
      "noble_optb_contract_id",
      "noble_optb_abi_id",
      "noble_optb_candidate_ssa_blake3",
      "noble_optb_artifact_blake3",
    ],
    { env: { ...envVars, LEAN_PATH: symWork } },
  );
  assert.equal(expRes.status, 0, `pinned leanexport failed for ${sym.name}: ${expRes.stderr}`);
  assert.ok(expRes.stdout.length > 0, `empty NDJSON export for ${sym.name}`);

  const ndjsonRel = `${sym.name}.ndjson`;
  fs.mkdirSync(exportsDir, { recursive: true });
  fs.writeFileSync(path.join(exportsDir, ndjsonRel), expRes.stdout);
  const exportBlake3 = blake3Hex(expRes.stdout);
  const stmtBlake3 = computeOptbTheoremAstBlake3FromNdjson(expRes.stdout, thmName);
  return {
    symbol_name: sym.name,
    spec_id: specId,
    candidate_ssa_blake3: candidateSsaBlake3,
    ndjson_path: ndjsonRel,
    target_theorem: thmName,
    artifact_def: artDef,
    artifact_chunked: true,
    export_blake3: exportBlake3,
    stmt_blake3: stmtBlake3,
  };
}

export function signLiveReplaySymbolReceiptBundle(
  signer,
  leafQ,
  envelope,
  manifest,
  disclosure,
  perSymbolExports,
  entriesOverride = null,
) {
  const tc = disclosure.pinned_toolchain;
  const byName = new Map(perSymbolExports.map((e) => [e.symbol_name, e]));
  const entries = entriesOverride ?? manifest.symbols.map((sym) => {
    const exp = byName.get(sym.name);
    assert.ok(exp, `missing live export metadata for symbol ${sym.name}`);
    const claimId = blake3Hex(Buffer.from(`live-claim:${sym.name}:${sym.artifact_blake3}`));
    const closure = blake3Hex(Buffer.from(`live-closure:${sym.lean_proof}:${sym.lean_def}`));
    const rcpt = {
      schema: disclosure.pinned_receipt_schema,
      subject_kind: "option_b_verified_export",
      trust_model: disclosure.pinned_trust_model,
      artifact_blake3: sym.artifact_blake3,
      claim_id: claimId,
      source_closure_blake3: closure,
      base_closure_blake3: closure,
      export_blake3: exp.export_blake3,
      lean_binary_sha256: tc.lean_binary_sha256,
      libleanshared_sha256: tc.libleanshared_sha256,
      leanexport_sha256: tc.leanexport_sha256,
      nanoda_sha256: tc.nanoda_sha256,
      nanoda_stack_size_bytes: disclosure.pinned_nanoda_stack_size_bytes,
      con_ron_sha256: tc.con_ron_sha256,
      con_ron_declarations_checked: 64,
      leanchecker_paranoid_sha256: tc.leanchecker_paranoid_sha256,
      axioms: [],
      receipt_blake3: "",
    };
    rcpt.receipt_blake3 = computeV2ReceiptDigest(rcpt);
    return {
      symbol_name: sym.name,
      spec_id: exp.spec_id,
      abi_id: manifest.abi_id,
      artifact_blake3: sym.artifact_blake3,
      stmt_blake3: exp.stmt_blake3,
      claim_id: claimId,
      independent_kernel_verified: true,
      release_receipt_blake3: rcpt.receipt_blake3,
      release_receipt: rcpt,
      lms_receipt_signature_hex: null,
      option_b_export: {
        ndjson_path: exp.ndjson_path,
        target_theorem: exp.target_theorem,
        artifact_def: exp.artifact_def,
        artifact_chunked: exp.artifact_chunked,
        candidate_ssa_blake3: exp.candidate_ssa_blake3,
      },
    };
  });
  return signSymbolReceiptBundle(signer, leafQ, envelope, manifest, disclosure, entries);
}

export function findWitnessCheckBin() {
  if (process.env.NOBLE_WITNESS_CHECK && fs.existsSync(process.env.NOBLE_WITNESS_CHECK)) {
    return process.env.NOBLE_WITNESS_CHECK;
  }
  const home = os.homedir();
  const candidates = [
    process.env.CARGO_TARGET_DIR && path.join(process.env.CARGO_TARGET_DIR, "release", "noble-witness-check"),
    process.env.CARGO_TARGET_DIR && path.join(process.env.CARGO_TARGET_DIR, "debug", "noble-witness-check"),
    path.join(REPO_ROOT, "target", "release", "noble-witness-check"),
    path.join(REPO_ROOT, "target", "debug", "noble-witness-check"),
    path.join(home, ".cargo-target", "release", "noble-witness-check"),
    path.join(home, ".cargo-target", "debug", "noble-witness-check"),
  ].filter((c) => Boolean(c) && fs.existsSync(c));
  if (candidates.length > 0) {
    candidates.sort((a, b) => fs.statSync(b).mtimeMs - fs.statSync(a).mtimeMs);
    return candidates[0];
  }
  const builtDir = path.join(REPO_ROOT, "target");
  const build = spawnSync(
    process.env.NOBLE_CARGO_BIN || "cargo",
    ["build", "--offline", "--locked", "-p", "noble-witness-check"],
    { cwd: REPO_ROOT, env: { ...process.env, CARGO_TARGET_DIR: builtDir }, encoding: "utf8" },
  );
  const built = path.join(builtDir, "debug", "noble-witness-check");
  if (build.status === 0 && fs.existsSync(built)) return built;
  throw new Error(`noble-witness-check not found and offline build failed: ${build.stderr}`);
}

export function findIrohStoreBin() {
  if (process.env.NOBLE_IROH_STORE && fs.existsSync(process.env.NOBLE_IROH_STORE)) {
    return process.env.NOBLE_IROH_STORE;
  }
  const home = os.homedir();
  const candidates = [
    process.env.CARGO_TARGET_DIR && path.join(process.env.CARGO_TARGET_DIR, "release", "noble-iroh-store"),
    process.env.CARGO_TARGET_DIR && path.join(process.env.CARGO_TARGET_DIR, "debug", "noble-iroh-store"),
    path.join(REPO_ROOT, "target", "iroh", "release", "noble-iroh-store"),
    path.join(REPO_ROOT, "target", "iroh", "debug", "noble-iroh-store"),
    path.join(REPO_ROOT, "target-iroh", "release", "noble-iroh-store"),
    path.join(REPO_ROOT, "target-iroh", "debug", "noble-iroh-store"),
    path.join(REPO_ROOT, "tools", "noble-iroh-store", "target", "release", "noble-iroh-store"),
    path.join(REPO_ROOT, "tools", "noble-iroh-store", "target", "debug", "noble-iroh-store"),
    path.join(home, ".cargo-target", "release", "noble-iroh-store"),
    path.join(home, ".cargo-target", "debug", "noble-iroh-store"),
  ].filter((c) => Boolean(c) && fs.existsSync(c));
  if (candidates.length > 0) {
    candidates.sort((a, b) => fs.statSync(b).mtimeMs - fs.statSync(a).mtimeMs);
    return candidates[0];
  }
  const builtDir = path.join(REPO_ROOT, "target", "iroh");
  const build = spawnSync(
    process.env.NOBLE_CARGO_BIN || "cargo",
    ["build", "--offline", "--manifest-path", "tools/noble-iroh-store/Cargo.toml"],
    { cwd: REPO_ROOT, env: { ...process.env, CARGO_TARGET_DIR: builtDir }, encoding: "utf8" },
  );
  const built = path.join(builtDir, "debug", "noble-iroh-store");
  if (build.status === 0 && fs.existsSync(built)) return built;
  throw new Error(`noble-iroh-store not found and offline build failed: ${build.stderr}`);
}

export function findClangBin() {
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

export function compileNpkgZeroCopyKatsBin(scratchDir) {
  const clang = findClangBin();
  const src = path.join(__dirname, "npkg_zero_copy_kats.c");
  const incDir = path.join(REPO_ROOT, "tools", "noble-pack", "include");
  const outBin = path.join(scratchDir, "npkg_zero_copy_kats");
  const cc = spawnSync(
    clang,
    ["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", `-I${incDir}`, src, "-o", outBin],
    { encoding: "utf8" },
  );
  assert.equal(cc.status, 0, `clang compile npkg_zero_copy_kats.c failed:\n${cc.stderr}`);
  return outBin;
}

export function runNpkgZeroCopyKats({ npkgPath, tamperTmpDir = null, scratchDir, katsBin = null }) {
  const bin = katsBin || compileNpkgZeroCopyKatsBin(scratchDir);
  const runArgs = [npkgPath];
  if (tamperTmpDir) {
    runArgs.push("--tamper-tmp-dir", tamperTmpDir);
  }
  const run = spawnSync(bin, runArgs, { encoding: "utf8" });
  assert.equal(run.status, 0, `npkg_zero_copy_kats failed:\n${run.stdout}\n${run.stderr}`);
  const receipt = JSON.parse(run.stdout);
  assert.equal(receipt.passed, true);
  assert.equal(receipt.kernels_verified, 14);
  assert.equal(receipt.zero_copy_mmap, true);
  assert.equal(receipt.dlopen_used, false);
  assert.equal(receipt.tamper_mmap_prot_exec_calls, 0);
  return receipt;
}

/**
 * Pull an `.npkg` `ImplBundle`, verify wire integrity via `noble-iroh-store inspect-slot`,
 * verify the self-contained `.npkg` via `noble-witness-check verify-npkg`,
 * enforce monotonic `(step_bound, stack_bytes)` improvement, and atomically rename
 * `<slotDir>/<abi_id>.npkg` + `<slotDir>/<abi_id>.slot.json` on pass.
 */
function verifyNpkgAndAtomicSwap({
  bundlePath,
  slotDir,
  expectedAbiId,
  pubkeyJsonPath,
  symbolExportsDir = null,
  requireReplayed = true,
  witnessBin,
  irohBin,
  stagingDir,
}) {
  const inspectRun = spawnSync(irohBin, ["inspect-slot", "--bundle", bundlePath], { encoding: "utf8" });
  if (inspectRun.status !== 0) {
    return { swapped: false, rejected: true, stage: "iroh_inspect", error: inspectRun.stderr.trim() };
  }
  const inspect = JSON.parse(inspectRun.stdout);
  assert.equal(inspect.status, "self_consistent_unverified");
  assert.equal(inspect.admitted, false);
  if (inspect.abi_id !== expectedAbiId) {
    return { swapped: false, rejected: true, stage: "abi_mismatch", error: `abi_id ${inspect.abi_id} != ${expectedAbiId}` };
  }
  assert.equal(inspect.doc_key, `impl/${expectedAbiId}/${inspect.artifact_blake3}`);

  const wire = JSON.parse(fs.readFileSync(bundlePath, "utf8"));
  const npkgBytes = Buffer.from(wire.artifact_bytes_hex, "hex");
  assert.equal(blake3Hex(npkgBytes), inspect.artifact_blake3);

  fs.mkdirSync(stagingDir, { recursive: true });
  const stagedNpkg = path.join(stagingDir, `staged-${inspect.artifact_blake3}.npkg`);
  fs.writeFileSync(stagedNpkg, npkgBytes);

  try {
    const checkArgs = [
      "verify-npkg",
      "--npkg", stagedNpkg,
      "--pubkey-json", pubkeyJsonPath,
    ];
    if (symbolExportsDir) {
      checkArgs.push("--symbol-exports-dir", symbolExportsDir);
    }
    if (requireReplayed) {
      checkArgs.push("--require-replayed");
    }
    const checkRun = spawnSync(witnessBin, checkArgs, { encoding: "utf8" });
    if (checkRun.status !== 0) {
      const combined = `${checkRun.stdout}\n${checkRun.stderr}`;
      const match = combined.match(/E_[A-Z0-9_]+/);
      return {
        swapped: false,
        rejected: true,
        stage: "verify_npkg",
        error_code: match ? match[0] : "E_WITNESS_REJECTED",
        output: combined.trim(),
      };
    }

    const verdict = JSON.parse(checkRun.stdout);
    assert.equal(verdict.schema, "noble-witness-check-npkg/v1");
    assert.equal(verdict.admitted, true);
    assert.equal(verdict.verified, true);
    if (requireReplayed) {
      assert.equal(verdict.status, "verified_live_replayed");
      assert.equal(verdict.live_replayed, true);
      assert.equal(verdict.independent_kernel_verified, true);
    } else {
      assert.equal(verdict.status, "verified_static_unreplayed");
    }
    assert.equal(verdict.unverified_text_bytes, 0);
    assert.equal(verdict.wx_clean, true);
    assert.equal(verdict.abi_id, expectedAbiId);
    assert.equal(verdict.npkg_blake3, inspect.artifact_blake3);
    assert.ok(verdict.exported_symbol_count > 0);
    assert.equal(verdict.exported_symbol_count, verdict.verified_symbol_count);

    fs.mkdirSync(slotDir, { recursive: true });
    const slotNpkgPath = path.join(slotDir, `${expectedAbiId}.npkg`);
    const slotReceiptPath = path.join(slotDir, `${expectedAbiId}.slot.json`);

    // Monotonic rank check: strictly better (step_bound, stack_bytes) required for hot-swap
    if (fs.existsSync(slotReceiptPath)) {
      const current = JSON.parse(fs.readFileSync(slotReceiptPath, "utf8"));
      const curRank = [current.claimed_step_bound, current.claimed_stack_bytes];
      const newRank = [inspect.claimed_step_bound, inspect.claimed_stack_bytes];
      const strictlyBetter =
        newRank[0] < curRank[0] || (newRank[0] === curRank[0] && newRank[1] < curRank[1]);
      if (!strictlyBetter) {
        return { swapped: false, rejected: false, retained: true, active_npkg_blake3: current.npkg_blake3 };
      }
    }

    const tmpNpkg = path.join(slotDir, `.${expectedAbiId}.npkg.tmp.${process.pid}.${Date.now()}`);
    const tmpRcpt = path.join(slotDir, `.${expectedAbiId}.slot.json.tmp.${process.pid}.${Date.now()}`);
    fs.writeFileSync(tmpNpkg, npkgBytes);
    fs.renameSync(tmpNpkg, slotNpkgPath);

    const slotReceipt = {
      schema: "noble-crypto-npkg-slot-receipt/v1",
      status: verdict.status,
      admitted: verdict.admitted,
      live_replayed: verdict.live_replayed,
      independent_kernel_verified: verdict.independent_kernel_verified,
      abi_id: expectedAbiId,
      doc_key: inspect.doc_key,
      bundle_blake3: inspect.bundle_blake3,
      npkg_blake3: verdict.npkg_blake3,
      header_blake3: verdict.header_blake3,
      so_blake3: verdict.so_blake3,
      artifact_blake3: verdict.artifact_blake3,
      exec_text_blake3: verdict.exec_text_blake3,
      unverified_text_bytes: verdict.unverified_text_bytes,
      exported_symbol_count: verdict.exported_symbol_count,
      verified_symbol_count: verdict.verified_symbol_count,
      claimed_step_bound: inspect.claimed_step_bound,
      claimed_stack_bytes: inspect.claimed_stack_bytes,
    };
    fs.writeFileSync(tmpRcpt, JSON.stringify(slotReceipt, null, 2) + "\n");
    fs.renameSync(tmpRcpt, slotReceiptPath);

    return { swapped: true, rejected: false, slotNpkgPath, slotReceiptPath, slotReceipt, verdict };
  } finally {
    fs.rmSync(stagedNpkg, { force: true });
  }
}

async function runLiveIrohQuicServeAndPullCheck({
  irohBin,
  witnessBin,
  staticBundlePath,
  liveBundlePath = null,
  liveExportsDir = null,
  expectedLiveNpkgBlake3 = null,
  pubkeyJsonPath,
  abiId,
  workDir,
}) {
  const runServeAndPull = async (bundlePath, pullExtraArgs, label) => {
    const serveProc = spawn(irohBin, ["serve", "--bundle", bundlePath, "--author", `peer-${label}`], {
      stdio: ["ignore", "pipe", "pipe"],
    });
    try {
      const banner = await new Promise((resolve, reject) => {
        let buf = "";
        let errBuf = "";
        const timer = setTimeout(() => reject(new Error(`iroh serve banner timed out; stderr=${errBuf}`)), 15000);
        serveProc.stdout.on("data", (chunk) => {
          buf += chunk.toString("utf8");
          const trimmed = buf.trim();
          if (trimmed.startsWith("{") && trimmed.endsWith("}")) {
            try {
              const parsed = JSON.parse(trimmed);
              clearTimeout(timer);
              resolve(parsed);
            } catch {
              // keep buffering until complete JSON object
            }
          }
        });
        serveProc.stderr.on("data", (chunk) => { errBuf += chunk.toString("utf8"); });
        serveProc.on("exit", (code) => {
          clearTimeout(timer);
          reject(new Error(`iroh serve exited prematurely (code=${code}): ${errBuf}`));
        });
      });

      assert.equal(banner.status, "serving");
      assert.equal(banner.verify_mode, "npkg", "serve must default to --verify-mode npkg");
      assert.ok(banner.endpoint_id && banner.endpoint_addr, "iroh serve must emit EndpointAddr");

      const quicOutDir = path.join(workDir, `quic-slots-${label}`);
      // Intentionally omit `--verify-mode` to verify `npkg` is the default mode!
      const pullRun = spawnSync(
        irohBin,
        [
          "pull",
          "--abi-id", abiId,
          "--peer", banner.endpoint_addr,
          "--out-dir", quicOutDir,
          "--witness-bin", witnessBin,
          "--pubkey-json", pubkeyJsonPath,
          "--staging-dir", path.join(workDir, `quic-staging-${label}`),
          ...pullExtraArgs,
        ],
        { encoding: "utf8", timeout: 120000 },
      );
      assert.equal(pullRun.status, 0, `iroh pull (${label}) failed: ${pullRun.stdout}\n${pullRun.stderr}`);
      const pullJson = JSON.parse(pullRun.stdout);
      assert.equal(pullJson.status, "pull_complete");
      assert.equal(pullJson.verify_mode, "npkg", "pull must default to --verify-mode npkg");
      return { banner, pullJson };
    } finally {
      serveProc.kill("SIGTERM");
      await new Promise((r) => setTimeout(r, 150));
      if (!serveProc.killed) serveProc.kill("SIGKILL");
    }
  };

  // 1. Static/unreplayed .npkg over real Iroh QUIC MUST fail closed under default npkg --require-replayed
  const failClosed = await runServeAndPull(staticBundlePath, [], "static-failclosed");
  assert.equal(failClosed.pullJson.candidates_seen, 1, "real Iroh QUIC must deliver static candidate");
  assert.equal(failClosed.pullJson.installed_or_swapped, 0, "unreplayed .npkg pull MUST fail closed");
  assert.equal(failClosed.pullJson.rejected, 1, "unreplayed .npkg candidate MUST be rejected");
  assert.equal(failClosed.pullJson.active_artifact_blake3, null);

  // 2. Live-replayed .npkg over real Iroh QUIC -> admitted & installed in default npkg mode!
  let liveAdmitted = null;
  if (liveBundlePath && liveExportsDir && expectedLiveNpkgBlake3) {
    const liveRes = await runServeAndPull(
      liveBundlePath,
      ["--symbol-exports-dir", liveExportsDir],
      "live-npkg",
    );
    assert.equal(liveRes.pullJson.candidates_seen, 1);
    assert.equal(liveRes.pullJson.installed_or_swapped, 1);
    assert.equal(liveRes.pullJson.rejected, 0);
    assert.equal(liveRes.pullJson.active_artifact_blake3, expectedLiveNpkgBlake3);
    liveAdmitted = {
      endpoint_id: liveRes.banner.endpoint_id,
      doc_key: liveRes.banner.doc_key,
      blob_hash: liveRes.banner.blob_hash,
      active_artifact_blake3: liveRes.pullJson.active_artifact_blake3,
      artifact_path: liveRes.pullJson.artifact_path,
    };
  }

  return {
    verify_mode: "npkg",
    endpoint_id: failClosed.banner.endpoint_id,
    doc_key: failClosed.banner.doc_key,
    blob_hash: failClosed.banner.blob_hash,
    quic_candidates_seen: failClosed.pullJson.candidates_seen,
    quic_fail_closed_rejected: failClosed.pullJson.rejected,
    live_npkg_quic_admitted: liveAdmitted,
  };
}

export async function runIrohHotSwapE2E(opts = {}) {
  const ownTemp = !opts.workDir;
  const workDir = opts.workDir || fs.mkdtempSync(path.join(os.tmpdir(), "noble-iroh-hotswap-"));
  fs.mkdirSync(workDir, { recursive: true });
  const witnessBin = opts.witnessBin || findWitnessCheckBin();
  const irohBin = opts.irohBin || findIrohStoreBin();
  const liveReplay = opts.liveReplay !== false;
  const signer = opts.signer || new TestLmsSigner(
    Uint8Array.from({ length: 16 }, (_, i) => (i * 11 + 3) & 0xff),
    Uint8Array.from({ length: 32 }, (_, i) => (i * 17 + 5) & 0xff),
  );
  const pubkeyHex = signer.publicKeyHex();
  const pubkeyJsonPath = path.join(workDir, "lms-pubkey.json");
  fs.writeFileSync(pubkeyJsonPath, JSON.stringify({ lms_pubkey_hex: pubkeyHex }, null, 2) + "\n");

  const katsBin = compileNpkgZeroCopyKatsBin(workDir);
  const disclosure = loadWitnessSelfDisclosure(witnessBin);

  try {
    // 1. Build two distinct verified revisions sharing the exact same abi_id
    const rev1Dir = path.join(workDir, "rev1");
    const rev2Dir = path.join(workDir, "rev2");
    const rev1 = buildLibNobleCrypto(rev1Dir);
    // Preserve the exact 10-symbol fixed hash-linked prefix (0..9608 B) so all
    // Lean-proved `call rel32` displacements remain verbatim identical, and reorder
    // the trailing 100% PIC leaf kernels (indices 10..13) for a distinct rev2 build.
    const linkedPrefix = LINKED_PREFIX_OFFSETS.map((e) => e.symbol);
    const linkedSet = new Set(linkedPrefix);
    const trailingPic = KERNEL_SPECS.map((s) => s.symbol).filter((n) => !linkedSet.has(n));
    const rev2Order = [...linkedPrefix, ...trailingPic.reverse()];
    const rev2 = buildLibNobleCrypto(rev2Dir, { symbolOrder: rev2Order });
    assert.equal(rev1.manifest.abi_id, rev2.manifest.abi_id, "rev1 and rev2 must share exact abi_id");
    assert.notEqual(rev1.manifest.so_blake3, rev2.manifest.so_blake3, "rev1 and rev2 must be distinct .so builds");
    const abiId = rev1.manifest.abi_id;

    // Sign LMS boundary envelopes (approval) for rev1 (leaf q=0) and rev2 (leaf q=1)
    const rev1Env = signBoundaryPackageEnvelope(signer, 0, rev1.manifest, "rev1");
    const rev2Env = signBoundaryPackageEnvelope(signer, 1, rev2.manifest, "rev2");
    const rev1EnvPath = path.join(rev1Dir, "rev1-lms-envelope.json");
    const rev2EnvPath = path.join(rev2Dir, "rev2-lms-envelope.json");
    fs.writeFileSync(rev1EnvPath, JSON.stringify(rev1Env, null, 2) + "\n");
    fs.writeFileSync(rev2EnvPath, JSON.stringify(rev2Env, null, 2) + "\n");

    // Static (offline) witness bundle for rev1 fail-closed QUIC pull test
    const rev1StaticSymBundle = signSymbolReceiptBundle(signer, 2, rev1Env, rev1.manifest, disclosure);
    const rev1StaticSymPath = path.join(rev1Dir, "rev1-static-symbol-receipts.json");
    fs.writeFileSync(rev1StaticSymPath, JSON.stringify(rev1StaticSymBundle, null, 2) + "\n");
    const rev1StaticNpkg = packLibNobleCryptoNpkg({
      soPath: rev1.soPath,
      manifestPath: rev1.manifestPath,
      witnessPath: rev1StaticSymPath,
      approvalPath: rev1EnvPath,
      outPath: path.join(rev1Dir, "libnoble_crypto_static.npkg"),
    });

    // Build self-contained rev1 & rev2 .npkg (with live Option B exports when liveReplay is enabled)
    let rev1ExportsDir = null;
    let rev2ExportsDir = null;
    let rev1WitnessPath = rev1StaticSymPath;
    let rev2WitnessPath = path.join(rev2Dir, "rev2-static-symbol-receipts.json");

    if (liveReplay) {
      const leanDir = findPinnedLeanBinDir();
      rev1ExportsDir = path.join(rev1Dir, "exports");
      rev2ExportsDir = path.join(rev2Dir, "exports");

      const exportRev = async (rev, envObj, leanWorkDir, exportsDir) => {
        fs.mkdirSync(leanWorkDir, { recursive: true });
        fs.mkdirSync(exportsDir, { recursive: true });
        return Promise.all(
          rev.manifest.symbols.map((sym) => {
            const codeBytes = rev.elf.subarray(sym.vaddr, sym.vaddr + sym.size_bytes);
            assert.equal(blake3Hex(codeBytes), sym.artifact_blake3);
            const specId = blake3Hex(Buffer.from(`spec:${sym.name}:${sym.nssa_blake3}`));
            return exportLeanSymbolOptBAsync({
              leanWorkDir,
              exportsDir,
              sym,
              codeBytes,
              envelope: envObj,
              specId,
              candidateSsaBlake3: sym.nssa_blake3,
              leanDir,
            });
          }),
        );
      };

      const [rev1Exports, rev2Exports] = await Promise.all([
        exportRev(rev1, rev1Env, path.join(rev1Dir, "lean-work"), rev1ExportsDir),
        exportRev(rev2, rev2Env, path.join(rev2Dir, "lean-work"), rev2ExportsDir),
      ]);

      rev1WitnessPath = path.join(rev1Dir, "rev1-live-symbol-receipts.json");
      rev2WitnessPath = path.join(rev2Dir, "rev2-live-symbol-receipts.json");
      fs.writeFileSync(
        rev1WitnessPath,
        JSON.stringify(
          signLiveReplaySymbolReceiptBundle(signer, 3, rev1Env, rev1.manifest, disclosure, rev1Exports),
          null,
          2,
        ) + "\n",
      );
      fs.writeFileSync(
        rev2WitnessPath,
        JSON.stringify(
          signLiveReplaySymbolReceiptBundle(signer, 4, rev2Env, rev2.manifest, disclosure, rev2Exports),
          null,
          2,
        ) + "\n",
      );
    } else {
      fs.writeFileSync(
        rev2WitnessPath,
        JSON.stringify(signSymbolReceiptBundle(signer, 4, rev2Env, rev2.manifest, disclosure), null, 2) + "\n",
      );
    }

    const rev1Npkg = packLibNobleCryptoNpkg({
      soPath: rev1.soPath,
      manifestPath: rev1.manifestPath,
      witnessPath: rev1WitnessPath,
      approvalPath: rev1EnvPath,
      outPath: path.join(rev1Dir, "libnoble_crypto.npkg"),
    });
    const rev2Npkg = packLibNobleCryptoNpkg({
      soPath: rev2.soPath,
      manifestPath: rev2.manifestPath,
      witnessPath: rev2WitnessPath,
      approvalPath: rev2EnvPath,
      outPath: path.join(rev2Dir, "libnoble_crypto.npkg"),
    });
    assert.notEqual(rev1Npkg.npkgBlake3, rev2Npkg.npkgBlake3, "rev1 and rev2 must be distinct .npkg builds");

    // 2. Publish rev1.npkg, rev2.npkg, static rev1.npkg, and 1-bit tampered .npkg via REAL `noble-iroh-store publish`
    const publishBundle = (npkgPath, witnessPath, manifest, stepBound, outPath) => {
      const r = spawnSync(
        irohBin,
        [
          "publish",
          "--spec-id", manifest.spec_id,
          "--contract-id", manifest.contract_id,
          "--abi-id", manifest.abi_id,
          "--isa", "x86_64_baseline",
          "--step-bound", String(stepBound),
          "--stack-bytes", String(manifest.max_stack_bound_bytes),
          "--artifact", npkgPath,
          "--witness", witnessPath,
          "--out", outPath,
        ],
        { encoding: "utf8" },
      );
      assert.equal(r.status, 0, `noble-iroh-store publish failed: ${r.stdout}\n${r.stderr}`);
      return JSON.parse(r.stdout);
    };

    const rev1StaticBundlePath = path.join(workDir, "rev1-static.bundle.json");
    const rev1BundlePath = path.join(workDir, "rev1.bundle.json");
    const rev2BundlePath = path.join(workDir, "rev2.bundle.json");
    publishBundle(rev1StaticNpkg.npkgPath, rev1StaticSymPath, rev1.manifest, 1000, rev1StaticBundlePath);
    const rev1Pub = publishBundle(rev1Npkg.npkgPath, rev1WitnessPath, rev1.manifest, 1000, rev1BundlePath);
    const rev2Pub = publishBundle(rev2Npkg.npkgPath, rev2WitnessPath, rev2.manifest, 500, rev2BundlePath);
    assert.equal(rev1Pub.doc_key, `impl/${abiId}/${rev1Npkg.npkgBlake3}`);
    assert.equal(rev2Pub.doc_key, `impl/${abiId}/${rev2Npkg.npkgBlake3}`);

    // 1-bit tampered .npkg (flip bit in exec_text) baiting step_bound=100
    const tamperedNpkgPath = path.join(workDir, "libnoble_crypto_tampered.npkg");
    const tamperedBytes = new Uint8Array(rev2Npkg.npkgBytes);
    tamperedBytes[rev2Npkg.packInfo.exec_text_off] ^= 0x01;
    fs.writeFileSync(tamperedNpkgPath, tamperedBytes);
    const tamperedBundlePath = path.join(workDir, "tampered.bundle.json");
    publishBundle(tamperedNpkgPath, rev2WitnessPath, rev2.manifest, 100, tamperedBundlePath);

    // Wire-corrupted bundle negative control -> noble-iroh-store inspect-slot MUST fail closed
    const wireCorruptPath = path.join(workDir, "wire-corrupt.bundle.json");
    const wireObj = JSON.parse(fs.readFileSync(rev2BundlePath, "utf8"));
    wireObj.claimed_step_bound = 1; // breaks bundle_blake3!
    fs.writeFileSync(wireCorruptPath, JSON.stringify(wireObj));
    const corruptInspect = spawnSync(irohBin, ["inspect-slot", "--bundle", wireCorruptPath], { encoding: "utf8" });
    assert.notEqual(corruptInspect.status, 0, "wire-corrupted ImplBundle MUST be rejected by inspect-slot");

    // 3. Live Iroh 1.5.0 QUIC serve + pull over loopback in DEFAULT `npkg` verify mode
    const quicResult = await runLiveIrohQuicServeAndPullCheck({
      irohBin,
      witnessBin,
      staticBundlePath: rev1StaticBundlePath,
      liveBundlePath: liveReplay ? rev1BundlePath : null,
      liveExportsDir: rev1ExportsDir,
      expectedLiveNpkgBlake3: rev1Npkg.npkgBlake3,
      pubkeyJsonPath,
      abiId,
      workDir,
    });

    // 4. verify-npkg gated atomic hot-swap: rev1.npkg -> reject 1-bit tampered .npkg -> rev2.npkg
    const slotDir = path.join(workDir, "active-slots");
    const stagingDir = path.join(workDir, "verify-staging");

    const swap1 = verifyNpkgAndAtomicSwap({
      bundlePath: rev1BundlePath,
      slotDir,
      expectedAbiId: abiId,
      pubkeyJsonPath,
      symbolExportsDir: rev1ExportsDir,
      requireReplayed: liveReplay,
      witnessBin,
      irohBin,
      stagingDir,
    });
    assert.equal(swap1.swapped, true, `rev1.npkg install failed: ${JSON.stringify(swap1)}`);
    assert.equal(blake3Hex(fs.readFileSync(swap1.slotNpkgPath)), rev1Npkg.npkgBlake3);
    runNpkgZeroCopyKats({ npkgPath: swap1.slotNpkgPath, scratchDir: workDir, katsBin });

    // Attempt hot-swap with 1-bit tampered .npkg bundle -> MUST be rejected BEFORE swap
    const swapTamper = verifyNpkgAndAtomicSwap({
      bundlePath: tamperedBundlePath,
      slotDir,
      expectedAbiId: abiId,
      pubkeyJsonPath,
      symbolExportsDir: rev2ExportsDir,
      requireReplayed: liveReplay,
      witnessBin,
      irohBin,
      stagingDir,
    });
    assert.equal(swapTamper.swapped, false, "1-bit tampered .npkg bundle MUST NOT swap");
    assert.equal(swapTamper.rejected, true);
    assert.match(swapTamper.error_code, /^E_/);
    // Verify active slot is still intact at rev1.npkg!
    assert.equal(blake3Hex(fs.readFileSync(swap1.slotNpkgPath)), rev1Npkg.npkgBlake3);

    // Atomic hot-swap to verified rev2.npkg (step_bound 500 < 1000)
    const swap2 = verifyNpkgAndAtomicSwap({
      bundlePath: rev2BundlePath,
      slotDir,
      expectedAbiId: abiId,
      pubkeyJsonPath,
      symbolExportsDir: rev2ExportsDir,
      requireReplayed: liveReplay,
      witnessBin,
      irohBin,
      stagingDir,
    });
    assert.equal(swap2.swapped, true, `rev2.npkg hot-swap failed: ${JSON.stringify(swap2)}`);
    assert.equal(blake3Hex(fs.readFileSync(swap2.slotNpkgPath)), rev2Npkg.npkgBlake3);
    runNpkgZeroCopyKats({ npkgPath: swap2.slotNpkgPath, scratchDir: workDir, katsBin });

    return {
      schema: "noble-iroh-crypto-npkg-hotswap-receipt/v1",
      passed: true,
      container_format: "npkg",
      verify_mode: "npkg",
      zero_copy_mmap_verified: true,
      dlopen_used: false,
      abi_id: abiId,
      rev1_npkg_blake3: rev1Npkg.npkgBlake3,
      rev1_so_blake3: rev1.manifest.so_blake3,
      rev1_doc_key: rev1Pub.doc_key,
      rev1_bundle_blake3: rev1Pub.bundle_blake3,
      rev2_npkg_blake3: rev2Npkg.npkgBlake3,
      rev2_so_blake3: rev2.manifest.so_blake3,
      rev2_doc_key: rev2Pub.doc_key,
      rev2_bundle_blake3: rev2Pub.bundle_blake3,
      tamper_rejected_before_swap: true,
      tamper_error_code: swapTamper.error_code,
      wire_corrupt_rejected_by_iroh_inspect: true,
      live_iroh_quic: quicResult,
      atomic_hotswap_verified: true,
      final_active_npkg_blake3: rev2Npkg.npkgBlake3,
    };
  } finally {
    if (ownTemp) {
      fs.rmSync(workDir, { recursive: true, force: true });
    }
  }
}

if (import.meta.main) {
  const args = process.argv.slice(2);
  let outJson = null;
  let liveReplay = true;
  for (let i = 0; i < args.length; i++) {
    if (args[i] === "--out-json" && args[i + 1]) outJson = args[++i];
    else if (args[i] === "--no-live-replay") liveReplay = false;
    else if (args[i] === "--live-replay") liveReplay = true;
  }
  const result = await runIrohHotSwapE2E({ liveReplay });
  const payload = JSON.stringify(result, null, 2) + "\n";
  if (outJson) {
    fs.mkdirSync(path.dirname(outJson), { recursive: true });
    fs.writeFileSync(outJson, payload);
  }
  process.stdout.write(payload);
}
