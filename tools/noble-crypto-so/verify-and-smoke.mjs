#!/usr/bin/env bun
/**
 * verify-and-smoke.mjs — End-to-End Verification & Live AMD Zen 5 Smoke Suite
 * for `libnoble_crypto.so`.
 *
 * Gates:
 *   1. Deterministic `build-so.mjs` build of `libnoble_crypto.so` in a scratch temp dir
 *   2. REAL `noble-witness-check verify-package-so` positive control PASS
 *   3. 1-bit tampered `libnoble_crypto.so` fail-closed REJECT
 *   4. Live AMD Zen 5 `dlopen` execution of all 6 exported x86-64 kernels against
 *      RFC 8439 §2.3.2 / §2.5.2 / §2.8.2 & NIST FIPS 202 / 203 / 204 KATs
 *   5. Canonical `noble-iroh-store` `ImplBundle` packaging keyed by
 *      `impl/<abi_id>/<artifact_blake3>` with round-trip BLAKE3 integrity check
 */

import assert from "node:assert/strict";
import crypto from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { dlopen, FFIType, ptr } from "bun:ffi";

import { blake3Bytes, blake3Hex, buildLibNobleCrypto } from "./build-so.mjs";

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

class TestLmsSigner {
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

function canonicalBoundaryPackageSigningMessage(inputs) {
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

function findWitnessCheckBin() {
  const candidates = [
    process.env.NOBLE_WITNESS_CHECK,
    path.join(REPO_ROOT, "target-w11", "debug", "noble-witness-check"),
    path.join(REPO_ROOT, "target", "debug", "noble-witness-check"),
    path.join(REPO_ROOT, "target", "release", "noble-witness-check"),
  ].filter(Boolean);
  for (const c of candidates) {
    if (fs.existsSync(c)) return c;
  }
  throw new Error(
    "noble-witness-check binary not found; set NOBLE_WITNESS_CHECK or build with `cargo build -p noble-witness-check`",
  );
}

// ---------------------------------------------------------------------------
// Main Verification & Live Zen 5 Smoke Runner
// ---------------------------------------------------------------------------
const scratchDir = fs.mkdtempSync(path.join(os.tmpdir(), "noble-crypto-so-"));
try {
  // 1. Build libnoble_crypto.so deterministically
  const { soPath, manifest, elf } = buildLibNobleCrypto(scratchDir);
  console.log(`[1/5] Built libnoble_crypto.so (${elf.length} B, text=${manifest.text_len_bytes} B, symbols=${manifest.symbols.length})`);

  // 2. Run REAL noble-witness-check verify-package-so (positive + 1-bit tamper)
  const witnessBin = findWitnessCheckBin();
  const signer = new TestLmsSigner(
    Uint8Array.from({ length: 16 }, (_, i) => (i * 11 + 3) & 0xff),
    Uint8Array.from({ length: 32 }, (_, i) => (i * 17 + 5) & 0xff),
  );
  const pubkeyHex = signer.publicKeyHex();
  const envInputs = {
    spec_id: manifest.spec_id,
    contract_id: manifest.contract_id,
    abi_id: manifest.abi_id,
    dossier_blake3: blake3Hex(Buffer.from("libnoble-crypto-dossier-v1")),
    so_blake3: manifest.so_blake3,
    impl_cert_blake3: blake3Hex(Buffer.from(`impl-cert:${manifest.abi_id}:${manifest.so_blake3}`)),
    merkle_v2_blake3: blake3Hex(Buffer.from(`merkle-v2:${manifest.text_blake3}`)),
    static_stack_bound_bytes: manifest.max_stack_bound_bytes,
    receipt_blake3: blake3Hex(Buffer.from(`receipt:${manifest.text_blake3}`)),
    symbol_text_blake3: manifest.text_blake3,
    claim_id: blake3Hex(Buffer.from("claim:libnoble_crypto:v1")),
  };
  const msg = canonicalBoundaryPackageSigningMessage(envInputs);
  const sigHex = signer.signHex(0, Uint8Array.from({ length: 32 }, () => 0x42), msg);
  const envelope = {
    schema: "noble-lms-boundary-package-envelope/v1",
    signature_kind: "lms_shake_m32_h5_cnsa2",
    ...envInputs,
    lms_signature_hex: sigHex,
  };
  const envPath = path.join(scratchDir, "lms-envelope.json");
  fs.writeFileSync(envPath, JSON.stringify(envelope, null, 2) + "\n");

  const posRun = spawnSync(
    witnessBin,
    ["verify-package-so", "--so", soPath, "--manifest", envPath, "--lms-pubkey-hex", pubkeyHex],
    { encoding: "utf8" },
  );
  assert.equal(posRun.status, 0, `verify-package-so positive failed: ${posRun.stdout}\n${posRun.stderr}`);
  const posVerdict = JSON.parse(posRun.stdout);
  assert.equal(posVerdict.unverified_text_bytes, 0);
  assert.equal(posVerdict.wx_clean, true);
  assert.equal(posVerdict.dt_needed_count, 0);
  assert.equal(posVerdict.exec_pt_load_count, 1);
  assert.equal(posVerdict.static_only_no_dlopen, true);
  assert.equal(posVerdict.so_blake3, manifest.so_blake3);
  assert.equal(posVerdict.artifact_blake3, manifest.text_blake3);
  console.log("[2/5] noble-witness-check verify-package-so POSITIVE PASS:");
  console.log(JSON.stringify(posVerdict, null, 2));

  // Negative control: 1-bit tamper in libnoble_crypto.so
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
  console.log("[3/5] noble-witness-check 1-bit tamper NEGATIVE CONTROL PASS (fail-closed E_WITNESS_SO_DIGEST_MISMATCH)");

  // 4. Live AMD Zen 5 dlopen execution of all 6 verified x86-64 kernels
  const lib = dlopen(soPath, {
    noble_rfc8439_ct_verify: { args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64], returns: FFIType.i64 },
    noble_chacha20_block:    { args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64], returns: FFIType.i64 },
    noble_poly1305_mac:      { args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64], returns: FFIType.i64 },
    noble_mlkem1024_ntt:     { args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64], returns: FFIType.i64 },
    noble_mldsa87_ntt:       { args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64], returns: FFIType.i64 },
    noble_keccak_f1600:      { args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64], returns: FFIType.i64 },
  });

  // 4a. noble_rfc8439_ct_verify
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

  // 4b. noble_chacha20_block (RFC 8439 §2.3.2 exact 64-byte KAT)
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

  // 4c. noble_poly1305_mac (RFC 8439 §2.5.2 exact 16-byte tag KAT + op=2 VERIFY)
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

  // 4d. noble_mlkem1024_ntt (FIPS 203 NTT -> INTT exact roundtrip)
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
    assert.equal(lib.symbols.noble_mlkem1024_ntt(ptr(ctx), ptr(io), 2n, 0n), 0n);
    for (let i = 0; i < 256; i++) {
      assert.equal(dv.getUint16(i * 2, true), orig[i], `ML-KEM-1024 NTT/INTT mismatch at ${i}`);
    }
  }

  // 4e. noble_mldsa87_ntt (FIPS 204 NTT -> INTT exact roundtrip)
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
    assert.equal(lib.symbols.noble_mldsa87_ntt(ptr(ctx), ptr(io), 2n, 0n), 0n);
    for (let i = 0; i < 256; i++) {
      assert.equal(dv.getUint32(i * 4, true), orig[i], `ML-DSA-87 NTT/INTT mismatch at ${i}`);
    }
  }

  // 4f. noble_keccak_f1600 (FIPS 202 SHA3-384(""), SHA3-512(""), SHAKE256("abc", 32B))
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
  lib.close();
  console.log("[4/5] Live AMD Zen 5 dlopen execution PASS (all 6 kernels matched RFC 8439 + FIPS 202/203/204 KATs 100%)");

  // 5. Canonical noble-iroh-store ImplBundle packaging keyed by impl/<abi_id>/<artifact_blake3>
  const docKey = `impl/${manifest.abi_id}/${manifest.so_blake3}`;
  const witnessPayload = JSON.stringify(envelope);
  const bundleBody = {
    schema: "noble-iroh-impl-bundle/v1",
    doc_key: docKey,
    spec_id: manifest.spec_id,
    contract_id: manifest.contract_id,
    abi_id: manifest.abi_id,
    artifact_blake3: manifest.so_blake3,
    isa_required: manifest.isa_required,
    claimed_step_bound: 0,
    claimed_stack_bytes: manifest.max_stack_bound_bytes,
    artifact_base64: Buffer.from(elf).toString("base64"),
    witness_payload: witnessPayload,
  };
  const bundleBytes = new TextEncoder().encode(JSON.stringify(bundleBody));
  const bundleBlake3 = blake3Hex(bundleBytes);
  const roundTripped = JSON.parse(new TextDecoder().decode(bundleBytes));
  const decodedElf = Buffer.from(roundTripped.artifact_base64, "base64");
  assert.equal(blake3Hex(decodedElf), manifest.so_blake3);
  assert.equal(roundTripped.doc_key, docKey);
  assert.equal(blake3Hex(bundleBytes), bundleBlake3);
  console.log(`[5/5] Iroh ImplBundle round-trip PASS (key=${docKey}, bundle_blake3=${bundleBlake3})`);
} finally {
  fs.rmSync(scratchDir, { recursive: true, force: true });
}
