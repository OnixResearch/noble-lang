#!/usr/bin/env bun
/**
 * iroh-bundle-hotswap.mjs — authenticated-bytes distribution and atomic hot-swap E2E.
 *
 * What this suite proves (and what it does NOT):
 *   - `noble-pack pack` + `noble-iroh-store publish` + QUIC serve/pull transport exact
 *     `.npkg` bytes, and the store fails closed when it cannot obtain independent proof
 *     evidence for them.
 *   - `noble-witness-check verify-npkg` authenticates the SP 800-208 LMS envelope over the
 *     exact package bytes and complete executable span, then a local atomic slot swap installs
 *     those authenticated bytes. The static verdict is `authenticated_unreplayed`
 *     (`admitted/verified=false`): this transport path never claims a proof.
 *   - 1-bit executable tamper and wire-corrupted bundles are rejected before any swap.
 *   - Zero-copy `mmap` KATs run from the installed authenticated package.
 *
 * The suite does NOT author symbol receipts, theorem statements, axiom lists, certificate
 * identifiers or `independent_kernel_verified` flags. Genuine StoreWorld receipts are transported
 * only through `evidence-transport.mjs`, which requires a complete externally produced evidence
 * directory and rederives every receipt through the trusted witness CLI.
 *
 * Usage:
 *   bun tools/noble-crypto-so/iroh-bundle-hotswap.mjs [--out-json <PATH>] [--no-iroh]
 */

import assert from "node:assert/strict";
import crypto from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawn, spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

import {
  blake3Hex,
  buildLibNobleCrypto,
  KERNEL_SPECS,
  LINKED_PREFIX_OFFSETS,
  packLibNobleCryptoNpkg,
} from "./build-so.mjs";
import {
  assertAuthenticatedUnreplayedVerdict,
  buildBoundaryPackageEnvelopeV2,
} from "./evidence-transport.mjs";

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

/**
 * Canonical `"noble-lms-npkg/v1"` signing message, byte for byte as `noble-embed`'s
 * `canonical_npkg_lms_signing_message`.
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

/** Read the digests a `noble-lms-npkg-envelope/v1` signs straight from an `.npkg` header. */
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

/** Sign a whole `.npkg` container (every section digest) as a `noble-lms-npkg-envelope/v1`. */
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

function newestExisting(candidates) {
  const found = candidates.filter((c) => Boolean(c) && fs.existsSync(c));
  if (found.length === 0) return null;
  found.sort((a, b) => fs.statSync(b).mtimeMs - fs.statSync(a).mtimeMs);
  return found[0];
}

export function findWitnessCheckBin() {
  if (process.env.NOBLE_WITNESS_CHECK && fs.existsSync(process.env.NOBLE_WITNESS_CHECK)) {
    return process.env.NOBLE_WITNESS_CHECK;
  }
  const home = os.homedir();
  const existing = newestExisting([
    process.env.CARGO_TARGET_DIR && path.join(process.env.CARGO_TARGET_DIR, "release", "noble-witness-check"),
    process.env.CARGO_TARGET_DIR && path.join(process.env.CARGO_TARGET_DIR, "debug", "noble-witness-check"),
    path.join(REPO_ROOT, "target", "release", "noble-witness-check"),
    path.join(REPO_ROOT, "target", "debug", "noble-witness-check"),
    path.join(home, ".cargo-target", "release", "noble-witness-check"),
    path.join(home, ".cargo-target", "debug", "noble-witness-check"),
  ]);
  if (existing) return existing;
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
  const existing = newestExisting([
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
  ]);
  if (existing) return existing;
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
  if (tamperTmpDir) runArgs.push("--tamper-tmp-dir", tamperTmpDir);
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
 * Install an authenticated `.npkg` into a slot after `verify-npkg` authenticates exact bytes and
 * complete span, enforcing a strict `(step_bound, stack_bytes)` improvement. The static verdict
 * must be `authenticated_unreplayed`; admission and proof fields must remain false. This is a
 * transport install of authenticated bytes, never a semantic proof.
 */
function verifyNpkgAndAtomicSwap({
  bundlePath,
  slotDir,
  expectedAbiId,
  pubkeyJsonPath,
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
    const checkRun = spawnSync(
      witnessBin,
      ["verify-npkg", "--npkg", stagedNpkg, "--pubkey-json", pubkeyJsonPath],
      { encoding: "utf8" },
    );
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
    assertAuthenticatedUnreplayedVerdict(verdict, {
      expectedAbiId,
      npkgBlake3: inspect.artifact_blake3,
    });
    assert.equal(verdict.exported_symbol_count > 0, true);
    assert.equal(verdict.authenticated_symbol_count, verdict.exported_symbol_count);

    fs.mkdirSync(slotDir, { recursive: true });
    const slotNpkgPath = path.join(slotDir, `${expectedAbiId}.npkg`);
    const slotReceiptPath = path.join(slotDir, `${expectedAbiId}.slot.json`);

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
      schema: "noble-crypto-npkg-slot-receipt/v2",
      status: verdict.status,
      authenticated: verdict.authenticated,
      admitted: verdict.admitted,
      verified: verdict.verified,
      live_replayed: verdict.live_replayed,
      independent_kernel_verified: verdict.independent_kernel_verified,
      semantic_admission: false,
      verification_depth: null,
      install_policy: "authenticated_bytes_no_semantic_admission",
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
      authenticated_symbol_count: verdict.authenticated_symbol_count,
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

/**
 * Real Iroh QUIC serve/pull negative control: the store must deliver the candidate and reject it
 * when the wire witness is not valid, independently replayable evidence. This never installs.
 */
async function runIrohRejectInvalidWitness({ irohBin, witnessBin, bundlePath, pubkeyJsonPath, abiId, workDir }) {
  const serveProc = spawn(irohBin, ["serve", "--bundle", bundlePath, "--author", "peer-static"], {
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
            // keep buffering until a complete JSON object arrives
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

    const quicOutDir = path.join(workDir, "quic-reject-slots");
    const pullRun = spawnSync(
      irohBin,
      [
        "pull",
        "--abi-id", abiId,
        "--peer", banner.endpoint_addr,
        "--out-dir", quicOutDir,
        "--witness-bin", witnessBin,
        "--pubkey-json", pubkeyJsonPath,
        "--staging-dir", path.join(workDir, "quic-reject-staging"),
      ],
      { encoding: "utf8", timeout: 120000 },
    );
    assert.equal(pullRun.status, 0, `iroh pull (reject) failed: ${pullRun.stdout}\n${pullRun.stderr}`);
    const pullJson = JSON.parse(pullRun.stdout);
    assert.equal(pullJson.status, "pull_complete");
    assert.equal(pullJson.verify_mode, "npkg");
    assert.equal(pullJson.candidates_seen, 1, "real Iroh QUIC must deliver the candidate");
    assert.equal(pullJson.installed_or_swapped, 0, "unproven .npkg MUST NOT install");
    assert.equal(pullJson.rejected, 1, "invalid witness .npkg candidate MUST be rejected");
    assert.equal(pullJson.active_artifact_blake3, null);
    return {
      endpoint_id: banner.endpoint_id,
      doc_key: banner.doc_key,
      blob_hash: banner.blob_hash,
      candidates_seen: pullJson.candidates_seen,
      rejected: pullJson.rejected,
      installed_or_swapped: pullJson.installed_or_swapped,
    };
  } finally {
    serveProc.kill("SIGTERM");
    await new Promise((r) => setTimeout(r, 150));
    if (!serveProc.killed) serveProc.kill("SIGKILL");
  }
}

export async function runIrohHotSwapE2E(opts = {}) {
  const ownTemp = !opts.workDir;
  const workDir = opts.workDir || fs.mkdtempSync(path.join(os.tmpdir(), "noble-iroh-hotswap-"));
  fs.mkdirSync(workDir, { recursive: true });
  const witnessBin = opts.witnessBin || findWitnessCheckBin();
  const irohBin = opts.irohBin || findIrohStoreBin();
  const runIroh = opts.iroh !== false;
  const signer = opts.signer || new TestLmsSigner(
    Uint8Array.from({ length: 16 }, (_, i) => (i * 11 + 3) & 0xff),
    Uint8Array.from({ length: 32 }, (_, i) => (i * 17 + 5) & 0xff),
  );
  const pubkeyHex = signer.publicKeyHex();
  const pubkeyJsonPath = path.join(workDir, "lms-pubkey.json");
  fs.writeFileSync(pubkeyJsonPath, JSON.stringify({ lms_pubkey_hex: pubkeyHex }, null, 2) + "\n");

  const katsBin = compileNpkgZeroCopyKatsBin(workDir);

  try {
    const rev1Dir = path.join(workDir, "rev1");
    const rev2Dir = path.join(workDir, "rev2");
    const rev1 = buildLibNobleCrypto(rev1Dir);
    const linkedPrefix = LINKED_PREFIX_OFFSETS.map((e) => e.symbol);
    const linkedSet = new Set(linkedPrefix);
    const trailingPic = KERNEL_SPECS.map((s) => s.symbol).filter((n) => !linkedSet.has(n));
    const rev2Order = [...linkedPrefix, ...trailingPic.reverse()];
    const rev2 = buildLibNobleCrypto(rev2Dir, { symbolOrder: rev2Order });
    assert.equal(rev1.manifest.abi_id, rev2.manifest.abi_id, "rev1 and rev2 must share exact abi_id");
    assert.notEqual(rev1.manifest.so_blake3, rev2.manifest.so_blake3, "rev1 and rev2 must be distinct .so builds");
    const abiId = rev1.manifest.abi_id;

    // Signed v2 envelopes: measured facts only, optional evidence committed as explicit null.
    const rev1Env = buildBoundaryPackageEnvelopeV2(signer, 0, rev1.manifest);
    const rev2Env = buildBoundaryPackageEnvelopeV2(signer, 1, rev2.manifest);
    const rev1EnvPath = path.join(rev1Dir, "rev1-lms-envelope.json");
    const rev2EnvPath = path.join(rev2Dir, "rev2-lms-envelope.json");
    fs.writeFileSync(rev1EnvPath, JSON.stringify(rev1Env, null, 2) + "\n");
    fs.writeFileSync(rev2EnvPath, JSON.stringify(rev2Env, null, 2) + "\n");

    // Authenticated-only distribution: no witness section, no invented receipts.
    const rev1Npkg = packLibNobleCryptoNpkg({
      soPath: rev1.soPath,
      manifestPath: rev1.manifestPath,
      approvalPath: rev1EnvPath,
      outPath: path.join(rev1Dir, "libnoble_crypto.npkg"),
    });
    const rev2Npkg = packLibNobleCryptoNpkg({
      soPath: rev2.soPath,
      manifestPath: rev2.manifestPath,
      approvalPath: rev2EnvPath,
      outPath: path.join(rev2Dir, "libnoble_crypto.npkg"),
    });
    assert.notEqual(rev1Npkg.npkgBlake3, rev2Npkg.npkgBlake3, "rev1 and rev2 must be distinct .npkg builds");

    // The store CLI requires a witness payload; use an explicitly empty JSON object. It is NOT
    // evidence and the store must reject the candidate. This exercises fail-closed transport.
    const emptyWitnessPath = path.join(workDir, "empty-witness.json");
    fs.writeFileSync(emptyWitnessPath, "{}\n");

    const publishBundle = (npkgPath, manifest, stepBound, outPath) => {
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
          "--witness", emptyWitnessPath,
          "--out", outPath,
        ],
        { encoding: "utf8" },
      );
      assert.equal(r.status, 0, `noble-iroh-store publish failed: ${r.stdout}\n${r.stderr}`);
      return JSON.parse(r.stdout);
    };

    const rev1BundlePath = path.join(workDir, "rev1.bundle.json");
    const rev2BundlePath = path.join(workDir, "rev2.bundle.json");
    const rev1Pub = publishBundle(rev1Npkg.npkgPath, rev1.manifest, 1000, rev1BundlePath);
    const rev2Pub = publishBundle(rev2Npkg.npkgPath, rev2.manifest, 500, rev2BundlePath);
    assert.equal(rev1Pub.doc_key, `impl/${abiId}/${rev1Npkg.npkgBlake3}`);
    assert.equal(rev2Pub.doc_key, `impl/${abiId}/${rev2Npkg.npkgBlake3}`);

    const tamperedNpkgPath = path.join(workDir, "libnoble_crypto_tampered.npkg");
    const tamperedBytes = new Uint8Array(rev2Npkg.npkgBytes);
    tamperedBytes[rev2Npkg.packInfo.exec_text_off] ^= 0x01;
    fs.writeFileSync(tamperedNpkgPath, tamperedBytes);
    const tamperedBundlePath = path.join(workDir, "tampered.bundle.json");
    publishBundle(tamperedNpkgPath, rev2.manifest, 100, tamperedBundlePath);

    const wireCorruptPath = path.join(workDir, "wire-corrupt.bundle.json");
    const wireObj = JSON.parse(fs.readFileSync(rev2BundlePath, "utf8"));
    wireObj.claimed_step_bound = 1; // breaks bundle_blake3
    fs.writeFileSync(wireCorruptPath, JSON.stringify(wireObj));
    const corruptInspect = spawnSync(irohBin, ["inspect-slot", "--bundle", wireCorruptPath], { encoding: "utf8" });
    assert.notEqual(corruptInspect.status, 0, "wire-corrupted ImplBundle MUST be rejected by inspect-slot");

    const quicResult = runIroh
      ? await runIrohRejectInvalidWitness({
          irohBin,
          witnessBin,
          bundlePath: rev1BundlePath,
          pubkeyJsonPath,
          abiId,
          workDir,
        })
      : null;

    const slotDir = path.join(workDir, "active-slots");
    const stagingDir = path.join(workDir, "verify-staging");

    const swap1 = verifyNpkgAndAtomicSwap({
      bundlePath: rev1BundlePath,
      slotDir,
      expectedAbiId: abiId,
      pubkeyJsonPath,
      witnessBin,
      irohBin,
      stagingDir,
    });
    assert.equal(swap1.swapped, true, `rev1.npkg install failed: ${JSON.stringify(swap1)}`);
    assert.equal(blake3Hex(fs.readFileSync(swap1.slotNpkgPath)), rev1Npkg.npkgBlake3);
    assert.equal(swap1.slotReceipt.semantic_admission, false);
    runNpkgZeroCopyKats({ npkgPath: swap1.slotNpkgPath, scratchDir: workDir, katsBin });

    const swapTamper = verifyNpkgAndAtomicSwap({
      bundlePath: tamperedBundlePath,
      slotDir,
      expectedAbiId: abiId,
      pubkeyJsonPath,
      witnessBin,
      irohBin,
      stagingDir,
    });
    assert.equal(swapTamper.swapped, false, "1-bit tampered .npkg bundle MUST NOT swap");
    assert.equal(swapTamper.rejected, true);
    assert.match(swapTamper.error_code, /^E_/);
    assert.equal(blake3Hex(fs.readFileSync(swap1.slotNpkgPath)), rev1Npkg.npkgBlake3);

    const swap2 = verifyNpkgAndAtomicSwap({
      bundlePath: rev2BundlePath,
      slotDir,
      expectedAbiId: abiId,
      pubkeyJsonPath,
      witnessBin,
      irohBin,
      stagingDir,
    });
    assert.equal(swap2.swapped, true, `rev2.npkg hot-swap failed: ${JSON.stringify(swap2)}`);
    assert.equal(blake3Hex(fs.readFileSync(swap2.slotNpkgPath)), rev2Npkg.npkgBlake3);
    runNpkgZeroCopyKats({ npkgPath: swap2.slotNpkgPath, scratchDir: workDir, katsBin });

    return {
      schema: "noble-iroh-crypto-npkg-hotswap-receipt/v2",
      passed: true,
      container_format: "npkg",
      evidence_tier: "authenticated_bytes",
      semantic_admission: false,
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
      iroh_quic_invalid_witness_rejected: quicResult,
      authenticated_hotswap_verified: true,
      final_active_npkg_blake3: rev2Npkg.npkgBlake3,
    };
  } finally {
    if (ownTemp) fs.rmSync(workDir, { recursive: true, force: true });
  }
}

if (import.meta.main) {
  const args = process.argv.slice(2);
  let outJson = null;
  let iroh = true;
  for (let i = 0; i < args.length; i++) {
    if (args[i] === "--out-json" && args[i + 1]) outJson = args[++i];
    else if (args[i] === "--no-iroh") iroh = false;
  }
  const result = await runIrohHotSwapE2E({ iroh });
  const payload = JSON.stringify(result, null, 2) + "\n";
  if (outJson) {
    fs.mkdirSync(path.dirname(outJson), { recursive: true });
    fs.writeFileSync(outJson, payload);
  }
  process.stdout.write(payload);
}
