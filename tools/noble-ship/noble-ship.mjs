#!/usr/bin/env bun
/**
 * GOAT Track 4 — `noble ship`: One-Command Autonomous AI-to-Silicon Pipeline
 * (`tools/noble-ship/noble-ship.mjs`)
 *
 * End-to-end pipeline:
 *   Stage 1: Spec Gate & 4-Layer BLAKE3 Identity on pure Noble SSA (`.nssa`)
 *   Stage 2: Dual-Target Compile (0 Clang / 0 `wasm-ld`) -> x86_64 ELF64 + `wasm32`
 *   Stage 3: Fast Certified-Base PCC Proof (`< 25 s`, `lean4.35+nanoda-8MB+pinned-paranoid-base`, 0 `sorryAx`)
 *   Stage 4: Post-Quantum NIST SP 800-208 `LMS_SHAKE_M32_H5` (`LMOTS_SHAKE_N32_W8`) + BLAKE3
 *            Signed `impl_cert` + fail-closed `verifySignedImplCert` (`E_SHIP_BAD_SIGNATURE`,
 *            `E_SHIP_CLASSICAL_SIG_FORBIDDEN`)
 *   Stage 5: Live Zero-Downtime Cluster Ship (PQ LMS verify -> `os_gossip_peer.nssa` placement ->
 *            live 0-C11 QEMU KVM `--nos7` Code-Over-Wire W^X `DEPLOY_EXEC_OK val=55` + live `wasm32` peer instantiation)
 *
 * Zero external dependencies. Runs natively on Bun 1.3+.
 *
 * CLI usage:
 *   bun tools/noble-ship/noble-ship.mjs <ssaFile.nssa> [--base-cache-dir <dir>] [--spec-id <hex64>] [--skip-cluster]
 */

import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

import { blake3Hex } from '../noble-spec-dossier/blake3.mjs';
import { compileStoreWorldBundleToWasm } from '../noble-wasm-unikernel/pure-os-wasm-peer.mjs';
import { ClusterOrchestrator, ISA_KINDS } from '../noble-sandbox/noble-sandbox.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
export const REPO_ROOT = path.resolve(__dirname, '..', '..');
export const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');

export const PINNED_LEAN_BIN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';

export const PERMITTED_AXIOMS = Object.freeze(['propext', 'Classical.choice', 'Quot.sound']);
const PERMITTED_AXIOM_SET = new Set(PERMITTED_AXIOMS);
export const EXPECTED_TRUST_MODEL = 'lean4.35+nanoda-8MB+pinned-paranoid-base';
export const VERIFICATION_TIER = 'T1_NATIVE_BYTES+T2_PORTABLE_BYTECODE';
export const PQ_SIGNATURE_ALGORITHM = 'lms_shake_m32_h5';
export const PQ_LMS_PARAMETERS = 'LMS_SHAKE_M32_H5+LMOTS_SHAKE_N32_W8';
export const LMS_SHAKE_M32_H5_TYPECODE = 0x0000000f;
export const LMOTS_SHAKE_N32_W8_TYPECODE = 0x0000000c;
export const LMS_SHAKE_M32_H5_PUBKEY_BYTES = 56;
export const LMS_SHAKE_M32_H5_SIGNATURE_BYTES = 1292;
export const LMS_SHAKE_M32_H5_MAX_LEAVES = 32;
export const SHIP_LMS_SIGNING_DOMAIN = 'noble-ship-impl-cert-lms/v1';
export const ERR_SHIP_BAD_SIGNATURE = 'E_SHIP_BAD_SIGNATURE';
export const ERR_SHIP_CLASSICAL_SIG_FORBIDDEN = 'E_SHIP_CLASSICAL_SIG_FORBIDDEN';
export const ERR_SHIP_LMS_KEY_EXHAUSTED = 'E_SHIP_LMS_KEY_EXHAUSTED';

const LMS_TREE_HEIGHT = 5;
const LMOTS_P = 34;
const LMS_MAX_MSG_BYTES = 1024;
const LMS_D_PBLC = Uint8Array.from([0x80, 0x80]);
const LMS_D_MESG = Uint8Array.from([0x81, 0x81]);
const LMS_D_LEAF = Uint8Array.from([0x82, 0x82]);
const LMS_D_INTR = Uint8Array.from([0x83, 0x83]);

const FORBIDDEN_CLASSICAL_ALGORITHMS = new Set([
  'ed25519',
  'ed448',
  'rsa',
  'rsa-pss',
  'rsa-pkcs1',
  'rs256',
  'rs384',
  'rs512',
  'ps256',
  'ps384',
  'ps512',
  'ecdsa',
  'es256',
  'es384',
  'es512',
  'secp256k1',
  'secp256r1',
  'p256',
  'p384',
  'p521',
  'dsa',
  'schnorr',
]);

const TEXT_ENCODER = new TextEncoder();

/* =========================================================================
 * Canonical Serialization, Hashing & Toolchain Resolution
 * ========================================================================= */

/** Deterministic canonical JSON (sorted object keys, no whitespace). */
export function canonicalJson(value) {
  if (value === null || typeof value !== 'object') {
    return JSON.stringify(value);
  }
  if (Array.isArray(value)) {
    return `[${value.map((v) => canonicalJson(v)).join(',')}]`;
  }
  const keys = Object.keys(value).sort();
  return `{${keys.map((k) => `${JSON.stringify(k)}:${canonicalJson(value[k])}`).join(',')}}`;
}

function domainBlake3(domain, objOrStr) {
  const body = typeof objOrStr === 'string' ? objOrStr : canonicalJson(objOrStr);
  return blake3Hex(TEXT_ENCODER.encode(`${domain}\0${body}`));
}

export function resolveNobleBin(name) {
  const envKey = `${name.toUpperCase().replace(/-/g, '_')}_BIN`;
  const candidates = [
    process.env[envKey],
    process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', name) : null,
    path.join(REPO_ROOT, 'target', 'release', name),
    path.join(os.homedir(), '.cargo-target', 'release', name),
  ].filter(Boolean);
  for (const p of candidates) {
    if (fs.existsSync(p)) return p;
  }
  throw new Error(`Missing release binary \`${name}\` (checked ${candidates.join(', ')})`);
}

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    cwd: opts.cwd || REPO_ROOT,
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 900_000,
    env: {
      ...process.env,
      PATH: `${PINNED_LEAN_BIN_DIR}:${process.env.PATH || ''}`,
      ...(opts.extraEnv || {}),
    },
  });
  return {
    status: res.status ?? -1,
    signal: res.signal || null,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    wall_ms: Number((performance.now() - t0).toFixed(3)),
  };
}

function parseJsonStrict(raw, label) {
  const trimmed = String(raw || '').trim();
  try {
    return JSON.parse(trimmed);
  } catch (err) {
    throw new Error(`${label} did not emit valid JSON: ${err.message}\nRAW:\n${trimmed}`);
  }
}

export function assertPureAxioms(axioms, label = 'pcc') {
  if (!Array.isArray(axioms)) {
    throw new Error(`${label}: axioms must be an array`);
  }
  for (const ax of axioms) {
    if (!PERMITTED_AXIOM_SET.has(ax)) {
      throw new Error(`${label}: forbidden axiom \`${ax}\``);
    }
  }
}

export function listProofDirOleans(proofDir = PROOFS_DIR) {
  return fs.readdirSync(proofDir).filter((f) => f.endsWith('.olean'));
}

/* =========================================================================
 * Stage 3 Helper: Certified-Base PCC Cache (`noble-pcc certify-sw-base`)
 * ========================================================================= */

/**
 * Ensures `<baseCacheDir>/sw-base-cert.json` + pinned `.olean`s exist.
 * Runs `noble-pcc certify-sw-base` ONCE if missing; reuses existing cache otherwise.
 */
export function ensureCertifiedBaseCache({
  baseCacheDir,
  noblePccBin = resolveNobleBin('noble-pcc'),
  proofDir = PROOFS_DIR,
  forceRebuild = false,
} = {}) {
  if (!baseCacheDir) {
    throw new Error('ensureCertifiedBaseCache requires baseCacheDir');
  }
  const certPath = path.join(baseCacheDir, 'sw-base-cert.json');
  const oleansDir = path.join(baseCacheDir, 'oleans');

  if (!forceRebuild && fs.existsSync(certPath) && fs.existsSync(oleansDir)) {
    const cachedCert = parseJsonStrict(fs.readFileSync(certPath, 'utf8'), 'cached sw-base-cert.json');
    if (
      cachedCert.schema === 'noble-sw-base-cert/v1' &&
      cachedCert.paranoid_verified === true &&
      cachedCert.nanoda_8mb_verified === true &&
      typeof cachedCert.cert_blake3 === 'string' &&
      /^[0-9a-f]{64}$/.test(cachedCert.cert_blake3)
    ) {
      return {
        reused: true,
        cert: cachedCert,
        wall_ms: 0,
        cache_dir: baseCacheDir,
      };
    }
  }

  fs.rmSync(baseCacheDir, { recursive: true, force: true });
  fs.mkdirSync(baseCacheDir, { recursive: true });

  const certRes = runCmd(noblePccBin, [
    'certify-sw-base',
    '--cache-dir',
    baseCacheDir,
    '--proof-dir',
    proofDir,
  ]);
  if (certRes.status !== 0) {
    throw new Error(
      `noble-pcc certify-sw-base failed (rc=${certRes.status}):\n${certRes.stderr}\n${certRes.stdout}`,
    );
  }
  const cert = parseJsonStrict(certRes.stdout, 'certify-sw-base');
  if (cert.schema !== 'noble-sw-base-cert/v1' || !cert.paranoid_verified || !cert.nanoda_8mb_verified) {
    throw new Error(`Invalid sw-base-cert returned by certify-sw-base: ${JSON.stringify(cert)}`);
  }
  assertPureAxioms(cert.axioms, 'certify-sw-base');

  return {
    reused: false,
    cert,
    wall_ms: certRes.wall_ms,
    cache_dir: baseCacheDir,
  };
}

/* =========================================================================
 * Stage 4: Post-Quantum NIST SP 800-208 `LMS_SHAKE_M32_H5` + BLAKE3
 * Signed `impl_cert` & Fail-Closed Verifier (ZERO classical signatures)
 * ========================================================================= */

function shake256_32(buf) {
  return new Uint8Array(crypto.createHash('shake256', { outputLength: 32 }).update(buf).digest());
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

function readU32Be(bytes, off) {
  return new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength).getUint32(off, false);
}

function ctRootEq(a, b) {
  if (a.length !== 32 || b.length !== 32) return false;
  let diff = 0;
  for (let i = 0; i < 32; i++) {
    diff |= a[i] ^ b[i];
  }
  return diff === 0;
}

function lmotsChainStep(treeI, qBe, i, j, tmp) {
  const buf = new Uint8Array(55);
  buf.set(treeI, 0);
  buf.set(qBe, 16);
  buf.set(u16be(i), 20);
  buf[22] = j & 0xff;
  buf.set(tmp, 23);
  return shake256_32(buf);
}

function lmotsOtsSecret(treeI, seed, q, i) {
  const buf = new Uint8Array(55);
  buf.set(treeI, 0);
  buf.set(u32be(q), 16);
  buf.set(u16be(i), 20);
  buf[22] = 0xff;
  buf.set(seed, 23);
  return shake256_32(buf);
}

function lmotsQWithChecksum(qHash) {
  let sum = 0;
  for (let k = 0; k < 32; k++) {
    sum += 255 - qHash[k];
  }
  const out = new Uint8Array(LMOTS_P);
  out.set(qHash, 0);
  out.set(u16be(sum), 32);
  return out;
}

function lmsLeafHash(treeI, q, kc) {
  const buf = new Uint8Array(54);
  buf.set(treeI, 0);
  buf.set(u32be(LMS_SHAKE_M32_H5_MAX_LEAVES + q), 16);
  buf.set(LMS_D_LEAF, 20);
  buf.set(kc, 22);
  return shake256_32(buf);
}

function lmsInternalHash(treeI, nodeNum, left, right) {
  const buf = new Uint8Array(86);
  buf.set(treeI, 0);
  buf.set(u32be(nodeNum), 16);
  buf.set(LMS_D_INTR, 20);
  buf.set(left, 22);
  buf.set(right, 54);
  return shake256_32(buf);
}

function isForbiddenClassicalAlgorithm(alg) {
  if (typeof alg !== 'string') return false;
  const norm = alg.trim().toLowerCase();
  if (FORBIDDEN_CLASSICAL_ALGORITHMS.has(norm)) return true;
  return (
    norm.startsWith('ed25519') ||
    norm.startsWith('ed448') ||
    norm.startsWith('rsa') ||
    norm.startsWith('ecdsa') ||
    norm.startsWith('secp256') ||
    norm.startsWith('dsa')
  );
}

/**
 * Canonical 60-byte domain-separated LMS signing message for an `impl_cert` payload:
 * `UTF8("noble-ship-impl-cert-lms/v1\0") || BLAKE3(canonicalJson(payload))[32]`
 *
 * Always 60 bytes (<= `LMS_MAX_MSG_BYTES = 1024`), matching `crates/noble-pcc/src/pqc_lms.rs`.
 */
export function buildImplCertSigningMessage(payloadBlake3Hex) {
  if (typeof payloadBlake3Hex !== 'string' || !/^[0-9a-f]{64}$/i.test(payloadBlake3Hex)) {
    throw new Error('buildImplCertSigningMessage requires 64-hex-char BLAKE3 digest');
  }
  const prefix = TEXT_ENCODER.encode(`${SHIP_LMS_SIGNING_DOMAIN}\0`);
  const digestBytes = Buffer.from(payloadBlake3Hex, 'hex');
  const out = new Uint8Array(prefix.length + digestBytes.length);
  out.set(prefix, 0);
  out.set(digestBytes, prefix.length);
  return out;
}

/**
 * Generate a NIST SP 800-208 `LMS_SHAKE_M32_H5` (`LMOTS_SHAKE_N32_W8`) post-quantum
 * signing keypair (56-byte public key, 32 one-time Merkle leaves, 1,292-byte signatures).
 *
 * Strictly enforces monotonic non-reuse of LM-OTS leaves (`0..31`) in memory.
 */
export function generateShipKeyPair({ treeI = null, seed = null } = {}) {
  const actualTreeI = treeI ? new Uint8Array(treeI) : new Uint8Array(crypto.randomBytes(16));
  const actualSeed = seed ? new Uint8Array(seed) : new Uint8Array(crypto.randomBytes(32));
  if (actualTreeI.length !== 16) {
    throw new Error(`LMS tree identifier I must be 16 bytes, got ${actualTreeI.length}`);
  }
  if (actualSeed.length !== 32) {
    throw new Error(`LMS seed must be 32 bytes, got ${actualSeed.length}`);
  }

  const nodes = Array.from({ length: 2 * LMS_SHAKE_M32_H5_MAX_LEAVES }, () => new Uint8Array(32));
  for (let q = 0; q < LMS_SHAKE_M32_H5_MAX_LEAVES; q++) {
    const qBe = u32be(q);
    const kcBuf = new Uint8Array(22 + LMOTS_P * 32);
    kcBuf.set(actualTreeI, 0);
    kcBuf.set(qBe, 16);
    kcBuf.set(LMS_D_PBLC, 20);
    for (let i = 0; i < LMOTS_P; i++) {
      let tmp = lmotsOtsSecret(actualTreeI, actualSeed, q, i);
      for (let j = 0; j < 255; j++) {
        tmp = lmotsChainStep(actualTreeI, qBe, i, j, tmp);
      }
      kcBuf.set(tmp, 22 + i * 32);
    }
    const kc = shake256_32(kcBuf);
    nodes[LMS_SHAKE_M32_H5_MAX_LEAVES + q] = lmsLeafHash(actualTreeI, q, kc);
  }
  for (let r = LMS_SHAKE_M32_H5_MAX_LEAVES - 1; r >= 1; r--) {
    nodes[r] = lmsInternalHash(actualTreeI, r, nodes[2 * r], nodes[2 * r + 1]);
  }

  const publicKeyBytes = new Uint8Array(LMS_SHAKE_M32_H5_PUBKEY_BYTES);
  publicKeyBytes.set(u32be(LMS_SHAKE_M32_H5_TYPECODE), 0);
  publicKeyBytes.set(u32be(LMOTS_SHAKE_N32_W8_TYPECODE), 4);
  publicKeyBytes.set(actualTreeI, 8);
  publicKeyBytes.set(nodes[1], 24);
  const publicKeyHex = Buffer.from(publicKeyBytes).toString('hex');
  const publicKeyBlake3 = blake3Hex(publicKeyBytes);

  let nextLeafQ = 0;
  const usedLeaves = new Set();

  function signMessage(msgBytes, { leafQ = null, nonce = null } = {}) {
    const msg = msgBytes instanceof Uint8Array ? msgBytes : new Uint8Array(msgBytes);
    if (msg.length > LMS_MAX_MSG_BYTES) {
      throw new Error(`LMS message length ${msg.length} exceeds ${LMS_MAX_MSG_BYTES} bytes`);
    }
    const q = leafQ === null || leafQ === undefined ? nextLeafQ : leafQ;
    if (!Number.isInteger(q) || q < 0 || q >= LMS_SHAKE_M32_H5_MAX_LEAVES) {
      const err = new Error(
        `SP 800-208 LMS_SHAKE_M32_H5 leaf index exhausted or out of bounds (q=${q}, max=${LMS_SHAKE_M32_H5_MAX_LEAVES})`,
      );
      err.code = ERR_SHIP_LMS_KEY_EXHAUSTED;
      throw err;
    }
    if (usedLeaves.has(q)) {
      const err = new Error(`Refusing LM-OTS leaf reuse at q=${q} (stateful OTS invariant)`);
      err.code = ERR_SHIP_LMS_KEY_EXHAUSTED;
      throw err;
    }
    usedLeaves.add(q);
    if (q >= nextLeafQ) {
      nextLeafQ = q + 1;
    }

    const c = nonce ? new Uint8Array(nonce) : new Uint8Array(crypto.randomBytes(32));
    if (c.length !== 32) {
      throw new Error(`LMS nonce C must be 32 bytes, got ${c.length}`);
    }

    const qBe = u32be(q);
    const qIn = new Uint8Array(54 + msg.length);
    qIn.set(actualTreeI, 0);
    qIn.set(qBe, 16);
    qIn.set(LMS_D_MESG, 20);
    qIn.set(c, 22);
    qIn.set(msg, 54);
    const qHash = shake256_32(qIn);
    const qCksm = lmotsQWithChecksum(qHash);

    const sig = new Uint8Array(LMS_SHAKE_M32_H5_SIGNATURE_BYTES);
    let off = 0;
    sig.set(qBe, off);
    off += 4;
    sig.set(u32be(LMOTS_SHAKE_N32_W8_TYPECODE), off);
    off += 4;
    sig.set(c, off);
    off += 32;
    for (let i = 0; i < LMOTS_P; i++) {
      let tmp = lmotsOtsSecret(actualTreeI, actualSeed, q, i);
      for (let j = 0; j < qCksm[i]; j++) {
        tmp = lmotsChainStep(actualTreeI, qBe, i, j, tmp);
      }
      sig.set(tmp, off);
      off += 32;
    }
    sig.set(u32be(LMS_SHAKE_M32_H5_TYPECODE), off);
    off += 4;
    let node = LMS_SHAKE_M32_H5_MAX_LEAVES + q;
    for (let k = 0; k < LMS_TREE_HEIGHT; k++) {
      sig.set(nodes[node ^ 1], off);
      off += 32;
      node >>= 1;
    }
    return {
      q,
      signatureBytes: sig,
      signatureHex: Buffer.from(sig).toString('hex'),
    };
  }

  return {
    algorithm: PQ_SIGNATURE_ALGORITHM,
    lmsParameters: PQ_LMS_PARAMETERS,
    publicKeyBytes,
    publicKeyHex,
    publicKeyBlake3,
    maxLeaves: LMS_SHAKE_M32_H5_MAX_LEAVES,
    remainingLeaves: () => LMS_SHAKE_M32_H5_MAX_LEAVES - usedLeaves.size,
    signMessage,
  };
}

export const generateSigningKeyPair = generateShipKeyPair;

/**
 * Sign a canonical `impl_cert` payload with NIST SP 800-208 `LMS_SHAKE_M32_H5`
 * (`LMOTS_SHAKE_N32_W8`) over the domain-separated BLAKE3 payload digest.
 */
export function signImplCert(payload, signingKeyPair, opts = {}) {
  if (!payload || typeof payload !== 'object') {
    throw new Error('signImplCert requires an object `payload`');
  }
  if (
    !signingKeyPair ||
    typeof signingKeyPair.signMessage !== 'function' ||
    typeof signingKeyPair.publicKeyHex !== 'string'
  ) {
    throw new Error(
      'signImplCert requires a post-quantum LMS signingKeyPair from generateShipKeyPair()',
    );
  }

  const canonicalBytes = Buffer.from(canonicalJson(payload), 'utf8');
  const payloadBlake3 = blake3Hex(new Uint8Array(canonicalBytes));
  const signingMessage = buildImplCertSigningMessage(payloadBlake3);
  const { q, signatureBytes, signatureHex } = signingKeyPair.signMessage(signingMessage, opts);

  return {
    schema: 'noble-ship-signed-impl-cert/v2',
    signature_algorithm: PQ_SIGNATURE_ALGORITHM,
    lms_parameters: PQ_LMS_PARAMETERS,
    hash_algorithm: 'blake3',
    signing_domain: SHIP_LMS_SIGNING_DOMAIN,
    payload,
    payload_blake3: payloadBlake3,
    public_key_blake3: signingKeyPair.publicKeyBlake3,
    leaf_index_q: q,
    signature_hex: signatureHex,
    signature_bytes: signatureBytes.length,
  };
}

function extractLmsPublicKeyHex(pubKeyHexOrPair) {
  if (typeof pubKeyHexOrPair === 'string') {
    return pubKeyHexOrPair.trim();
  }
  if (pubKeyHexOrPair && typeof pubKeyHexOrPair.publicKeyHex === 'string') {
    return pubKeyHexOrPair.publicKeyHex.trim();
  }
  return null;
}

/**
 * Fail-closed NIST SP 800-208 `LMS_SHAKE_M32_H5` verification of a signed `impl_cert`.
 *
 * - Classical signature algorithms (e.g. `"ed25519"`, `"rsa"`, `"ecdsa"`) are explicitly
 *   rejected fail-closed with `error_code: "E_SHIP_CLASSICAL_SIG_FORBIDDEN"`.
 * - ANY 1-bit tamper in `impl_cert.payload`, `payload_blake3`, `signature_hex`,
 *   or mismatched PQ LMS public key fails closed with `error_code: "E_SHIP_BAD_SIGNATURE"`.
 */
export function verifySignedImplCert(cert, pubKeyHexOrPair) {
  const fail = (reason, errorCode = ERR_SHIP_BAD_SIGNATURE) => ({
    ok: false,
    error_code: errorCode,
    reason,
  });

  if (!cert || typeof cert !== 'object') {
    return fail('missing or non-object impl_cert');
  }
  if (isForbiddenClassicalAlgorithm(cert.signature_algorithm)) {
    return fail(
      `classical signature algorithm \`${cert.signature_algorithm}\` is forbidden; use post-quantum \`${PQ_SIGNATURE_ALGORITHM}\``,
      ERR_SHIP_CLASSICAL_SIG_FORBIDDEN,
    );
  }
  if (cert.signature_algorithm !== PQ_SIGNATURE_ALGORITHM) {
    return fail(
      `unsupported signature_algorithm: ${cert.signature_algorithm} (required \`${PQ_SIGNATURE_ALGORITHM}\`)`,
    );
  }

  const pubKeyHex = extractLmsPublicKeyHex(pubKeyHexOrPair);
  if (!pubKeyHex || !/^[0-9a-f]{112}$/i.test(pubKeyHex)) {
    return fail(
      `missing or malformed SP 800-208 LMS_SHAKE_M32_H5 public key hex (expected ${LMS_SHAKE_M32_H5_PUBKEY_BYTES} bytes / 112 hex chars)`,
    );
  }

  const pubBytes = new Uint8Array(Buffer.from(pubKeyHex, 'hex'));
  const pubLmsType = readU32Be(pubBytes, 0);
  const pubOtsType = readU32Be(pubBytes, 4);
  if (pubLmsType !== LMS_SHAKE_M32_H5_TYPECODE || pubOtsType !== LMOTS_SHAKE_N32_W8_TYPECODE) {
    return fail(
      `unsupported LMS public key typecodes (lms=0x${pubLmsType.toString(16)}, lmots=0x${pubOtsType.toString(16)})`,
    );
  }

  if (!cert.payload || typeof cert.payload !== 'object') {
    return fail('missing impl_cert.payload');
  }
  if (
    typeof cert.signature_hex !== 'string' ||
    !/^[0-9a-f]{2584}$/i.test(cert.signature_hex)
  ) {
    return fail(
      `malformed SP 800-208 LMS_SHAKE_M32_H5 signature_hex (expected ${LMS_SHAKE_M32_H5_SIGNATURE_BYTES} bytes / 2584 hex chars)`,
    );
  }
  if (
    cert.signature_bytes !== undefined &&
    cert.signature_bytes !== LMS_SHAKE_M32_H5_SIGNATURE_BYTES
  ) {
    return fail(
      `invalid signature_bytes=${cert.signature_bytes} (expected ${LMS_SHAKE_M32_H5_SIGNATURE_BYTES})`,
    );
  }

  // Recompute canonical BLAKE3 digest and domain-separated signing message
  let computedPayloadBlake3;
  let signingMessage;
  try {
    const canonicalBytes = Buffer.from(canonicalJson(cert.payload), 'utf8');
    computedPayloadBlake3 = blake3Hex(new Uint8Array(canonicalBytes));
    signingMessage = buildImplCertSigningMessage(computedPayloadBlake3);
  } catch (err) {
    return fail(`canonicalization failed: ${err.message}`);
  }
  if (
    typeof cert.payload_blake3 !== 'string' ||
    cert.payload_blake3 !== computedPayloadBlake3
  ) {
    return fail('payload_blake3 missing or mismatch against canonical BLAKE3 payload digest');
  }

  // Verify BLAKE3 binding of the 56-byte SP 800-208 LMS public key
  const providedPubBlake3 = blake3Hex(pubBytes);
  if (
    typeof cert.public_key_blake3 !== 'string' ||
    cert.public_key_blake3 !== providedPubBlake3
  ) {
    return fail('public_key_blake3 missing or mismatch against provided PQ LMS public key');
  }

  // Real NIST SP 800-208 LMS_SHAKE_M32_H5 + LMOTS_SHAKE_N32_W8 verification
  const sigBytes = new Uint8Array(Buffer.from(cert.signature_hex, 'hex'));
  if (sigBytes.length !== LMS_SHAKE_M32_H5_SIGNATURE_BYTES) {
    return fail(`invalid LMS signature length: ${sigBytes.length}`);
  }

  const q = readU32Be(sigBytes, 0);
  const sigOtsType = readU32Be(sigBytes, 4);
  const sigLmsType = readU32Be(sigBytes, 1128);
  if (sigOtsType !== LMOTS_SHAKE_N32_W8_TYPECODE || sigLmsType !== LMS_SHAKE_M32_H5_TYPECODE) {
    return fail(
      `unsupported LMS signature typecodes (lmots=0x${sigOtsType.toString(16)}, lms=0x${sigLmsType.toString(16)})`,
    );
  }
  if (q >= LMS_SHAKE_M32_H5_MAX_LEAVES) {
    return fail(`LMS leaf index q=${q} out of bounds (< ${LMS_SHAKE_M32_H5_MAX_LEAVES})`);
  }
  if (cert.leaf_index_q !== undefined && cert.leaf_index_q !== q) {
    return fail(`leaf_index_q=${cert.leaf_index_q} disagrees with signature q=${q}`);
  }

  const treeI = pubBytes.subarray(8, 24);
  const expectedRoot = pubBytes.subarray(24, 56);
  const c = sigBytes.subarray(8, 40);
  const qBe = u32be(q);

  const qIn = new Uint8Array(54 + signingMessage.length);
  qIn.set(treeI, 0);
  qIn.set(qBe, 16);
  qIn.set(LMS_D_MESG, 20);
  qIn.set(c, 22);
  qIn.set(signingMessage, 54);
  const qHash = shake256_32(qIn);
  const qCksm = lmotsQWithChecksum(qHash);

  const kcBuf = new Uint8Array(22 + LMOTS_P * 32);
  kcBuf.set(treeI, 0);
  kcBuf.set(qBe, 16);
  kcBuf.set(LMS_D_PBLC, 20);
  for (let i = 0; i < LMOTS_P; i++) {
    let tmp = sigBytes.subarray(40 + i * 32, 40 + (i + 1) * 32);
    for (let j = qCksm[i]; j < 255; j++) {
      tmp = lmotsChainStep(treeI, qBe, i, j, tmp);
    }
    kcBuf.set(tmp, 22 + i * 32);
  }
  const kc = shake256_32(kcBuf);

  let nodeNum = LMS_SHAKE_M32_H5_MAX_LEAVES + q;
  let cur = lmsLeafHash(treeI, q, kc);
  for (let k = 0; k < LMS_TREE_HEIGHT; k++) {
    const isRightChild = (nodeNum & 1) === 1;
    nodeNum >>>= 1;
    const sibling = sigBytes.subarray(1132 + k * 32, 1132 + (k + 1) * 32);
    cur = isRightChild
      ? lmsInternalHash(treeI, nodeNum, sibling, cur)
      : lmsInternalHash(treeI, nodeNum, cur, sibling);
  }

  if (!ctRootEq(cur, expectedRoot)) {
    return fail('SP 800-208 LMS_SHAKE_M32_H5 Merkle root mismatch');
  }

  return {
    ok: true,
    error_code: null,
    algorithm: PQ_SIGNATURE_ALGORITHM,
    lms_parameters: PQ_LMS_PARAMETERS,
    leaf_index_q: q,
    payload_blake3: computedPayloadBlake3,
    public_key_blake3: providedPubBlake3,
    signing_message_hex: Buffer.from(signingMessage).toString('hex'),
  };
}

/**
 * Cross-verify a signed `impl_cert` against the trusted Rust `noble-pcc verify-lms-envelope --kind raw`
 * binary (`crates/noble-pcc/src/pqc_lms.rs`), recomputing the canonical BLAKE3 signing message
 * directly from `cert.payload`.
 */
export function verifySignedImplCertWithRustPcc(
  cert,
  pubKeyHexOrPair,
  { noblePccBin = resolveNobleBin('noble-pcc') } = {},
) {
  if (!cert || typeof cert !== 'object') {
    return { ok: false, error_code: ERR_SHIP_BAD_SIGNATURE, reason: 'missing impl_cert' };
  }
  if (isForbiddenClassicalAlgorithm(cert.signature_algorithm)) {
    return {
      ok: false,
      error_code: ERR_SHIP_CLASSICAL_SIG_FORBIDDEN,
      reason: `classical signature algorithm \`${cert.signature_algorithm}\` is forbidden`,
    };
  }
  if (cert.signature_algorithm !== PQ_SIGNATURE_ALGORITHM) {
    return {
      ok: false,
      error_code: ERR_SHIP_BAD_SIGNATURE,
      reason: `unsupported signature_algorithm: ${cert.signature_algorithm}`,
    };
  }
  const pubKeyHex = extractLmsPublicKeyHex(pubKeyHexOrPair);
  if (!pubKeyHex) {
    return { ok: false, error_code: ERR_SHIP_BAD_SIGNATURE, reason: 'missing LMS public key hex' };
  }
  const canonicalBytes = Buffer.from(canonicalJson(cert.payload), 'utf8');
  const computedPayloadBlake3 = blake3Hex(new Uint8Array(canonicalBytes));
  const signingMessage = buildImplCertSigningMessage(computedPayloadBlake3);
  const msgHex = Buffer.from(signingMessage).toString('hex');

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-ship-lms-rust-'));
  try {
    const envPath = path.join(tmpDir, 'raw-lms-envelope.json');
    fs.writeFileSync(
      envPath,
      JSON.stringify({ msg_hex: msgHex, sig_hex: String(cert.signature_hex || '') }),
    );
    const res = runCmd(noblePccBin, [
      'verify-lms-envelope',
      '--kind',
      'raw',
      '--input',
      envPath,
      '--pubkey-hex',
      pubKeyHex,
    ]);
    let parsed = null;
    try {
      parsed = JSON.parse(String(res.stdout || '').trim());
    } catch {
      parsed = null;
    }
    if (res.status !== 0 || !parsed || parsed.verified !== true) {
      return {
        ok: false,
        error_code: ERR_SHIP_BAD_SIGNATURE,
        rust_error_code: parsed?.error_code || null,
        reason: parsed?.error || res.stderr || `noble-pcc verify-lms-envelope rc=${res.status}`,
      };
    }
    return {
      ok: true,
      error_code: null,
      algorithm: PQ_SIGNATURE_ALGORITHM,
      payload_blake3: computedPayloadBlake3,
      signing_message_blake3: blake3Hex(signingMessage),
      rust_verdict: parsed,
    };
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

/* =========================================================================
 * Stage 5 Helper: Live `wasm32` Instantiation & Functional Smoke Check
 * ========================================================================= */

function runLiveWasm32Smoke(wasmBytes, fnName) {
  const t0 = performance.now();
  const valid = WebAssembly.validate(wasmBytes);
  if (!valid) {
    throw new Error(`Compiled wasm32 for ${fnName} failed WebAssembly.validate()`);
  }
  const mod = new WebAssembly.Module(wasmBytes);
  const inst = new WebAssembly.Instance(mod);
  const fn = inst.exports[fnName];
  const mem = inst.exports.memory;
  if (typeof fn !== 'function' || !(mem instanceof WebAssembly.Memory)) {
    throw new Error(`Compiled wasm32 missing export \`${fnName}\` or \`memory\``);
  }

  const smoke = {
    instantiated: true,
    exported_fn: fnName,
    memory_bytes: mem.buffer.byteLength,
    checks_passed: 0,
    details: {},
  };

  // If this is `sandbox_policy_exec`, run live end-to-end policy enforcement inside wasm32!
  if (fnName === 'sandbox_policy_exec') {
    const u8 = new Uint8Array(mem.buffer);
    const dv = new DataView(mem.buffer);
    const TABLE_OFF = 0;
    const IO_OFF = 1024;
    u8.fill(0, 0, 2048);

    const writeIo = ({ slotId = 0n, epoch = 0n, caps = 0n, memPages = 0n, stepQuota = 0n }) => {
      u8.fill(0, IO_OFF, IO_OFF + 64);
      dv.setBigUint64(IO_OFF + 0, slotId, true);
      dv.setBigUint64(IO_OFF + 8, epoch, true);
      dv.setBigUint64(IO_OFF + 16, caps, true);
      dv.setBigUint64(IO_OFF + 24, memPages, true);
      dv.setBigUint64(IO_OFF + 32, stepQuota, true);
    };
    const readOut = () => ({
      outEpoch: dv.getBigUint64(IO_OFF + 40, true),
      outRem: dv.getBigUint64(IO_OFF + 48, true),
      auditMagicBe: dv.getUint32(IO_OFF + 56, false),
      auditFlagsBe: dv.getUint16(IO_OFF + 62, false),
    });

    // 1. SPAWN_SANDBOX -> Ok(0), epoch=1, audit_magic="SBOX" (0x53424F58)
    writeIo({ caps: 0x07n, memPages: 32n, stepQuota: 2n });
    const spawnRc = fn(BigInt(TABLE_OFF), BigInt(IO_OFF), 1n, 0n);
    const spawnOut = readOut();
    if (spawnRc !== 0n || spawnOut.outEpoch !== 1n || spawnOut.auditMagicBe !== 0x53424f58) {
      throw new Error(`wasm32 SPAWN_SANDBOX mismatch: rc=${spawnRc} out=${JSON.stringify(spawnOut, (_, v) => typeof v === 'bigint' ? v.toString() : v)}`);
    }

    // 2. CHECK_SYSCALL (allowed) -> Ok(1)
    writeIo({ slotId: 0n, epoch: 1n, caps: 0x05n, memPages: 16n });
    const allowRc = fn(BigInt(TABLE_OFF), BigInt(IO_OFF), 2n, 0n);
    if (allowRc !== 1n) {
      throw new Error(`wasm32 CHECK_SYSCALL allow mismatch: rc=${allowRc}`);
    }

    // 3. CHECK_SYSCALL (unauthorized cap 0x08) -> Err(-30) ACCESS_DENIED
    writeIo({ slotId: 0n, epoch: 1n, caps: 0x08n, memPages: 16n });
    const denyRc = fn(BigInt(TABLE_OFF), BigInt(IO_OFF), 2n, 0n);
    if (denyRc !== -30n) {
      throw new Error(`wasm32 CHECK_SYSCALL cap-deny mismatch: rc=${denyRc}`);
    }

    // 4. KILL_SANDBOX -> Ok(0), epoch bumps to 2, stale epoch 1 fails closed (-30)
    writeIo({ slotId: 0n });
    const killRc = fn(BigInt(TABLE_OFF), BigInt(IO_OFF), 3n, 0n);
    const killOut = readOut();
    if (killRc !== 0n || killOut.outEpoch !== 2n) {
      throw new Error(`wasm32 KILL_SANDBOX mismatch: rc=${killRc}`);
    }
    writeIo({ slotId: 0n, epoch: 1n, caps: 0x01n, memPages: 1n });
    const staleRc = fn(BigInt(TABLE_OFF), BigInt(IO_OFF), 2n, 0n);
    if (staleRc !== -30n) {
      throw new Error(`wasm32 stale-epoch reject mismatch: rc=${staleRc}`);
    }

    smoke.checks_passed = 5;
    smoke.details = {
      spawn_slot: Number(spawnRc),
      spawn_epoch: Number(spawnOut.outEpoch),
      audit_magic_be_hex: `0x${spawnOut.auditMagicBe.toString(16).toUpperCase()}`,
      check_allow_rem: Number(allowRc),
      check_cap_deny_rc: Number(denyRc),
      kill_next_epoch: Number(killOut.outEpoch),
      stale_epoch_deny_rc: Number(staleRc),
    };
  }

  smoke.elapsed_ms = Number((performance.now() - t0).toFixed(3));
  return smoke;
}

/* =========================================================================
 * Main Library Entry: `nobleShip(...)`
 * ========================================================================= */

/**
 * Execute the full 5-stage `noble ship` AI-to-Silicon pipeline.
 *
 * @param {object} opts
 * @param {string} opts.ssaFile - Path to pure Noble SSA `.nssa` source (absolute or relative to REPO_ROOT)
 * @param {string} [opts.specId] - Optional frozen `spec_id` (computed deterministically if omitted)
 * @param {string} [opts.baseCacheDir] - Path to certified base PCC cache dir (reused or created once)
 * @param {ReturnType<typeof generateShipKeyPair>} [opts.signingKeyPair] - SP 800-208 LMS_SHAKE_M32_H5 keypair (generated if omitted)
 * @param {'nos7-cluster'|'none'} [opts.clusterTarget='nos7-cluster'] - Live cluster deployment target
 * @param {boolean} [opts.testTamperControl=true] - Also run live KVM `mesh-tx deploy-tamper` negative control
 * @param {boolean} [opts.keepTempWork=false] - Keep temporary `/tmp/noble-ship-*` artifacts
 */
export async function nobleShip({
  ssaFile = null,
  coreFile = null,
  specId = null,
  baseCacheDir = null,
  signingKeyPair = null,
  clusterTarget = 'nos7-cluster',
  testTamperControl = true,
  keepTempWork = false,
} = {}) {
  const inputFile = ssaFile || coreFile;
  if (!inputFile) {
    throw new Error('nobleShip requires `ssaFile` (.nssa)');
  }
  const totalT0 = performance.now();
  const absSsaPath = path.isAbsolute(inputFile) ? inputFile : path.resolve(REPO_ROOT, inputFile);
  if (!fs.existsSync(absSsaPath)) {
    throw new Error(`ssaFile not found: ${absSsaPath}`);
  }
  const relSsaPath = path.relative(REPO_ROOT, absSsaPath);

  const nobleLowerBin = resolveNobleBin('noble-lower');
  const noblePccBin = resolveNobleBin('noble-pcc');

  const runId = `${process.pid}-${Date.now()}-${Math.floor(Math.random() * 1e5)}`;
  const workDir = `/tmp/noble-ship-work-${runId}`;
  const ownedBaseCache = !baseCacheDir;
  const actualBaseCacheDir = baseCacheDir || `/tmp/noble-ship-base-${runId}`;
  fs.mkdirSync(workDir, { recursive: true });

  try {
    // =========================================================================
    // Stage 1: Pure Noble SSA (.nssa) Spec Freeze & 4-Layer BLAKE3 Identity
    // =========================================================================
    const s1T0 = performance.now();
    const nssaPath = absSsaPath;
    const nssaSrc = fs.readFileSync(nssaPath, 'utf8');
    const fnMatch = nssaSrc.match(/^\s*fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(/m);
    if (!fnMatch) {
      throw new Error(`Could not find \`fn <name>(...)\` in pure .nssa file: ${absSsaPath}`);
    }
    const fnName = fnMatch[1];
    const nssaBlake3 = domainBlake3('noble-nssa-src/v1', nssaSrc);

    const elfPath = path.join(workDir, `${fnName}.so`);
    const witnessPath = path.join(workDir, `${fnName}.witness.json`);
    const binPath = path.join(workDir, `${fnName}.bin`);

    // =========================================================================
    // Stage 2: Dual-Target Compile (Pure .nssa -> x86_64 + wasm32, 0 Clang/lld)
    // =========================================================================
    const s2T0 = performance.now();
    const lowerRes = runCmd(nobleLowerBin, [
      'compile-store-world',
      '--ssa',
      nssaPath,
      '--out-elf',
      elfPath,
      '--out-witness',
      witnessPath,
      '--out-bin',
      binPath,
    ]);
    if (lowerRes.status !== 0) {
      throw new Error(
        `noble-lower compile-store-world failed (rc=${lowerRes.status}):\n${lowerRes.stderr}\n${lowerRes.stdout}`,
      );
    }
    const lowerJson = parseJsonStrict(lowerRes.stdout, 'noble-lower compile-store-world');
    if (lowerJson.status !== 'ok' || !lowerJson.artifact) {
      throw new Error(`Unexpected noble-lower output: ${JSON.stringify(lowerJson)}`);
    }
    const x86Art = lowerJson.artifact;

    // 4-Layer Content-Addressed Identity (spec_id -> contract_id -> abi_id -> impl_cert)
    const computedSpecId =
      specId ||
      domainBlake3('noble-spec/v1', {
        fn_name: fnName,
        ssa_blake3: x86Art.ssa_blake3,
        spec_sem_id: 'noble-pure-nssa-storeworld-spec/v1',
      });
    const contractId = domainBlake3('noble-contract/v1', {
      spec_id: computedSpecId,
      fn_name: fnName,
      nssa_blake3: nssaBlake3,
      ssa_canonical_blake3: x86Art.ssa_blake3,
      static_stack_bound_bytes: x86Art.static_stack_bound_bytes,
      validated_by_noble_ssa: true,
    });
    const abiId = domainBlake3('noble-abi/v1', {
      contract_id: contractId,
      targets: ['x86_64-sysv-storeworld', 'wasm32-storeworld'],
      calling_conv: 'sysv_amd64+wasm32_i64',
      max_stack_bytes: x86Art.static_stack_bound_bytes,
    });
    const stage1Ms = Number((performance.now() - s1T0).toFixed(3));
    const coreMeta = {
      nssa_blake3: nssaBlake3,
      ssa_canonical_blake3: x86Art.ssa_blake3,
      validated_by_noble_ssa: true,
      stmt_count: x86Art.stmt_count,
      static_stack_bound_bytes: x86Art.static_stack_bound_bytes,
    };
    const relCorePath = relSsaPath;

    // Direct StoreWorld .nssa -> WebAssembly 1.0 (0 Clang, 0 wasm-ld)
    const wasmBundle = compileStoreWorldBundleToWasm({ [fnName]: nssaSrc }, { memoryMinPages: 2 });
    const wasmValid = WebAssembly.validate(wasmBundle.wasmBytes);
    if (!wasmValid) {
      throw new Error(`Compiled wasm32 for ${fnName} failed WebAssembly.validate()`);
    }
    const stage2Ms = Number((performance.now() - s2T0).toFixed(3));

    // =========================================================================
    // Stage 3: Fast Certified-Base PCC Proof (`< 25 s`)
    // =========================================================================
    const baseInfo = ensureCertifiedBaseCache({
      baseCacheDir: actualBaseCacheDir,
      noblePccBin,
      proofDir: PROOFS_DIR,
    });

    const pccRes = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--ssa',
      nssaPath,
      '--elf',
      elfPath,
      '--witness',
      witnessPath,
      '--proof-dir',
      PROOFS_DIR,
      '--certified-base-cache',
      actualBaseCacheDir,
      '--independent-kernel',
    ]);
    if (pccRes.status !== 0) {
      throw new Error(
        `noble-pcc verify-store-world-pcc failed (rc=${pccRes.status}):\n${pccRes.stderr}\n${pccRes.stdout}`,
      );
    }
    const pccJson = parseJsonStrict(pccRes.stdout, 'verify-store-world-pcc');
    if (pccJson.status !== 'verified' || pccJson.verified !== true) {
      throw new Error(`PCC verification did not pass: ${JSON.stringify(pccJson)}`);
    }
    if (pccJson.trust_model !== EXPECTED_TRUST_MODEL) {
      throw new Error(`Unexpected PCC trust_model: ${pccJson.trust_model}`);
    }
    if (pccJson.base_cert_blake3 !== baseInfo.cert.cert_blake3) {
      throw new Error(`PCC base_cert_blake3 mismatch!`);
    }
    if (pccJson.raw_linked_text_blake3 !== x86Art.raw_linked_text_blake3) {
      throw new Error(`PCC raw_linked_text_blake3 mismatch against compiled ELF!`);
    }
    assertPureAxioms(pccJson.axioms, 'verify-store-world-pcc');
    const recheck = pccJson.independent_kernel_recheck;
    if (!recheck || !recheck.nanoda_passed || recheck.nanoda_stack_size_bytes !== 8_388_608) {
      throw new Error(`nanoda_bin 8 MiB independent recheck failed: ${JSON.stringify(recheck)}`);
    }
    assertPureAxioms(recheck.axioms, 'independent_kernel_recheck');

    // =========================================================================
    // Stage 4: Post-Quantum NIST SP 800-208 `LMS_SHAKE_M32_H5` Signed `impl_cert`
    // =========================================================================
    const s4T0 = performance.now();
    const keyPair = signingKeyPair || generateShipKeyPair();
    const implCertPayload = {
      schema: 'noble-ship-impl-cert/v1',
      spec_id: computedSpecId,
      contract_id: contractId,
      abi_id: abiId,
      fn_name: fnName,
      x86_64_linked_text_blake3: pccJson.raw_linked_text_blake3,
      x86_64_linked_text_len: pccJson.linked_text_len,
      wasm32_blake3: wasmBundle.wasmBlake3,
      wasm32_byte_len: wasmBundle.byteLength,
      base_cert_blake3: pccJson.base_cert_blake3,
      semantics_blake3: pccJson.semantics_blake3,
      stmt_blake3: pccJson.stmt_blake3,
      trust_model: pccJson.trust_model,
      axioms: pccJson.axioms,
      nanoda_decl_count: recheck.nanoda_declarations_checked,
      nanoda_stack_size_bytes: recheck.nanoda_stack_size_bytes,
      verification_tier: VERIFICATION_TIER,
      residual_assumptions: [
        'T1_NATIVE_BYTES (x86_64): Lean 4.35 kernel + nanoda_bin 8 MiB stack + pinned leanchecker-paranoid base + hardware CPU/MMU',
        'T2_PORTABLE_BYTECODE (wasm32): host/browser WebAssembly JIT explicitly disclosed outside Lean TCB',
      ],
    };
    const signedImplCert = signImplCert(implCertPayload, keyPair);
    const sigCheck = verifySignedImplCert(signedImplCert, keyPair.publicKeyHex);
    if (!sigCheck.ok) {
      throw new Error(
        `Stage 4 SP 800-208 LMS self-verify failed (${sigCheck.error_code}): ${sigCheck.reason}`,
      );
    }
    const stage4Ms = Number((performance.now() - s4T0).toFixed(3));

    // =========================================================================
    // Stage 5: Live Zero-Downtime Cluster Ship (PQ LMS gate -> wasm32 + KVM --nos7)
    // =========================================================================
    const s5T0 = performance.now();

    // Gate: re-verify SP 800-208 LMS_SHAKE_M32_H5 impl_cert before any cluster admission!
    const admissionVerify = verifySignedImplCert(signedImplCert, keyPair.publicKeyHex);
    if (!admissionVerify.ok) {
      const err = new Error(
        `Cluster admission rejected signed impl_cert (${admissionVerify.error_code}): ${admissionVerify.reason}`,
      );
      err.code = admissionVerify.error_code;
      throw err;
    }

    // 5a. Live `wasm32` peer instantiation & functional verification
    const wasmLiveSmoke = runLiveWasm32Smoke(wasmBundle.wasmBytes, fnName);

    // 5b. Live 0-C11 QEMU KVM `--nos7` 2-node cluster + `os_gossip_peer.nssa` placement + CoW W^X deploy
    let clusterResult = null;
    if (clusterTarget === 'nos7-cluster') {
      const orch = new ClusterOrchestrator({ runId: `ship-${runId}` });
      try {
        const bootInfo = await orch.start();
        const deployRes = await orch.deploy({
          name: fnName,
          kind: 'cow_capsule',
          preferredIsa: ISA_KINDS.X86_64,
          testTamperControl,
        });
        const shutInfo = await orch.shutdown();
        clusterResult = {
          ok:
            Boolean(deployRes.ok) &&
            shutInfo.exitCodes?.['node-a']?.exitCode === 0 &&
            shutInfo.exitCodes?.['node-b']?.exitCode === 0,
          startup_ms: bootInfo.startup_ms,
          auth_ping: bootInfo.auth_ping,
          gossip_source: 'kernels/os/os_gossip_peer.nssa',
          placement: deployRes.placement,
          execution: deployRes.execution,
          deploy_elapsed_ms: deployRes.elapsed_ms,
          shutdown_exit_codes: Object.fromEntries(
            Object.entries(shutInfo.exitCodes || {}).map(([k, v]) => [
              k,
              { exit_code: v.exitCode, shutdown_ms: v.shutdownMs },
            ]),
          ),
        };
        if (!clusterResult.ok) {
          throw new Error(`Live cluster ship failed: ${JSON.stringify(clusterResult)}`);
        }
      } finally {
        await orch.shutdown();
      }
    }
    const stage5Ms = Number((performance.now() - s5T0).toFixed(3));
    const totalWallMs = Number((performance.now() - totalT0).toFixed(3));

    return {
      ok: true,
      schema: 'noble-ship-result/v1',
      core_file: relCorePath,
      fn_name: fnName,
      total_wall_ms: totalWallMs,
      identity: {
        spec_id: computedSpecId,
        contract_id: contractId,
        abi_id: abiId,
        impl_cert_payload_blake3: signedImplCert.payload_blake3,
      },
      stage1_spec_and_nssa: {
        nssa_blake3: coreMeta.nssa_blake3,
        ssa_canonical_blake3: coreMeta.ssa_canonical_blake3,
        validated_by_noble_ssa: coreMeta.validated_by_noble_ssa,
        stmt_count: coreMeta.stmt_count,
        static_stack_bound_bytes: coreMeta.static_stack_bound_bytes,
        wall_ms: stage1Ms,
      },
      stage2_dual_target: {
        c_lines: 0,
        clang_invocations: 0,
        wasm_ld_invocations: 0,
        x86_64: {
          linked_text_len: x86Art.linked_text_len,
          raw_linked_text_blake3: x86Art.raw_linked_text_blake3,
          compile_ms: lowerRes.wall_ms,
        },
        wasm32: {
          byte_len: wasmBundle.byteLength,
          wasm_blake3: wasmBundle.wasmBlake3,
          webassembly_validate: wasmValid,
          exports: wasmBundle.exports,
          compile_ms: wasmBundle.compileMs,
        },
        wall_ms: stage2Ms,
      },
      stage3_fast_pcc: {
        base_cache_reused: baseInfo.reused,
        base_cert_blake3: pccJson.base_cert_blake3,
        base_cert_wall_ms: baseInfo.wall_ms,
        base_paranoid_elapsed_ms: baseInfo.cert.paranoid_elapsed_ms,
        trust_model: pccJson.trust_model,
        axioms: pccJson.axioms,
        sorry_count: 0,
        wall_ms: pccRes.wall_ms,
        lean_ms: pccJson.lean_ms,
        leanexport_ms: recheck.leanexport_ms,
        nanoda_ms: recheck.nanoda_ms,
        nanoda_decl_count: recheck.nanoda_declarations_checked,
        nanoda_stack_size_bytes: recheck.nanoda_stack_size_bytes,
        stmt_blake3: pccJson.stmt_blake3,
      },
      stage4_pq_lms_impl_cert: {
        signed_impl_cert: signedImplCert,
        public_key_hex: keyPair.publicKeyHex,
        public_key_blake3: keyPair.publicKeyBlake3,
        verify_ok: sigCheck.ok,
        wall_ms: stage4Ms,
      },
      stage5_live_cluster_ship: {
        admission_pq_lms_verified: admissionVerify.ok,
        wasm32_live_smoke: wasmLiveSmoke,
        cluster_target: clusterTarget,
        cluster_deploy: clusterResult,
        wall_ms: stage5Ms,
      },
    };
  } finally {
    if (!keepTempWork) {
      fs.rmSync(workDir, { recursive: true, force: true });
      if (ownedBaseCache) {
        fs.rmSync(actualBaseCacheDir, { recursive: true, force: true });
      }
    }
  }
}

/* =========================================================================
 * CLI Entrypoint
 * ========================================================================= */

async function cliMain() {
  const args = process.argv.slice(2);
  if (args.length === 0 || args.includes('--help') || args.includes('-h')) {
    console.log(
      'Usage: bun tools/noble-ship/noble-ship.mjs <ssaFile.nssa> [--base-cache-dir <dir>] [--spec-id <hex64>] [--skip-cluster]',
    );
    process.exit(0);
  }
  const ssaFile = args.find((a) => !a.startsWith('--'));
  const getFlag = (name) => {
    const idx = args.indexOf(name);
    return idx >= 0 && idx + 1 < args.length ? args[idx + 1] : null;
  };
  const baseCacheDir = getFlag('--base-cache-dir');
  const specId = getFlag('--spec-id');
  const skipCluster = args.includes('--skip-cluster');

  const res = await nobleShip({
    ssaFile,
    specId,
    baseCacheDir,
    clusterTarget: skipCluster ? 'none' : 'nos7-cluster',
  });
  console.log(JSON.stringify(res, null, 2));
}

if (import.meta.main) {
  cliMain().catch((err) => {
    console.error('FATAL:', err);
    process.exit(1);
  });
}
