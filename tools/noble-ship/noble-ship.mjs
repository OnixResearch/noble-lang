#!/usr/bin/env bun
/**
 * GOAT Track 4 — `noble ship`: One-Command Autonomous AI-to-Silicon Pipeline
 * (`tools/noble-ship/noble-ship.mjs`)
 *
 * End-to-end pipeline:
 *   Stage 1: Spec Gate & 4-Layer BLAKE3 Identity + Rust `noble-core compile` -> `.nssa`
 *   Stage 2: Dual-Target Compile (0 Clang / 0 `wasm-ld`) -> x86_64 ELF64 + `wasm32`
 *   Stage 3: Fast Certified-Base PCC Proof (`< 25 s`, `lean4.35+nanoda-8MB+pinned-paranoid-base`, 0 `sorryAx`)
 *   Stage 4: Real Ed25519 Signed `impl_cert` (`node:crypto`) + fail-closed `verifySignedImplCert` (`E_SHIP_BAD_SIGNATURE`)
 *   Stage 5: Live Zero-Downtime Cluster Ship (Ed25519 verify -> `os_gossip_peer.nssa` placement ->
 *            live 0-C11 QEMU KVM `--nos7` Code-Over-Wire W^X `DEPLOY_EXEC_OK val=55` + live `wasm32` peer instantiation)
 *
 * Zero external dependencies. Runs natively on Bun 1.3+.
 *
 * CLI usage:
 *   bun tools/noble-ship/noble-ship.mjs <coreFile.ncore> [--base-cache-dir <dir>] [--spec-id <hex64>] [--skip-cluster]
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
export const ERR_SHIP_BAD_SIGNATURE = 'E_SHIP_BAD_SIGNATURE';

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
 * Stage 4: Real Ed25519 Signed `impl_cert` & Fail-Closed Verifier
 * ========================================================================= */

export function generateSigningKeyPair() {
  const { publicKey, privateKey } = crypto.generateKeyPairSync('ed25519', {
    publicKeyEncoding: { type: 'spki', format: 'pem' },
    privateKeyEncoding: { type: 'pkcs8', format: 'pem' },
  });
  const publicKeyBlake3 = blake3Hex(TEXT_ENCODER.encode(publicKey));
  return {
    algorithm: 'ed25519',
    publicKeyPem: publicKey,
    privateKeyPem: privateKey,
    publicKeyBlake3,
  };
}

/**
 * Sign a canonical `impl_cert` payload with a real Ed25519 private key.
 */
export function signImplCert(payload, privateKeyPem, publicKeyPem = null) {
  const canonicalBytes = Buffer.from(canonicalJson(payload), 'utf8');
  const payloadBlake3 = blake3Hex(new Uint8Array(canonicalBytes));
  const sigBuf = crypto.sign(null, canonicalBytes, privateKeyPem);
  const signatureHex = sigBuf.toString('hex');

  let publicKeyBlake3 = null;
  if (publicKeyPem) {
    publicKeyBlake3 = blake3Hex(TEXT_ENCODER.encode(publicKeyPem));
  } else {
    const derivedPub = crypto.createPublicKey(privateKeyPem).export({ type: 'spki', format: 'pem' });
    publicKeyBlake3 = blake3Hex(TEXT_ENCODER.encode(String(derivedPub)));
  }

  return {
    schema: 'noble-ship-signed-impl-cert/v1',
    signature_algorithm: 'ed25519',
    payload,
    payload_blake3: payloadBlake3,
    public_key_blake3: publicKeyBlake3,
    signature_hex: signatureHex,
    signature_bytes: sigBuf.length,
  };
}

/**
 * Fail-closed Ed25519 verification of a signed `impl_cert`.
 * Rejects ANY 1-bit tamper in `impl_cert.payload`, `payload_blake3`, `signature_hex`,
 * or mismatched public key with `error_code: "E_SHIP_BAD_SIGNATURE"`.
 */
export function verifySignedImplCert(cert, pubKeyPem) {
  const fail = (reason) => ({
    ok: false,
    error_code: ERR_SHIP_BAD_SIGNATURE,
    reason,
  });

  if (!cert || typeof cert !== 'object') {
    return fail('missing or non-object impl_cert');
  }
  if (!pubKeyPem || typeof pubKeyPem !== 'string') {
    return fail('missing Ed25519 public key PEM');
  }
  if (cert.signature_algorithm !== 'ed25519') {
    return fail(`unsupported signature_algorithm: ${cert.signature_algorithm}`);
  }
  if (!cert.payload || typeof cert.payload !== 'object') {
    return fail('missing impl_cert.payload');
  }
  if (typeof cert.signature_hex !== 'string' || !/^[0-9a-f]{128}$/i.test(cert.signature_hex)) {
    return fail('malformed Ed25519 signature_hex (expected 64-byte / 128-hex)');
  }

  // Check canonical payload digest consistency
  let canonicalBytes;
  let computedPayloadBlake3;
  try {
    canonicalBytes = Buffer.from(canonicalJson(cert.payload), 'utf8');
    computedPayloadBlake3 = blake3Hex(new Uint8Array(canonicalBytes));
  } catch (err) {
    return fail(`canonicalization failed: ${err.message}`);
  }
  if (cert.payload_blake3 && cert.payload_blake3 !== computedPayloadBlake3) {
    return fail('payload_blake3 mismatch against canonical payload');
  }

  // Check public key binding if present
  const providedPubBlake3 = blake3Hex(TEXT_ENCODER.encode(pubKeyPem));
  if (cert.public_key_blake3 && cert.public_key_blake3 !== providedPubBlake3) {
    return fail('public_key_blake3 mismatch against provided Ed25519 public key');
  }

  // Real cryptographic Ed25519 signature verification via OpenSSL/BoringSSL in node:crypto
  try {
    const sigBuf = Buffer.from(cert.signature_hex, 'hex');
    if (sigBuf.length !== 64) {
      return fail(`invalid Ed25519 signature length: ${sigBuf.length}`);
    }
    const valid = crypto.verify(null, canonicalBytes, pubKeyPem, sigBuf);
    if (!valid) {
      return fail('Ed25519 cryptographic signature verification failed');
    }
  } catch (err) {
    return fail(`Ed25519 verify threw: ${err.message}`);
  }

  return {
    ok: true,
    error_code: null,
    algorithm: 'ed25519',
    payload_blake3: computedPayloadBlake3,
    public_key_blake3: providedPubBlake3,
  };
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
 * @param {string} opts.coreFile - Path to `.ncore` source (absolute or relative to REPO_ROOT)
 * @param {string} [opts.specId] - Optional frozen `spec_id` (computed deterministically if omitted)
 * @param {string} [opts.baseCacheDir] - Path to certified base PCC cache dir (reused or created once)
 * @param {{ publicKeyPem: string, privateKeyPem: string }} [opts.signingKeyPair] - Ed25519 keypair (generated if omitted)
 * @param {'nos7-cluster'|'none'} [opts.clusterTarget='nos7-cluster'] - Live cluster deployment target
 * @param {boolean} [opts.testTamperControl=true] - Also run live KVM `mesh-tx deploy-tamper` negative control
 * @param {boolean} [opts.keepTempWork=false] - Keep temporary `/tmp/noble-ship-*` artifacts
 */
export async function nobleShip({
  coreFile,
  specId = null,
  baseCacheDir = null,
  signingKeyPair = null,
  clusterTarget = 'nos7-cluster',
  testTamperControl = true,
  keepTempWork = false,
} = {}) {
  if (!coreFile) {
    throw new Error('nobleShip requires `coreFile`');
  }
  const totalT0 = performance.now();
  const absCorePath = path.isAbsolute(coreFile) ? coreFile : path.resolve(REPO_ROOT, coreFile);
  if (!fs.existsSync(absCorePath)) {
    throw new Error(`coreFile not found: ${absCorePath}`);
  }
  const relCorePath = path.relative(REPO_ROOT, absCorePath);

  const nobleCoreBin = resolveNobleBin('noble-core');
  const nobleLowerBin = resolveNobleBin('noble-lower');
  const noblePccBin = resolveNobleBin('noble-pcc');

  const runId = `${process.pid}-${Date.now()}-${Math.floor(Math.random() * 1e5)}`;
  const workDir = `/tmp/noble-ship-work-${runId}`;
  const ownedBaseCache = !baseCacheDir;
  const actualBaseCacheDir = baseCacheDir || `/tmp/noble-ship-base-${runId}`;
  fs.mkdirSync(workDir, { recursive: true });

  try {
    // =========================================================================
    // Stage 1: Spec Gate & 4-Layer BLAKE3 Identity + Rust `noble-core compile`
    // =========================================================================
    const s1T0 = performance.now();
    const nssaPath = path.join(workDir, 'compiled.nssa');
    const coreRes = runCmd(nobleCoreBin, ['compile', absCorePath, '--out-nssa', nssaPath]);
    if (coreRes.status !== 0) {
      throw new Error(
        `noble-core compile failed (rc=${coreRes.status}):\n${coreRes.stderr}\n${coreRes.stdout}`,
      );
    }
    const coreMeta = parseJsonStrict(coreRes.stdout, 'noble-core compile');
    if (coreMeta.status !== 'ok' || coreMeta.validated_by_noble_ssa !== true) {
      throw new Error(`noble-core compile did not validate via noble-ssa: ${JSON.stringify(coreMeta)}`);
    }
    const nssaSrc = fs.readFileSync(nssaPath, 'utf8');
    const fnName = coreMeta.fn_name;

    // 4-Layer Content-Addressed Identity (spec_id -> contract_id -> abi_id -> impl_cert)
    const computedSpecId =
      specId ||
      domainBlake3('noble-spec/v1', {
        fn_name: fnName,
        core_blake3: coreMeta.core_blake3,
        core_alpha_blake3: coreMeta.core_alpha_blake3,
        spec_sem_id: 'noble-core-storeworld-spec/v1',
      });
    const contractId = domainBlake3('noble-contract/v1', {
      spec_id: computedSpecId,
      fn_name: fnName,
      nssa_blake3: coreMeta.nssa_blake3,
      ssa_canonical_blake3: coreMeta.ssa_canonical_blake3,
      static_stack_bound_bytes: coreMeta.static_stack_bound_bytes,
      validated_by_noble_ssa: true,
    });
    const abiId = domainBlake3('noble-abi/v1', {
      contract_id: contractId,
      targets: ['x86_64-sysv-storeworld', 'wasm32-storeworld'],
      calling_conv: 'sysv_amd64+wasm32_i64',
      max_stack_bytes: coreMeta.static_stack_bound_bytes,
    });
    const stage1Ms = Number((performance.now() - s1T0).toFixed(3));

    // =========================================================================
    // Stage 2: Dual-Target Compile (0 Clang / 0 `wasm-ld`)
    // =========================================================================
    const s2T0 = performance.now();
    const elfPath = path.join(workDir, `${fnName}.so`);
    const witnessPath = path.join(workDir, `${fnName}.witness.json`);
    const binPath = path.join(workDir, `${fnName}.bin`);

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
    // Stage 4: Real Ed25519 Signed `impl_cert`
    // =========================================================================
    const s4T0 = performance.now();
    const keyPair = signingKeyPair || generateSigningKeyPair();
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
    const signedImplCert = signImplCert(
      implCertPayload,
      keyPair.privateKeyPem,
      keyPair.publicKeyPem,
    );
    const sigCheck = verifySignedImplCert(signedImplCert, keyPair.publicKeyPem);
    if (!sigCheck.ok) {
      throw new Error(`Stage 4 Ed25519 self-verify failed (${sigCheck.error_code}): ${sigCheck.reason}`);
    }
    const stage4Ms = Number((performance.now() - s4T0).toFixed(3));

    // =========================================================================
    // Stage 5: Live Zero-Downtime Cluster Ship (Ed25519 gate -> wasm32 + KVM --nos7)
    // =========================================================================
    const s5T0 = performance.now();

    // Gate: re-verify Ed25519 impl_cert before any cluster admission!
    const admissionVerify = verifySignedImplCert(signedImplCert, keyPair.publicKeyPem);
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
      stage1_spec_and_core: {
        core_blake3: coreMeta.core_blake3,
        core_alpha_blake3: coreMeta.core_alpha_blake3,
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
      stage4_ed25519_impl_cert: {
        signed_impl_cert: signedImplCert,
        public_key_pem: keyPair.publicKeyPem,
        verify_ok: sigCheck.ok,
        wall_ms: stage4Ms,
      },
      stage5_live_cluster_ship: {
        admission_ed25519_verified: admissionVerify.ok,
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
      'Usage: bun tools/noble-ship/noble-ship.mjs <coreFile.ncore> [--base-cache-dir <dir>] [--spec-id <hex64>] [--skip-cluster]',
    );
    process.exit(0);
  }
  const coreFile = args.find((a) => !a.startsWith('--'));
  const getFlag = (name) => {
    const idx = args.indexOf(name);
    return idx >= 0 && idx + 1 < args.length ? args[idx + 1] : null;
  };
  const baseCacheDir = getFlag('--base-cache-dir');
  const specId = getFlag('--spec-id');
  const skipCluster = args.includes('--skip-cluster');

  const res = await nobleShip({
    coreFile,
    specId,
    baseCacheDir,
    clusterTarget: skipCluster ? 'none' : 'nos7-cluster',
  });
  // Omit PEM from compact CLI stdout unless requested
  const out = {
    ...res,
    stage4_ed25519_impl_cert: {
      ...res.stage4_ed25519_impl_cert,
      public_key_pem: undefined,
    },
  };
  console.log(JSON.stringify(out, null, 2));
}

if (import.meta.main) {
  cliMain().catch((err) => {
    console.error('FATAL:', err);
    process.exit(1);
  });
}
