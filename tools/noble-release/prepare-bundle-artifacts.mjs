#!/usr/bin/env bun
/**
 * prepare-bundle-artifacts.mjs — Deterministic stage helper for the Noble
 * consumer release bundle.
 *
 * Builds and self-verifies THREE authenticated-byte `.npkg` containers. Shipping slices and
 * symbols declare `AUTHENTICATED_BYTES`; the static verdict is `authenticated_unreplayed`
 * (`admitted=false`, `verified=false`). No receipt is authored here.
 *   1. `lib/libnoble_crypto.npkg` (14 symbols, 12,967 B .text, 0 B uncovered RX,
 *      264 B max stack, SP 800-208 LMS signed + keyless `pins/spec-pins.json`)
 *   2. `lib/libnoble_parse.npkg`  (3 symbols: `noble_utf8_validate_fast` AVX2 506 B +
 *      `noble_http1_req_parse` + `noble_dns_wire_parse`, 0 B uncovered RX,
 *      SP 800-208 LMS signed + keyless `pins/parse-spec-pins.json`)
 *   3. `lib/libnoble_crypto_fat.npkg` (4-ISA multi-ISA fat `.npkg` packed via
 *      `noble-pack fat-pack` under ONE canonical `spec_id`:
 *      `x86_64-avx512vl` + `x86_64-avx2` + `aarch64-neon` + `wasm32`,
 *      SP 800-208 LMS signed as a `noble-lms-npkg-envelope/v1` over every section digest)
 *
 * Also writes:
 *   - `<stage-dir>/pins/dev-ci-lms-pubkey.json` (honestly labeled dev/CI test key)
 *   - `<stage-dir>/pins/spec-pins.json`         (`noble-pinned-spec-manifest/v2` for crypto)
 *   - `<stage-dir>/pins/parse-spec-pins.json`   (`noble-pinned-spec-manifest/v2` for parsers)
 *
 * Also provides a portable zero-dependency BLAKE3 file digest mode for `BLAKE3SUMS`:
 *   bun tools/noble-release/prepare-bundle-artifacts.mjs --blake3-file <PATH>
 *
 * Usage:
 *   bun tools/noble-release/prepare-bundle-artifacts.mjs \
 *     --stage-dir <DIR> --witness-bin <PATH> --pack-bin <PATH> [--lower-bin <PATH>] \
 *     [--evidence-dir <DIR> --independent-pubkey-json <PATH>]
 *
 * `--evidence-dir` must contain a complete externally produced StoreWorld evidence set
 * (`approval.json`, `symbol-receipts.json`, `spec-manifest.json`, `exports/`, `storeworld/`).
 * Every receipt is rederived through the trusted witness CLI before packing; partial or
 * mismatched evidence fails closed. Without it, packages carry no witness at all.
 */

import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

import {
  blake3Domain,
  blake3Hex,
  buildElf64SharedObject,
  buildLibNobleCrypto,
  extractLeanChunks,
  extractLeanStaticStackBound,
  KERNEL_SPECS,
  packLibNobleCryptoNpkg,
  stripLeanComments,
} from "../noble-crypto-so/build-so.mjs";
import {
  npkgSigningInputsFromHeader,
  signNpkgEnvelope,
  TestLmsSigner,
} from "../noble-crypto-so/iroh-bundle-hotswap.mjs";
import {
  assertAuthenticatedUnreplayedVerdict,
  buildBoundaryPackageEnvelopeV2,
  buildSpecPinsManifest,
  loadTransportEvidence,
  AUTHENTICATED_BYTES_TIER,
} from "../noble-crypto-so/evidence-transport.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..", "..");

const args = process.argv.slice(2);
let stageDir = null;
let witnessBin = null;
let packBin = null;
let lowerBin = null;
let blake3File = null;
let evidenceDir = null;
let independentPubkeyJson = null;

for (let i = 0; i < args.length; i++) {
  if (args[i] === "--stage-dir" && args[i + 1]) stageDir = args[++i];
  else if (args[i] === "--witness-bin" && args[i + 1]) witnessBin = args[++i];
  else if (args[i] === "--pack-bin" && args[i + 1]) packBin = args[++i];
  else if (args[i] === "--lower-bin" && args[i + 1]) lowerBin = args[++i];
  else if (args[i] === "--blake3-file" && args[i + 1]) blake3File = args[++i];
  else if (args[i] === "--evidence-dir" && args[i + 1]) evidenceDir = args[++i];
  else if (args[i] === "--independent-pubkey-json" && args[i + 1]) independentPubkeyJson = args[++i];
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
    "Usage: bun tools/noble-release/prepare-bundle-artifacts.mjs --stage-dir <DIR> --witness-bin <PATH> --pack-bin <PATH> [--lower-bin <PATH>] [--evidence-dir <DIR> --independent-pubkey-json <PATH>] | --blake3-file <PATH>",
  );
  process.exit(2);
}

if (Boolean(evidenceDir) !== Boolean(independentPubkeyJson)) {
  console.error("--evidence-dir and --independent-pubkey-json must be supplied together");
  process.exit(2);
}

function currentGitCommit() {
  const res = spawnSync("git", ["rev-parse", "HEAD"], { cwd: REPO_ROOT, encoding: "utf8" });
  return res.status === 0 ? res.stdout.trim() : "unknown";
}

function resolveExecutable(name, envKey, extraCandidates = []) {
  if (envKey && process.env[envKey] && fs.existsSync(process.env[envKey])) {
    return process.env[envKey];
  }
  const which = spawnSync("which", [name], { encoding: "utf8" });
  if (which.status === 0 && which.stdout.trim()) {
    return which.stdout.trim();
  }
  for (const cand of extraCandidates) {
    if (cand && fs.existsSync(cand)) return cand;
  }
  throw new Error(`Required executable '${name}' not found`);
}

function resolveNobleLowerBin() {
  if (lowerBin && fs.existsSync(lowerBin)) return lowerBin;
  const home = os.homedir();
  const candidates = [
    process.env.NOBLE_LOWER_BIN,
    process.env.CARGO_TARGET_DIR && path.join(process.env.CARGO_TARGET_DIR, "release", "noble-lower"),
    process.env.CARGO_TARGET_DIR && path.join(process.env.CARGO_TARGET_DIR, "debug", "noble-lower"),
    path.join(REPO_ROOT, "target", "release", "noble-lower"),
    path.join(REPO_ROOT, "target", "debug", "noble-lower"),
    path.join(home, ".cargo-target", "release", "noble-lower"),
    path.join(home, ".cargo-target", "debug", "noble-lower"),
  ].filter((c) => Boolean(c) && fs.existsSync(c));
  if (candidates.length > 0) {
    candidates.sort((a, b) => fs.statSync(b).mtimeMs - fs.statSync(a).mtimeMs);
    return candidates[0];
  }
  throw new Error("noble-lower binary not found (pass --lower-bin <PATH> or build release noble-lower)");
}

/**
 * Extract `def <defName> : List (List Nat) := [...]` (used in `NobleParseFastByteProof.lean`)
 * or `List (List UInt8)` strictly validating every byte is in [0, 255].
 */
function extractLeanNatOrUInt8Chunks(leanAbsPath, defName) {
  const src = stripLeanComments(fs.readFileSync(leanAbsPath, "utf8"));
  const natMarker = `def ${defName} : List (List Nat) :=`;
  const idx = src.indexOf(natMarker);
  if (idx === -1) {
    return extractLeanChunks(leanAbsPath, defName);
  }
  const tail = src.slice(idx + natMarker.length);
  const open = tail.indexOf("[");
  if (open === -1) throw new Error(`Missing '[' after '${natMarker}' in ${leanAbsPath}`);
  let depth = 0;
  let end = -1;
  for (let i = open; i < tail.length; i++) {
    if (tail[i] === "[") depth++;
    else if (tail[i] === "]") {
      depth--;
      if (depth === 0) {
        end = i + 1;
        break;
      }
    }
  }
  if (end === -1) throw new Error(`Unclosed '[' after '${natMarker}' in ${leanAbsPath}`);
  const body = tail.slice(open, end);
  const nums = body.match(/0x[0-9a-fA-F]+|\b\d+\b/g) || [];
  const bytes = nums.map((tok) => {
    const v = tok.startsWith("0x") || tok.startsWith("0X")
      ? Number.parseInt(tok, 16)
      : Number.parseInt(tok, 10);
    if (!Number.isInteger(v) || v < 0 || v > 255) {
      throw new Error(`Invalid byte literal '${tok}' in ${defName} (${leanAbsPath})`);
    }
    return v;
  });
  if (bytes.length === 0) throw new Error(`Empty byte list in ${defName} (${leanAbsPath})`);
  return Uint8Array.from(bytes);
}

function compileNssaRegalloc(lowerExe, nssaRel, outBinPath) {
  const nssaAbs = path.join(REPO_ROOT, nssaRel);
  const res = spawnSync(
    lowerExe,
    ["compile-store-world-regalloc", "--ssa", nssaAbs, "--out-bin", outBinPath],
    { cwd: REPO_ROOT, encoding: "utf8" },
  );
  assert.equal(
    res.status,
    0,
    `noble-lower compile-store-world-regalloc failed for ${nssaRel}:\n${res.stdout}\n${res.stderr}`,
  );
  const meta = JSON.parse(res.stdout);
  assert.equal(meta.status, "ok", `noble-lower returned non-ok for ${nssaRel}: ${res.stdout}`);
  const bytes = new Uint8Array(fs.readFileSync(outBinPath));
  assert.equal(
    bytes.length,
    meta.regalloc_text_len,
    `compiled binary length mismatch for ${nssaRel}: ${bytes.length} != ${meta.regalloc_text_len}`,
  );
  return { meta, bytes };
}

/**
 * Extract the single PF_X PT_LOAD byte range from an ELF64 little-endian shared object
 * and assert expected e_machine and zero W+X segments.
 */
function extractElf64SingleExecSegment(elfBytes, expectedMachine) {
  const dv = new DataView(elfBytes.buffer, elfBytes.byteOffset, elfBytes.byteLength);
  assert.equal(elfBytes[0], 0x7f);
  assert.equal(elfBytes[1], 0x45);
  assert.equal(elfBytes[2], 0x4c);
  assert.equal(elfBytes[3], 0x46);
  assert.equal(elfBytes[4], 2, "expected ELF64");
  assert.equal(elfBytes[5], 1, "expected little-endian ELF64");
  const eMachine = dv.getUint16(18, true);
  assert.equal(eMachine, expectedMachine, `unexpected ELF e_machine ${eMachine} != ${expectedMachine}`);
  const phoff = Number(dv.getBigUint64(32, true));
  const phentsize = dv.getUint16(54, true);
  const phnum = dv.getUint16(56, true);
  let execSlice = null;
  let execCount = 0;
  for (let i = 0; i < phnum; i++) {
    const base = phoff + i * phentsize;
    const pType = dv.getUint32(base, true);
    if (pType !== 1) continue; // PT_LOAD
    const pFlags = dv.getUint32(base + 4, true);
    assert.equal((pFlags & 0x3) === 0x3, false, "W+X PT_LOAD segment forbidden");
    if ((pFlags & 0x1) !== 0) {
      execCount++;
      const pOff = Number(dv.getBigUint64(base + 8, true));
      const pFilesz = Number(dv.getBigUint64(base + 32, true));
      execSlice = new Uint8Array(elfBytes.subarray(pOff, pOff + pFilesz));
    }
  }
  assert.equal(execCount, 1, `expected exactly 1 PF_X PT_LOAD segment, got ${execCount}`);
  assert.ok(execSlice && execSlice.length > 0, "empty PF_X PT_LOAD segment");
  return execSlice;
}

/**
 * Freestanding zero-libc-header BLAKE3 7-round compression source with exact
 * 4-arg StoreWorld ABI parity (`noble_blake3_compress(ctx, io, op, len)`).
 * Used ONLY for out-of-TCB cross-compiled `aarch64-neon`
 * and `wasm32` slices in `libnoble_crypto_fat.npkg` (never claims Lean T1 proof
 * for non-x86_64 targets).
 */
const FREESTANDING_BLAKE3_C = `
typedef unsigned char uint8_t;
typedef unsigned int uint32_t;
typedef long long int64_t;

static inline uint32_t b3_rd32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8)
         | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static inline void b3_wr32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8);
    p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}
static inline uint32_t b3_rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}
static inline void b3_g(uint32_t s[16], int a, int b, int c, int d, uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx; s[d] = b3_rotr32(s[d] ^ s[a], 16u);
    s[c] = s[c] + s[d];      s[b] = b3_rotr32(s[b] ^ s[c], 12u);
    s[a] = s[a] + s[b] + my; s[d] = b3_rotr32(s[d] ^ s[a], 8u);
    s[c] = s[c] + s[d];      s[b] = b3_rotr32(s[b] ^ s[c], 7u);
}
static inline void b3_permute(uint32_t m[16]) {
    uint32_t t0=m[2],t1=m[6],t2=m[3],t3=m[10],t4=m[7],t5=m[0],t6=m[4],t7=m[13];
    uint32_t t8=m[1],t9=m[11],t10=m[12],t11=m[5],t12=m[9],t13=m[14],t14=m[15],t15=m[8];
    m[0]=t0;m[1]=t1;m[2]=t2;m[3]=t3;m[4]=t4;m[5]=t5;m[6]=t6;m[7]=t7;
    m[8]=t8;m[9]=t9;m[10]=t10;m[11]=t11;m[12]=t12;m[13]=t13;m[14]=t14;m[15]=t15;
}
int64_t noble_blake3_compress(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len) {
    (void)len;
    if (op != 1 && op != 2) return -44;
    uint32_t cv[8], m[16], s[16];
    for (int i = 0; i < 8; i++) cv[i] = b3_rd32(ctx + i * 4);
    for (int i = 0; i < 16; i++) m[i] = b3_rd32(io + i * 4);
    for (int i = 0; i < 8; i++) s[i] = cv[i];
    s[8]=0x6A09E667u; s[9]=0xBB67AE85u; s[10]=0x3C6EF372u; s[11]=0xA54FF53Au;
    s[12]=b3_rd32(ctx+32); s[13]=b3_rd32(ctx+36); s[14]=b3_rd32(ctx+40); s[15]=b3_rd32(ctx+44);
    for (int r = 0; r < 7; r++) {
        b3_g(s,0,4,8,12,m[0],m[1]);   b3_g(s,1,5,9,13,m[2],m[3]);
        b3_g(s,2,6,10,14,m[4],m[5]);  b3_g(s,3,7,11,15,m[6],m[7]);
        b3_g(s,0,5,10,15,m[8],m[9]);  b3_g(s,1,6,11,12,m[10],m[11]);
        b3_g(s,2,7,8,13,m[12],m[13]); b3_g(s,3,4,9,14,m[14],m[15]);
        if (r < 6) b3_permute(m);
    }
    for (int i = 0; i < 8; i++) { s[i] ^= s[i+8]; s[i+8] ^= cv[i]; }
    int n = (op == 1) ? 16 : 8;
    for (int i = 0; i < n; i++) b3_wr32(io + 64 + i * 4, s[i]);
    return (op == 1) ? 64 : 32;
}
`;

function selfVerifyNpkgDualMode({
  witnessExe,
  npkgPath,
  pubkeyPath,
  specPinsPath,
  expectedManifest,
  expectedBlake3,
  witness,
}) {
  const verifyRun = spawnSync(
    witnessExe,
    ["verify-npkg", "--npkg", npkgPath, "--pubkey-json", pubkeyPath],
    { encoding: "utf8" },
  );
  assert.equal(
    verifyRun.status,
    0,
    `noble-witness-check verify-npkg (LMS) failed for ${path.basename(npkgPath)}:\n${verifyRun.stdout}\n${verifyRun.stderr}`,
  );
  const verdict = JSON.parse(verifyRun.stdout);
  assertAuthenticatedUnreplayedVerdict(verdict, {
    expectedAbiId: expectedManifest.abi_id,
    npkgBlake3: expectedBlake3,
    exportedSymbolCount: expectedManifest.kernel_count,
  });
  assert.equal(verdict.wx_clean, true);
  if (witness === "symbol_receipts") {
    assert.equal(verdict.symbol_receipts?.receipt_bound_symbol_count, expectedManifest.kernel_count);
  } else {
    assert.equal(verdict.symbol_receipts ?? null, null);
  }

  const keylessRun = spawnSync(
    witnessExe,
    ["verify-npkg", "--npkg", npkgPath, "--pinned-spec-manifest", specPinsPath],
    { encoding: "utf8" },
  );
  assert.equal(
    keylessRun.status,
    0,
    `noble-witness-check verify-npkg (--pinned-spec-manifest) failed for ${path.basename(npkgPath)}:\n${keylessRun.stdout}\n${keylessRun.stderr}`,
  );
  const keylessVerdict = JSON.parse(keylessRun.stdout);
  assert.equal(keylessVerdict.auth_mode, "pinned_spec_id_zero_key");
  assertAuthenticatedUnreplayedVerdict(keylessVerdict, {
    expectedAbiId: expectedManifest.abi_id,
    npkgBlake3: expectedBlake3,
    exportedSymbolCount: expectedManifest.kernel_count,
  });
  if (witness === "symbol_receipts") {
    assert.equal(Object.keys(keylessVerdict.pinned_spec_ids ?? {}).length, expectedManifest.kernel_count);
  } else {
    assert.equal(keylessVerdict.pinned_spec_ids ?? null, null, "no-witness pins must not claim a spec map");
  }
  return { verdict, keylessVerdict };
}

const scratchDir = fs.mkdtempSync(path.join(os.tmpdir(), "noble-release-stage-"));
try {
  const libDir = path.join(stageDir, "lib");
  const pinsDir = path.join(stageDir, "pins");
  const includeDir = path.join(stageDir, "include");
  fs.mkdirSync(libDir, { recursive: true });
  fs.mkdirSync(pinsDir, { recursive: true });
  fs.mkdirSync(includeDir, { recursive: true });

  // Ship freestanding C99 core + bare-metal port + optional POSIX adapter headers in bundle include/
  for (const hdr of ["noble_npkg_core.h", "noble_npkg_port_baremetal.h", "noble_npkg.h"]) {
    const src = path.join(REPO_ROOT, "tools", "noble-pack", "include", hdr);
    const dst = path.join(includeDir, hdr);
    fs.copyFileSync(src, dst);
    fs.chmodSync(dst, 0o644);
  }

  const gitCommit = currentGitCommit();

  // Deterministic dev/CI SP 800-208 LMS_SHAKE_M32_H5 signer (explicitly labeled non-HSM).
  // Leaves 0..1 -> libnoble_crypto.npkg, leaves 2..3 -> libnoble_parse.npkg,
  // leaf 4 -> libnoble_crypto_fat.npkg (ZERO leaf reuse).
  const signer = new TestLmsSigner(
    Uint8Array.from({ length: 16 }, (_, i) => (i * 11 + 3) & 0xff),
    Uint8Array.from({ length: 32 }, (_, i) => (i * 17 + 5) & 0xff),
  );
  const pubkeyHex = signer.publicKeyHex();
  const pubkeyObj = {
    schema: "noble-lms-pubkey/v1",
    algorithm: "NIST SP 800-208 LMS_SHAKE_M32_H5",
    key_role: "dev_ci_test_only",
    warning:
      "Deterministic dev/CI LMS test key for alpha release packaging (NOT a hardware HSM root). " +
      "For keyless zero-trust verification, pin pins/spec-pins.json or pins/parse-spec-pins.json " +
      "(--pinned-spec-manifest), or re-sign with your own hardware root key.",
    lms_pubkey_hex: pubkeyHex,
  };
  const pubkeyPath = path.join(pinsDir, "dev-ci-lms-pubkey.json");
  fs.writeFileSync(pubkeyPath, JSON.stringify(pubkeyObj, null, 2) + "\n");

  // =========================================================================
  // 1. Build 14-symbol libnoble_crypto.npkg (12,967 B .text, 0 B uncovered RX)
  // =========================================================================
  const { soPath, manifestPath, manifest } = buildLibNobleCrypto(scratchDir, {
    emitNpkg: false,
  });
  assert.equal(manifest.kernel_count, 14, `expected 14 kernels, got ${manifest.kernel_count}`);
  assert.equal(manifest.text_len_bytes, 12967, `expected 12,967 B .text, got ${manifest.text_len_bytes}`);
  assert.equal(manifest.uncovered_rx_bytes, 0, "every RX byte must belong to a symbol");
  assert.equal(manifest.inter_symbol_padding_bytes, 0, "inter_symbol_padding_bytes MUST be 0");
  assert.equal(manifest.trailing_padding_bytes, 0, "trailing_padding_bytes MUST be 0");
  assert.equal(manifest.max_stack_bound_bytes, 264, `expected 264 B max stack, got ${manifest.max_stack_bound_bytes}`);

  // Shipping slices carry AUTHENTICATED_BYTES only. Historical T1/T2 labels are descriptive
  // claims about individual proof artefacts, not consumer certification of the shipped bytes.
  manifest.verification_tier = AUTHENTICATED_BYTES_TIER;
  manifest.evidence_scope = "authenticated_bytes_no_consumer_certification";
  manifest.semantic_admission = false;
  for (const sym of manifest.symbols) {
    sym.verification_tier = AUTHENTICATED_BYTES_TIER;
    sym.evidence_scope = "authenticated_bytes_no_consumer_certification";
  }
  fs.writeFileSync(manifestPath, JSON.stringify(manifest, null, 2) + "\n");

  // Genuine StoreWorld evidence is transported only when a complete external evidence set is
  // supplied; each receipt is rederived through the trusted witness CLI. Otherwise this package
  // ships authenticated bytes with NO witness and claims no proof.
  let cryptoEvidence = null;
  if (evidenceDir) {
    cryptoEvidence = loadTransportEvidence({
      evidenceDir,
      manifest,
      witnessBin,
      independentPubkeyPath: independentPubkeyJson,
      spawnSync,
    });
    assert.equal(cryptoEvidence.approval.spec_id, manifest.spec_id, "evidence spec_id != manifest");
    assert.equal(cryptoEvidence.approval.contract_id, manifest.contract_id, "evidence contract_id != manifest");
    assert.equal(cryptoEvidence.approval.abi_id, manifest.abi_id, "evidence abi_id != manifest");
    assert.equal(cryptoEvidence.approval.so_blake3, manifest.so_blake3, "evidence so_blake3 != manifest");
  }

  let cryptoApprovalPath;
  let cryptoSymBundlePath = null;
  let cryptoPubkeyPath = pubkeyPath;
  if (cryptoEvidence) {
    cryptoApprovalPath = path.join(evidenceDir, "approval.json");
    cryptoSymBundlePath = path.join(evidenceDir, "symbol-receipts.json");
    cryptoPubkeyPath = independentPubkeyJson;
  } else {
    const cryptoEnv = buildBoundaryPackageEnvelopeV2(signer, 0, manifest);
    cryptoApprovalPath = path.join(scratchDir, "crypto-lms-envelope.json");
    fs.writeFileSync(cryptoApprovalPath, JSON.stringify(cryptoEnv, null, 2) + "\n");
  }

  const npkgOutPath = path.join(libDir, "libnoble_crypto.npkg");
  const packedCrypto = packLibNobleCryptoNpkg({
    soPath,
    manifestPath,
    witnessPath: cryptoSymBundlePath,
    approvalPath: cryptoApprovalPath,
    outPath: npkgOutPath,
    noblePackBin: packBin,
  });

  const specPinsPath = path.join(pinsDir, "spec-pins.json");
  const cryptoWitness = cryptoEvidence ? "symbol_receipts" : "none";
  fs.writeFileSync(
    specPinsPath,
    JSON.stringify(
      buildSpecPinsManifest({ manifest, bundle: cryptoEvidence?.bundle ?? null, witness: cryptoWitness }),
      null,
      2,
    ) + "\n",
  );

  const { verdict: cryptoVerdict } = selfVerifyNpkgDualMode({
    witnessExe: witnessBin,
    npkgPath: npkgOutPath,
    pubkeyPath: cryptoPubkeyPath,
    specPinsPath,
    expectedManifest: manifest,
    expectedBlake3: packedCrypto.npkgBlake3,
    witness: cryptoWitness,
  });

  // =========================================================================
  // 2. Build 3-symbol libnoble_parse.npkg (UTF-8 AVX2 506 B + HTTP/1.1 + DNS)
  // =========================================================================
  const lowerExe = resolveNobleLowerBin();
  const parseLeanRel = "verification/gpu-lower/proofs/NobleParseFastByteProof.lean";
  const parseLeanAbs = path.join(REPO_ROOT, parseLeanRel);

  const utf8Bytes = extractLeanNatOrUInt8Chunks(parseLeanAbs, "utf8ValidateFastChunks");
  assert.equal(utf8Bytes.length, 506, `expected 506 B UTF-8 AVX2 kernel, got ${utf8Bytes.length}`);
  const utf8StackBound = extractLeanStaticStackBound(parseLeanAbs, "utf8ValidateFastStackBound", null);
  assert.equal(utf8StackBound, 8, `expected 8 B UTF-8 stack bound, got ${utf8StackBound}`);

  const http1Compiled = compileNssaRegalloc(
    lowerExe,
    "kernels/parse/http1_req_parse.nssa",
    path.join(scratchDir, "http1_req_parse.bin"),
  );
  const dnsCompiled = compileNssaRegalloc(
    lowerExe,
    "kernels/parse/dns_wire_parse.nssa",
    path.join(scratchDir, "dns_wire_parse.bin"),
  );

  const parseKernels = [
    {
      symbol: "noble_utf8_validate_fast",
      nssaPath: "kernels/parse/utf8_validate_simd.nssa",
      leanPath: parseLeanRel,
      defName: "utf8ValidateFastChunks",
      progName: "utf8ValidateFastStackBound",
      planName: null,
      isaRequired: "x86_64+avx2",
      stackBoundBytes: utf8StackBound,
      verification_tier: AUTHENTICATED_BYTES_TIER,
      evidence_scope: "authenticated_bytes_no_consumer_certification",
      bytes: utf8Bytes,
      artifact_blake3: blake3Hex(utf8Bytes),
      nssa_blake3: blake3Hex(fs.readFileSync(path.join(REPO_ROOT, "kernels/parse/utf8_validate_simd.nssa"))),
    },
    {
      symbol: "noble_http1_req_parse",
      nssaPath: "kernels/parse/http1_req_parse.nssa",
      leanPath: parseLeanRel,
      defName: "http1ReqParseSpec",
      progName: "http1ReqParseSpec",
      planName: null,
      isaRequired: "x86_64",
      stackBoundBytes: http1Compiled.meta.static_stack_bound_bytes,
      verification_tier: AUTHENTICATED_BYTES_TIER,
      evidence_scope: "spec_only_no_compiled_byte_refinement",
      bytes: http1Compiled.bytes,
      artifact_blake3: blake3Hex(http1Compiled.bytes),
      nssa_blake3: blake3Hex(fs.readFileSync(path.join(REPO_ROOT, "kernels/parse/http1_req_parse.nssa"))),
    },
    {
      symbol: "noble_dns_wire_parse",
      nssaPath: "kernels/parse/dns_wire_parse.nssa",
      leanPath: parseLeanRel,
      defName: "dnsWireParseSpec",
      progName: "dnsWireParseSpec",
      planName: null,
      isaRequired: "x86_64",
      stackBoundBytes: dnsCompiled.meta.static_stack_bound_bytes,
      verification_tier: AUTHENTICATED_BYTES_TIER,
      evidence_scope: "spec_only_no_compiled_byte_refinement",
      bytes: dnsCompiled.bytes,
      artifact_blake3: blake3Hex(dnsCompiled.bytes),
      nssa_blake3: blake3Hex(fs.readFileSync(path.join(REPO_ROOT, "kernels/parse/dns_wire_parse.nssa"))),
    },
  ];

  const { elf: parseElf, textBytes: parseTextBytes, symbolLayout: parseLayout } =
    buildElf64SharedObject(parseKernels);
  const parseSoBlake3 = blake3Hex(parseElf);
  const parseTextBlake3 = blake3Hex(parseTextBytes);
  const parseMaxStack = Math.max(...parseLayout.map((s) => s.stackBoundBytes));
  const parseCanonicalOrder = [...parseLayout].sort((a, b) => a.symbol.localeCompare(b.symbol));
  const parseSpecId = blake3Domain("noble-spec/v1", [
    "libnoble_parse/v1",
    ...parseCanonicalOrder.map((s) => `${s.symbol}:${s.nssa_blake3}`),
  ]);
  const parseContractId = blake3Domain("noble-contract/v1", [
    parseSpecId,
    "x86_64-storeworld-4arg",
    "wx_clean:true",
    "zero_dt_needed:true",
    // Historical contract hash input, not a proof verdict.
    "zero_unverified_rx_bytes:true",
  ]);
  const parseAbiId = blake3Domain("noble-abi/v1", [
    parseContractId,
    "x86_64-unknown-linux-gnu",
    "sysv_amd64",
    "isa_required:x86_64+avx2",
    `max_stack_bytes:${parseMaxStack}`,
  ]);

  const parseManifest = {
    schema: "noble-crypto-so-manifest/v1",
    library_name: "libnoble_parse.so",
    git_commit: gitCommit,
    verification_tier: AUTHENTICATED_BYTES_TIER,
    evidence_scope: "authenticated_bytes_only",
    semantic_admission: false,
    isa_required: "x86_64+avx2",
    kernel_count: parseLayout.length,
    spec_id: parseSpecId,
    contract_id: parseContractId,
    abi_id: parseAbiId,
    so_blake3: parseSoBlake3,
    so_size_bytes: parseElf.length,
    text_vaddr: 0x1000,
    text_len_bytes: parseTextBytes.length,
    text_blake3: parseTextBlake3,
    uncovered_rx_bytes: 0,
    inter_symbol_padding_bytes: 0,
    trailing_padding_bytes: 0,
    max_stack_bound_bytes: parseMaxStack,
    elf_security: {
      elf_type: "ET_DYN",
      wx_clean: true,
      pt_load_count: 2,
      exec_pt_load_count: 1,
      dt_needed_count: 0,
      pt_interp_present: false,
      pt_tls_present: false,
      pt_gnu_stack_nx: true,
      pt_dynamic_mapped_equal: true,
      section_headers_present: true,
      ifunc_count: 0,
    },
    symbols: parseLayout.map((s) => ({
      name: s.symbol,
      vaddr: s.vaddr,
      size_bytes: s.bytes.length,
      artifact_blake3: s.artifact_blake3,
      nssa_source: s.nssaPath,
      nssa_blake3: s.nssa_blake3,
      lean_proof: s.leanPath,
      lean_def: s.defName,
      lean_prog: s.progName,
      lean_plan: s.planName ?? null,
      isa_required: s.isaRequired,
      stack_bound_bytes: s.stackBoundBytes,
      verification_tier: s.verification_tier,
      evidence_scope: s.evidence_scope,
    })),
  };

  const parseSoPath = path.join(scratchDir, "libnoble_parse.so");
  const parseManifestPath = path.join(scratchDir, "noble-parse-manifest.json");
  fs.writeFileSync(parseSoPath, parseElf);
  fs.writeFileSync(parseManifestPath, JSON.stringify(parseManifest, null, 2) + "\n");

  const parseEnv = buildBoundaryPackageEnvelopeV2(signer, 2, parseManifest);
  const parseEnvPath = path.join(scratchDir, "parse-lms-envelope.json");
  fs.writeFileSync(parseEnvPath, JSON.stringify(parseEnv, null, 2) + "\n");

  const parseNpkgOutPath = path.join(libDir, "libnoble_parse.npkg");
  const packedParse = packLibNobleCryptoNpkg({
    soPath: parseSoPath,
    manifestPath: parseManifestPath,
    witnessPath: null,
    approvalPath: parseEnvPath,
    outPath: parseNpkgOutPath,
    noblePackBin: packBin,
  });

  const parseSpecPinsPath = path.join(pinsDir, "parse-spec-pins.json");
  fs.writeFileSync(
    parseSpecPinsPath,
    JSON.stringify(buildSpecPinsManifest({ manifest: parseManifest, witness: "none" }), null, 2) + "\n",
  );

  const { verdict: parseVerdict } = selfVerifyNpkgDualMode({
    witnessExe: witnessBin,
    npkgPath: parseNpkgOutPath,
    pubkeyPath,
    specPinsPath: parseSpecPinsPath,
    expectedManifest: parseManifest,
    expectedBlake3: packedParse.npkgBlake3,
    witness: "none",
  });

  // =========================================================================
  // 3. Build 4-ISA Multi-ISA Fat libnoble_crypto_fat.npkg via `noble-pack fat-pack`
  //    Sharing ONE canonical spec_id & contract_id across:
  //      - x86_64-avx512vl (14 verbatim Lean-4.35-proved symbols, 12,967 B)
  //      - x86_64-avx2     (9 verbatim Lean-4.35-proved pure-AVX2/baseline symbols, 0 AVX-512)
  //      - aarch64-neon    (freestanding EM_AARCH64 ELF64 noble_blake3_compress)
  //      - wasm32          (real WebAssembly 1.0 module verified live vs official BLAKE3 KAT)
  // =========================================================================

  // 3a. Pure-AVX2/baseline x86_64 slice (verbatim Lean 4.35 proofs, ZERO AVX-512 instructions)
  const AVX2_COMPAT_SYMBOLS = new Set([
    "noble_rfc8439_ct_verify",
    "noble_mlkem1024_ntt",
    "noble_mldsa87_ntt",
    "noble_mlkem1024_fo_select_verify",
    "noble_mldsa87_verify_gate",
    "noble_poly1305_mac",
    "noble_keccak_f1600",
    "noble_sha3_sponge_absorb_pad",
  ]);
  const avx2Kernels = [];
  for (const spec of KERNEL_SPECS) {
    if (!AVX2_COMPAT_SYMBOLS.has(spec.symbol)) continue;
    const leanAbs = path.join(REPO_ROOT, spec.leanPath);
    const bytes = extractLeanChunks(leanAbs, spec.defName);
    const stackBoundBytes = extractLeanStaticStackBound(leanAbs, spec.progName, spec.planName ?? null);
    avx2Kernels.push({
      symbol: spec.symbol,
      nssaPath: spec.nssaPath,
      leanPath: spec.leanPath,
      defName: spec.defName,
      stackBoundBytes,
      bytes,
      artifact_blake3: blake3Hex(bytes),
    });
  }
  // Add Lean-proved pure-AVX2 BLAKE3 (`blake3CompressV1Chunks`, 473 B, 8 B stack, ZERO AVX-512!)
  const b3LeanRel = "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean";
  const b3LeanAbs = path.join(REPO_ROOT, b3LeanRel);
  const b3Avx2Bytes = extractLeanChunks(b3LeanAbs, "blake3CompressV1Chunks");
  assert.equal(b3Avx2Bytes.length, 473, `expected 473 B pure-AVX2 BLAKE3 v1, got ${b3Avx2Bytes.length}`);
  const b3Avx2Stack = extractLeanStaticStackBound(b3LeanAbs, "blake3CompressV1Prog", null);
  avx2Kernels.push({
    symbol: "noble_blake3_compress",
    nssaPath: "kernels/crypto/blake3_compress.nssa",
    leanPath: b3LeanRel,
    defName: "blake3CompressV1Chunks",
    stackBoundBytes: b3Avx2Stack,
    bytes: b3Avx2Bytes,
    artifact_blake3: blake3Hex(b3Avx2Bytes),
  });

  const { elf: avx2Elf, symbolLayout: avx2Layout } = buildElf64SharedObject(avx2Kernels);
  const avx2SoPath = path.join(scratchDir, "libnoble_crypto_avx2.so");
  fs.writeFileSync(avx2SoPath, avx2Elf);
  const avx2MaxStack = Math.max(...avx2Layout.map((s) => s.stackBoundBytes));
  const avx2AbiId = blake3Domain("noble-abi/v1", [
    manifest.contract_id,
    "x86_64-unknown-linux-gnu",
    "sysv_amd64",
    "isa_required:x86_64-avx2",
    `max_stack_bytes:${avx2MaxStack}`,
  ]);

  // 3b. Real AArch64 (`EM_AARCH64 = 183`) & WebAssembly 1.0 (`wasm32`) slices. Their historical
  // proof labels are descriptive; shipping metadata below is AUTHENTICATED_BYTES.
  const arm64LeanRel = "verification/gpu-lower/proofs/Aarch64Blake3ByteProof.lean";
  const arm64LeanAbs = path.join(REPO_ROOT, arm64LeanRel);
  const arm64TextBytes = extractLeanChunks(arm64LeanAbs, "aarch64Blake3Chunks");
  const arm64TextBlake3 = blake3Hex(arm64TextBytes);
  const EXPECTED_AARCH64_BLAKE3_LEN = 448;
  const EXPECTED_AARCH64_BLAKE3_HASH =
    "9f06a7b64cfe4824c1dd3a922216294a4a10c0ced9548c6daf69e78460a5ae9a";
  assert.equal(
    arm64TextBytes.length,
    EXPECTED_AARCH64_BLAKE3_LEN,
    `Aarch64Blake3ByteProof.lean aarch64Blake3Chunks length mismatch: ${arm64TextBytes.length} != ${EXPECTED_AARCH64_BLAKE3_LEN}`,
  );
  assert.equal(
    arm64TextBlake3,
    EXPECTED_AARCH64_BLAKE3_HASH,
    `Aarch64Blake3ByteProof.lean aarch64Blake3Chunks BLAKE3 mismatch: ${arm64TextBlake3} != ${EXPECTED_AARCH64_BLAKE3_HASH}`,
  );
  const { elf: arm64DetElf } = buildElf64SharedObject(
    [
      {
        symbol: "noble_blake3_compress",
        bytes: arm64TextBytes,
        stackBoundBytes: 0,
      },
    ],
    { eMachine: 183 },
  );
  const arm64SoPath = path.join(scratchDir, "libnoble_crypto_arm64.so");
  fs.writeFileSync(arm64SoPath, arm64DetElf);
  const arm64AbiId = blake3Domain("noble-abi/v1", [
    manifest.contract_id,
    "aarch64-unknown-linux-gnu",
    "aapcs64",
    "isa_required:aarch64-neon",
    "max_stack_bytes:0",
  ]);

  const clangExe = resolveExecutable("clang", "NOBLE_CLANG_BIN", [
    "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/clang",
    "/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang",
  ]);
  const lldExe = resolveExecutable("ld.lld", "NOBLE_LLD_BIN", [
    "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/ld.lld",
    "/nix/store/3naz0qnnfax2pdvwlgmjd3j57axrass4-lld-21.1.8/bin/ld.lld",
  ]);

  const freestandingSrcPath = path.join(scratchDir, "noble_blake3_freestanding.c");
  fs.writeFileSync(freestandingSrcPath, FREESTANDING_BLAKE3_C);
  const freestandingEnv = { ...process.env, NIX_HARDENING_ENABLE: "" };

  // Compile wasm32 WebAssembly 1.0 module via clang + `ld.lld -flavor wasm` and live-KAT verify in WebAssembly!
  const wasmObjPath = path.join(scratchDir, "b3_wasm32.o");
  const wasmOutPath = path.join(scratchDir, "libnoble_crypto_wasm32.wasm");
  const wasmCc = spawnSync(
    clangExe,
    [
      "--target=wasm32-unknown-unknown",
      "-ffreestanding",
      "-O2",
      "-c",
      freestandingSrcPath,
      "-o",
      wasmObjPath,
    ],
    { encoding: "utf8", env: freestandingEnv },
  );
  assert.equal(wasmCc.status, 0, `clang wasm32 failed:\n${wasmCc.stdout}\n${wasmCc.stderr}`);

  const wasmLd = spawnSync(
    lldExe,
    [
      "-flavor",
      "wasm",
      "--no-entry",
      "--export=noble_blake3_compress",
      "--export-memory",
      wasmObjPath,
      "-o",
      wasmOutPath,
    ],
    { encoding: "utf8", env: freestandingEnv },
  );
  assert.equal(wasmLd.status, 0, `ld.lld -flavor wasm failed:\n${wasmLd.stdout}\n${wasmLd.stderr}`);

  const wasmBytes = new Uint8Array(fs.readFileSync(wasmOutPath));
  assert.equal(WebAssembly.validate(wasmBytes), true, "compiled wasm32 slice failed WebAssembly.validate");
  {
    const mod = new WebAssembly.Module(wasmBytes);
    const inst = new WebAssembly.Instance(mod);
    const mem = new Uint8Array(inst.exports.memory.buffer);
    const dv = new DataView(mem.buffer);
    const ctxOff = 1024;
    const ioOff = 2048;
    const iv = [
      0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
      0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    for (let i = 0; i < 8; i++) dv.setUint32(ctxOff + i * 4, iv[i], true);
    dv.setUint32(ctxOff + 40, 0, true);
    dv.setUint32(ctxOff + 44, 11, true);
    const rc = inst.exports.noble_blake3_compress(ctxOff, ioOff, 1n, 0n);
    assert.equal(rc, 64n, `wasm32 noble_blake3_compress returned ${rc} != 64`);
    const gotHash = Buffer.from(mem.slice(ioOff + 64, ioOff + 96)).toString("hex");
    assert.equal(
      gotHash,
      "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
      `wasm32 BLAKE3 empty-input KAT mismatch: ${gotHash}`,
    );
    assert.equal(
      inst.exports.noble_blake3_compress(ctxOff, ioOff, 99n, 0n),
      -44n,
      "wasm32 noble_blake3_compress invalid op must return -44",
    );
  }
  const wasmAbiId = blake3Domain("noble-abi/v1", [
    manifest.contract_id,
    "wasm32-unknown-unknown",
    "wasm32_mvp",
    "isa_required:wasm32",
    "max_stack_bytes:0",
  ]);

  // 3c. Pack 4-ISA libnoble_crypto_fat.npkg via `noble-pack fat-pack`
  const fatCfgPath = path.join(scratchDir, "fat-pack-config.json");
  const fatCfg = {
    package_name: "libnoble_crypto_fat.npkg",
    git_commit: gitCommit,
    spec_id: manifest.spec_id,
    contract_id: manifest.contract_id,
    slices: [
      {
        isa_profile: "x86_64-avx512vl",
        abi_id: manifest.abi_id,
        artifact_path: path.basename(soPath),
        stack_bound_bytes: manifest.max_stack_bound_bytes,
        verification_tier: AUTHENTICATED_BYTES_TIER,
        symbols: manifest.symbols.map((s) => ({
          name: s.name,
          exec_offset: s.vaddr - manifest.text_vaddr,
          size_bytes: s.size_bytes,
          stack_bound_bytes: s.stack_bound_bytes,
          isa_required: "x86_64-avx512vl",
          artifact_blake3: s.artifact_blake3,
          nssa_source: s.nssa_source,
          lean_proof: s.lean_proof,
          lean_def: s.lean_def,
        })),
      },
      {
        isa_profile: "x86_64-avx2",
        abi_id: avx2AbiId,
        artifact_path: path.basename(avx2SoPath),
        stack_bound_bytes: avx2MaxStack,
        verification_tier: AUTHENTICATED_BYTES_TIER,
        symbols: avx2Layout.map((s) => ({
          name: s.symbol,
          exec_offset: s.textOffset,
          size_bytes: s.bytes.length,
          stack_bound_bytes: s.stackBoundBytes,
          isa_required: "x86_64-avx2",
          artifact_blake3: s.artifact_blake3,
          nssa_source: s.nssaPath,
          lean_proof: s.leanPath,
          lean_def: s.defName,
        })),
      },
      {
        isa_profile: "aarch64-neon",
        abi_id: arm64AbiId,
        artifact_path: path.basename(arm64SoPath),
        stack_bound_bytes: 0,
        verification_tier: AUTHENTICATED_BYTES_TIER,
        symbols: [
          {
            name: "noble_blake3_compress",
            exec_offset: 0,
            size_bytes: arm64TextBytes.length,
            stack_bound_bytes: 0,
            isa_required: "aarch64-neon",
            artifact_blake3: arm64TextBlake3,
            nssa_source: "kernels/crypto/blake3_compress.nssa",
            lean_proof: arm64LeanRel,
            lean_def: "aarch64Blake3Chunks",
          },
        ],
      },
      {
        isa_profile: "wasm32",
        abi_id: wasmAbiId,
        artifact_path: path.basename(wasmOutPath),
        stack_bound_bytes: 0,
        verification_tier: AUTHENTICATED_BYTES_TIER,
        symbols: [
          {
            name: "noble_blake3_compress",
            exec_offset: 0,
            size_bytes: wasmBytes.length,
            stack_bound_bytes: 0,
            isa_required: "wasm32",
            artifact_blake3: blake3Hex(wasmBytes),
            nssa_source: "kernels/crypto/blake3_compress.nssa",
          },
        ],
      },
    ],
  };
  fs.writeFileSync(fatCfgPath, JSON.stringify(fatCfg, null, 2) + "\n");

  const fatNpkgOutPath = path.join(libDir, "libnoble_crypto_fat.npkg");
  const runFatPack = (extraArgs) => {
    const run = spawnSync(
      packBin,
      ["fat-pack", "--config", fatCfgPath, ...extraArgs, "--output", fatNpkgOutPath],
      { encoding: "utf8" },
    );
    assert.equal(run.status, 0, `noble-pack fat-pack failed:\n${run.stdout}\n${run.stderr}`);
    return JSON.parse(run.stdout);
  };

  // Sign the whole fat container (leaf 4). A `noble-lms-npkg-envelope/v1` signs every section
  // digest, so pack once without an approval to learn them, then pack again with the envelope:
  // the approval section is all the second pack adds, and every signed digest must come out equal.
  runFatPack([]);
  const fatSigningInputs = npkgSigningInputsFromHeader(new Uint8Array(fs.readFileSync(fatNpkgOutPath)));
  assert.equal(fatSigningInputs.is_fat_multi_isa, true);
  const fatEnv = signNpkgEnvelope(signer, 4, fatSigningInputs);
  const fatEnvPath = path.join(scratchDir, "fat-lms-envelope.json");
  fs.writeFileSync(fatEnvPath, JSON.stringify(fatEnv, null, 2) + "\n");

  const fatPackInfo = runFatPack(["--approval", fatEnvPath]);
  assert.equal(fatPackInfo.is_fat_multi_isa, true);
  assert.equal(fatPackInfo.slice_count, 4);
  assert.equal(fatPackInfo.spec_id, manifest.spec_id);
  const fatNpkgBytes = new Uint8Array(fs.readFileSync(fatNpkgOutPath));
  const fatNpkgBlake3 = blake3Hex(fatNpkgBytes);
  assert.equal(fatPackInfo.npkg_blake3, fatNpkgBlake3);
  assert.deepEqual(
    npkgSigningInputsFromHeader(fatNpkgBytes),
    fatSigningInputs,
    "fat .npkg section digests changed when its LMS approval was attached",
  );
  const fatFlags = new DataView(fatNpkgBytes.buffer, fatNpkgBytes.byteOffset).getUint32(12, true);
  assert.ok((fatFlags & (1 << 2)) !== 0, "fat .npkg is missing its LMS approval section");

  // Self-verify `noble-pack inspect-isa` across all 4 ISA profiles + host detection
  for (const profile of ["x86_64-avx512vl", "x86_64-avx2", "aarch64-neon", "wasm32"]) {
    const insp = spawnSync(
      packBin,
      ["inspect-isa", fatNpkgOutPath, "--host-isa", profile],
      { encoding: "utf8" },
    );
    assert.equal(insp.status, 0, `inspect-isa --host-isa ${profile} failed:\n${insp.stderr}`);
    const parsed = JSON.parse(insp.stdout);
    assert.equal(parsed.is_fat_multi_isa, true);
    assert.equal(parsed.selected_isa_profile, profile);
    assert.equal(parsed.spec_id, manifest.spec_id);
    assert.equal(parsed.slices.length, 4);
    assert.equal(parsed.evidence_depth, "CONTAINER_INTEGRITY_ONLY");
    const selected = parsed.selected_slice;
    const expected = fatCfg.slices.find((s) => s.isa_profile === profile);
    assert.equal(selected.isa_profile, profile);
    assert.equal(selected.abi_id, expected.abi_id);
    assert.equal(selected.declared_verification_tier, AUTHENTICATED_BYTES_TIER);
    assert.equal(selected.symbols.length, expected.symbols.length);
    for (const sym of expected.symbols) {
      const actual = selected.symbols.find((s) => s.name === sym.name);
      assert.equal(actual.exec_offset, sym.exec_offset);
      assert.equal(actual.size_bytes, sym.size_bytes);
      assert.equal(actual.text_blake3, sym.artifact_blake3);
    }
    if (profile !== "wasm32") {
      const coverage = selected.span_coverage;
      assert.equal(coverage.unverified_bytes, 0);
      assert.equal(coverage.exec_text_bytes, selected.size_bytes);
      assert.equal(coverage.symbol_bytes + coverage.padding_bytes, coverage.exec_text_bytes);
    }
    if (profile === "aarch64-neon") {
      assert.equal(parsed.selected_slice.size_bytes, EXPECTED_AARCH64_BLAKE3_LEN);
      assert.equal(parsed.selected_slice.stack_bound_bytes, 0);
      assert.equal(parsed.selected_slice.exec_blake3, EXPECTED_AARCH64_BLAKE3_HASH);
    }
  }
  const hostInsp = spawnSync(packBin, ["inspect-isa", fatNpkgOutPath, "--detect-host"], {
    encoding: "utf8",
  });
  assert.equal(hostInsp.status, 0, `inspect-isa --detect-host failed:\n${hostInsp.stderr}`);
  const hostInspJson = JSON.parse(hostInsp.stdout);

  console.log(
    JSON.stringify(
      {
        evidence_tier: cryptoEvidence ? "STATEMENT_CHECKED" : AUTHENTICATED_BYTES_TIER,
        semantic_admission: false,
        crypto_npkg: {
          file: "lib/libnoble_crypto.npkg",
          size_bytes: packedCrypto.npkgBytes.length,
          blake3: packedCrypto.npkgBlake3,
          text_len_bytes: manifest.text_len_bytes,
          uncovered_rx_bytes: manifest.uncovered_rx_bytes,
          max_stack_bound_bytes: manifest.max_stack_bound_bytes,
          exported_symbol_count: cryptoVerdict.exported_symbol_count,
          witness: cryptoWitness,
          verification_tier: manifest.verification_tier,
          abi_id: manifest.abi_id,
          contract_id: manifest.contract_id,
          spec_pins: "pins/spec-pins.json",
        },
        parse_npkg: {
          file: "lib/libnoble_parse.npkg",
          size_bytes: packedParse.npkgBytes.length,
          blake3: packedParse.npkgBlake3,
          text_len_bytes: parseManifest.text_len_bytes,
          uncovered_rx_bytes: parseManifest.uncovered_rx_bytes,
          max_stack_bound_bytes: parseManifest.max_stack_bound_bytes,
          exported_symbol_count: parseVerdict.exported_symbol_count,
          verification_tier: parseManifest.verification_tier,
          evidence_scope: parseManifest.evidence_scope,
          symbols: parseManifest.symbols.map((s) => ({
            name: s.name,
            size_bytes: s.size_bytes,
            stack_bound_bytes: s.stack_bound_bytes,
            isa_required: s.isa_required,
            verification_tier: s.verification_tier,
            evidence_scope: s.evidence_scope,
          })),
          abi_id: parseManifest.abi_id,
          contract_id: parseManifest.contract_id,
          spec_pins: "pins/parse-spec-pins.json",
        },
        crypto_fat_npkg: {
          file: "lib/libnoble_crypto_fat.npkg",
          size_bytes: fatNpkgBytes.length,
          blake3: fatNpkgBlake3,
          spec_id: fatPackInfo.spec_id,
          contract_id: fatPackInfo.contract_id,
          slice_count: fatPackInfo.slice_count,
          isa_profiles: fatPackInfo.isa_profiles,
          symbol_count: fatPackInfo.symbol_count,
          host_detected_isa: hostInspJson.selected_isa_profile,
          verification_tier_by_slice: Object.fromEntries(
            fatCfg.slices.map((s) => [s.isa_profile, s.verification_tier]),
          ),
          lms_approval_schema: fatEnv.schema,
          lms_leaf_index_q: fatEnv.lms_leaf_index_q,
        },
        dev_ci_pubkey: "pins/dev-ci-lms-pubkey.json",
      },
      null,
      2,
    ),
  );
} finally {
  fs.rmSync(scratchDir, { recursive: true, force: true });
}
