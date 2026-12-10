#!/usr/bin/env bun
/**
 * Shared helpers & candidate/baseline descriptors for Noble's RSI Factory
 * (`tools/noble-rsi-factory/`, strictly outside Noble's TCB).
 *
 * Reuses:
 *  - `tools/noble-crypto-so/build-so.mjs` (Lean byte extraction, ELF64 builder, `noble-pack`)
 *  - `tools/noble-crypto-so/iroh-bundle-hotswap.mjs` (SP 800-208 LMS signer & witness-check locator)
 *  - `tools/noble-spec-dossier/dossier.mjs` (`verifyDossier`, `preconditionImplies`, `checkSubsumption`)
 */

import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

import {
  blake3Hex,
  buildElf64SharedObject,
  extractLeanChunks,
  extractLeanStaticStackBound,
  findNoblePackBin,
  packLibNobleCryptoNpkg,
} from "../noble-crypto-so/build-so.mjs";
import {
  findClangBin,
  findWitnessCheckBin,
  loadWitnessSelfDisclosure,
  signBoundaryPackageEnvelope,
  signSymbolReceiptBundle,
  TestLmsSigner,
} from "../noble-crypto-so/iroh-bundle-hotswap.mjs";
import {
  blake3Domain,
  checkSubsumption,
  preconditionImplies,
  verifyDossier,
} from "../noble-spec-dossier/dossier.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
export const REPO_ROOT = path.resolve(__dirname, "..", "..");
export const FACTORY_DIR = __dirname;
export const RFC8439_V2_DOSSIER_REL =
  "tools/noble-spec-dossier/dossiers/rfc8439-chacha20-poly1305.v2.json";

export {
  blake3Domain,
  blake3Hex,
  buildElf64SharedObject,
  checkSubsumption,
  extractLeanChunks,
  extractLeanStaticStackBound,
  findClangBin,
  findNoblePackBin,
  findWitnessCheckBin,
  loadWitnessSelfDisclosure,
  packLibNobleCryptoNpkg,
  preconditionImplies,
  signBoundaryPackageEnvelope,
  signSymbolReceiptBundle,
  TestLmsSigner,
  verifyDossier,
};

/**
 * Canonical Poly1305 baseline & candidate descriptors backed directly by
 * Lean 4.35 proofs on disk (zero fabricated byte arrays).
 */
export const POLY1305_KERNEL_PROFILES = Object.freeze({
  wave15_poly1305_mac: {
    id: "wave15_poly1305_mac",
    label: "Wave 15 noble_poly1305_mac (radix-2^26 StoreWorld regalloc)",
    symbol: "noble_poly1305_mac",
    nssaPath: "kernels/crypto/poly1305_mac.nssa",
    leanPath: "verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean",
    defName: "poly1305RegAllocChunks",
    progName: "poly1305Prog",
    planName: "poly1305RegAllocPlan",
    isaRequired: "x86_64",
    dossierRel: RFC8439_V2_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 1024 },
      max_input_bytes: 1024,
      required_alignment_bytes: 1,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_in_1_2_else_neg44", "len_le_1024_else_neg1"],
    },
    capabilities: ["crypto.rfc8439.poly1305"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
  wave16_poly1305_fast: {
    id: "wave16_poly1305_fast",
    label: "Wave 16 noble_poly1305_fast (radix-2^64 mul/add/adc, 454 B, 72 B stack)",
    symbol: "noble_poly1305_mac",
    nssaPath: "kernels/crypto/poly1305_mac.nssa",
    leanPath: "verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean",
    defName: "poly1305FastChunks",
    progName: "poly1305FastProg",
    planName: null,
    isaRequired: "x86_64",
    dossierRel: RFC8439_V2_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 1024 },
      max_input_bytes: 1024,
      required_alignment_bytes: 1,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_in_1_2_else_neg44", "len_le_1024_else_neg1"],
    },
    capabilities: ["crypto.rfc8439.poly1305"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
  neg_1bit_bug: {
    id: "neg_1bit_bug",
    label: "Negative Control 1: 1-bit flip in poly1305FastChunks[0x083] (adc r10,1 -> 0)",
    symbol: "noble_poly1305_mac",
    nssaPath: "kernels/crypto/poly1305_mac.nssa",
    leanPath: "verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean",
    defName: "poly1305FastChunks",
    progName: "poly1305FastProg",
    planName: null,
    isaRequired: "x86_64",
    dossierRel: RFC8439_V2_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 1024 },
      max_input_bytes: 1024,
      required_alignment_bytes: 1,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_in_1_2_else_neg44", "len_le_1024_else_neg1"],
    },
    capabilities: ["crypto.rfc8439.poly1305"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: { kind: "flip_bit", offset: 0x83, xor_mask: 0x01 },
  },
  neg_stronger_precond_64b: {
    id: "neg_stronger_precond_64b",
    label: "Negative Control 2: Candidate strengthening required_alignment_bytes 1 -> 64",
    symbol: "noble_poly1305_mac",
    nssaPath: "kernels/crypto/poly1305_mac.nssa",
    leanPath: "verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean",
    defName: "poly1305FastChunks",
    progName: "poly1305FastProg",
    planName: null,
    isaRequired: "x86_64",
    dossierRel: RFC8439_V2_DOSSIER_REL,
    preconditions: {
      min_buffer_bytes: { ctx: 128, io: 1024 },
      max_input_bytes: 1024,
      required_alignment_bytes: 64,
      required_isa: ["x86_64"],
      disjoint_buffers: true,
      custom_predicates: ["op_in_1_2_else_neg44", "len_le_1024_else_neg1"],
    },
    capabilities: ["crypto.rfc8439.poly1305"],
    allowed_clobbers: ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    mutation: null,
  },
});

export function getProfile(profileId) {
  const p = POLY1305_KERNEL_PROFILES[profileId];
  if (!p) {
    throw new Error(
      `Unknown RSI profile '${profileId}'; expected one of: ${Object.keys(POLY1305_KERNEL_PROFILES).join(", ")}`,
    );
  }
  return p;
}

export function materializeProfile(profileId) {
  const profile = getProfile(profileId);
  const leanAbs = path.join(REPO_ROOT, profile.leanPath);
  const rawBytes = extractLeanChunks(leanAbs, profile.defName);
  const bytes = Buffer.from(rawBytes);
  if (profile.mutation?.kind === "flip_bit") {
    const { offset, xor_mask } = profile.mutation;
    if (offset < 0 || offset >= bytes.length) {
      throw new Error(`Invalid flip_bit offset ${offset} for ${profileId} (len=${bytes.length})`);
    }
    bytes[offset] ^= xor_mask;
  }
  const stackBoundBytes = extractLeanStaticStackBound(
    leanAbs,
    profile.progName,
    profile.planName ?? null,
  );
  const nssaBytes = fs.readFileSync(path.join(REPO_ROOT, profile.nssaPath));
  return {
    ...profile,
    bytes,
    sizeBytes: bytes.length,
    stackBoundBytes,
    artifactBlake3: blake3Hex(bytes),
    nssaBlake3: blake3Hex(nssaBytes),
  };
}

export function ensureZen5ScreenBin(outRoot) {
  const binDir = path.join(outRoot, "bin");
  fs.mkdirSync(binDir, { recursive: true });
  const binPath = path.join(binDir, "zen5_rsi_screen");
  const srcPath = path.join(FACTORY_DIR, "zen5_rsi_screen.c");
  const needBuild =
    !fs.existsSync(binPath) ||
    fs.statSync(srcPath).mtimeMs > fs.statSync(binPath).mtimeMs;
  if (needBuild) {
    const clang = findClangBin();
    const res = spawnSync(
      clang,
      ["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", srcPath, "-o", binPath],
      { encoding: "utf8" },
    );
    if (res.status !== 0) {
      throw new Error(`Failed compiling zen5_rsi_screen.c:\n${res.stdout}\n${res.stderr}`);
    }
  }
  return binPath;
}

export function findSqlite3Bin() {
  if (process.env.SQLITE3_BIN && fs.existsSync(process.env.SQLITE3_BIN)) {
    return process.env.SQLITE3_BIN;
  }
  const which = spawnSync("which", ["sqlite3"], { encoding: "utf8" });
  if (which.status === 0 && which.stdout.trim()) {
    return which.stdout.trim();
  }
  const nixCandidates = [
    "/nix/store/24gq3bi2yzf7g386p5j32mn78hhanf49-sqlite-3.53.3-bin/bin/sqlite3",
    "/nix/store/iy2zkfn4l0w24xabv6ryi0vh7bpjvqm6-sqlite-3.53.3-bin/bin/sqlite3",
    "/run/current-system/sw/bin/sqlite3",
  ];
  for (const c of nixCandidates) {
    if (fs.existsSync(c)) return c;
  }
  return null;
}

export function currentGitCommit() {
  const res = spawnSync("git", ["rev-parse", "HEAD"], { cwd: REPO_ROOT, encoding: "utf8" });
  return res.status === 0 ? res.stdout.trim() : "unknown";
}

export function makeDeterministicFactorySigner() {
  const treeI = Uint8Array.from({ length: 16 }, (_, i) => (0x31 + i) & 0xff);
  const seed = Uint8Array.from({ length: 32 }, (_, i) => (0x77 + i * 3) & 0xff);
  return new TestLmsSigner(treeI, seed);
}

export function parseCliArgs(argv) {
  const out = {};
  for (let i = 0; i < argv.length; i++) {
    const tok = argv[i];
    if (tok.startsWith("--")) {
      const key = tok.slice(2);
      const next = argv[i + 1];
      if (next !== undefined && !next.startsWith("--")) {
        out[key] = next;
        i++;
      } else {
        out[key] = true;
      }
    }
  }
  return out;
}

export function toRepoRelativeOrBasename(absPath) {
  const rel = path.relative(REPO_ROOT, absPath);
  if (rel && !rel.startsWith("..") && !path.isAbsolute(rel)) {
    return rel.replace(/\\/g, "/");
  }
  return path.basename(absPath);
}
