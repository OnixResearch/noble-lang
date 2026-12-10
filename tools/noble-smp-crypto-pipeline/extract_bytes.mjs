#!/usr/bin/env bun
/**
 * Comment-aware verbatim x86-64 machine-byte extractor for Wave 15 Verified
 * Multi-Core Share-Nothing Crypto Worker Pipeline.
 *
 * Extracts all 6 verbatim Lean 4.35 triple-kernel proved x86-64 kernels directly
 * from `verification/gpu-lower/proofs/*.lean` (stripping nested block comments
 * and line comments, validating every single `^0x[0-9a-fA-F]{1,2}$` literal,
 * and parsing exact Lean-proved static stack bounds):
 *   1. smp_tso_spsc_handoff      (NobleSmpTsoSpscE2E.lean :: smpSpscChunks, 1,002 B, 264 B stack)
 *   2. rfc8439_ct_verify         (NobleCryptoRegAllocByteProof.lean :: aeadCtVerifyRegAllocChunks, 167 B, 16 B stack)
 *   3. chacha20_block            (NobleChaCha20SimdByteProof.lean :: chacha20SimdChunks, 534 B, 72 B stack)
 *   4. poly1305_mac              (NobleCryptoRegAllocByteProof.lean :: poly1305RegAllocChunks, 3,198 B, 256 B stack)
 *   5. keccak_f1600              (NobleSha3KeccakFastByteProof.lean :: keccakF1600FastChunks, 2,232 B, 56 B stack)
 *   6. smp_crypto_pipeline_gate  (NobleSmpCryptoPipelineE2E.lean :: smpCryptoGateChunks, 1,540 B, 392 B stack)
 */
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, "..", "..");

const KERNELS = [
  {
    macroPrefix: "SMP_SPSC",
    name: "smp_tso_spsc_handoff",
    leanPath: "verification/gpu-lower/proofs/NobleSmpTsoSpscE2E.lean",
    defName: "smpSpscChunks",
    progName: "smpSpscProg",
    planName: null,
  },
  {
    macroPrefix: "RFC8439_CT_VERIFY",
    name: "rfc8439_ct_verify",
    leanPath: "verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean",
    defName: "aeadCtVerifyRegAllocChunks",
    progName: "aeadCtVerifyProg",
    planName: "aeadCtVerifyRegAllocPlan",
  },
  {
    macroPrefix: "CHACHA20_BLOCK",
    name: "chacha20_block",
    leanPath: "verification/gpu-lower/proofs/NobleChaCha20SimdByteProof.lean",
    defName: "chacha20SimdChunks",
    progName: "chacha20SimdProg",
    planName: null,
  },
  {
    macroPrefix: "POLY1305_MAC",
    name: "poly1305_mac",
    leanPath: "verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean",
    defName: "poly1305RegAllocChunks",
    progName: "poly1305Prog",
    planName: "poly1305RegAllocPlan",
  },
  {
    macroPrefix: "KECCAK_F1600",
    name: "keccak_f1600",
    leanPath: "verification/gpu-lower/proofs/NobleSha3KeccakFastByteProof.lean",
    defName: "keccakF1600FastChunks",
    progName: "keccakF1600FastStaticStackBound",
    planName: null,
  },
  {
    macroPrefix: "SMP_CRYPTO_GATE",
    name: "smp_crypto_pipeline_gate",
    leanPath: "verification/gpu-lower/proofs/NobleSmpCryptoPipelineE2E.lean",
    defName: "smpCryptoGateChunks",
    progName: "smpCryptoGateProg",
    planName: null,
  },
];

function stripLeanComments(src) {
  let out = "";
  let i = 0;
  let blockDepth = 0;
  let inString = false;
  while (i < src.length) {
    const ch = src[i];
    const next = i + 1 < src.length ? src[i + 1] : "";
    if (blockDepth > 0) {
      if (ch === "/" && next === "-") {
        blockDepth++;
        i += 2;
      } else if (ch === "-" && next === "/") {
        blockDepth--;
        i += 2;
      } else {
        i++;
      }
      continue;
    }
    if (inString) {
      out += ch;
      if (ch === "\\" && next !== "") {
        out += next;
        i += 2;
      } else {
        if (ch === '"') inString = false;
        i++;
      }
      continue;
    }
    if (ch === '"') {
      inString = true;
      out += ch;
      i++;
      continue;
    }
    if (ch === "/" && next === "-") {
      blockDepth = 1;
      i += 2;
      continue;
    }
    if (ch === "-" && next === "-") {
      while (i < src.length && src[i] !== "\n") i++;
      continue;
    }
    out += ch;
    i++;
  }
  if (blockDepth !== 0) {
    throw new Error("Unterminated Lean block comment in source");
  }
  return out;
}

function extractLeanChunks(cleanSrc, defName, sourceLabel) {
  const marker = `def ${defName} : List (List UInt8) :=`;
  const start = cleanSrc.indexOf(marker);
  if (start === -1) {
    throw new Error(`Could not find '${marker}' in ${sourceLabel}`);
  }
  if (cleanSrc.indexOf(marker, start + marker.length) !== -1) {
    throw new Error(`Duplicate definition '${marker}' in ${sourceLabel}`);
  }
  const rest = cleanSrc.slice(start + marker.length).trimStart();
  const openCh = rest[0];
  const closeCh = openCh === "(" ? ")" : openCh === "[" ? "]" : null;
  if (!closeCh) {
    throw new Error(`Expected '(' or '[' for '${defName}' in ${sourceLabel}, got '${openCh}'`);
  }

  let depth = 0;
  let endIdx = -1;
  for (let i = 0; i < rest.length; i++) {
    const ch = rest[i];
    if (ch === openCh) depth++;
    else if (ch === closeCh) {
      depth--;
      if (depth === 0) {
        endIdx = i;
        break;
      }
    }
  }
  if (endIdx === -1) {
    throw new Error(`Unclosed list for '${defName}' in ${sourceLabel}`);
  }

  const expr = rest.slice(0, endIdx + 1).trim();
  const segments =
    openCh === "("
      ? expr
          .slice(1, -1)
          .split("++")
          .map((s) => s.trim())
      : [expr];

  const outBytes = [];
  let chunkCount = 0;
  for (const seg of segments) {
    if (!seg.startsWith("[") || !seg.endsWith("]")) {
      throw new Error(`Malformed outer list segment in '${defName}' (${sourceLabel})`);
    }
    const inner = seg.slice(1, -1).trim();
    let pos = 0;
    while (pos < inner.length) {
      while (pos < inner.length && /[\s,]/.test(inner[pos])) pos++;
      if (pos >= inner.length) break;
      if (inner[pos] !== "[") {
        throw new Error(`Expected inner chunk '[' at offset ${pos} in '${defName}' (${sourceLabel})`);
      }
      const close = inner.indexOf("]", pos + 1);
      if (close === -1) {
        throw new Error(`Unclosed inner chunk '[' at offset ${pos} in '${defName}' (${sourceLabel})`);
      }
      const chunkBody = inner.slice(pos + 1, close).trim();
      if (chunkBody.includes("[")) {
        throw new Error(`Unexpected nested '[' inside chunk ${chunkCount} of '${defName}'`);
      }
      if (chunkBody.length > 0) {
        for (const rawTok of chunkBody.split(",")) {
          const tok = rawTok.trim();
          if (!/^0x[0-9a-fA-F]{1,2}$/.test(tok)) {
            throw new Error(
              `Malformed UInt8 hex literal '${tok}' in '${defName}' chunk ${chunkCount} (${sourceLabel})`,
            );
          }
          const val = Number.parseInt(tok, 16);
          if (val < 0 || val > 0xff) {
            throw new Error(`Out-of-range UInt8 literal '${tok}' in '${defName}'`);
          }
          outBytes.push(val);
        }
      }
      chunkCount++;
      pos = close + 1;
    }
  }
  if (chunkCount === 0 || outBytes.length === 0) {
    throw new Error(`Zero bytes extracted for '${defName}' in ${sourceLabel}`);
  }
  return Uint8Array.from(outBytes);
}

function extractStaticStackBound(cleanSrc, progName, planName, sourceLabel) {
  let matches;
  let label;
  if (planName) {
    const re = new RegExp(
      `raStaticStackBound\\s+${planName}\\s+${progName}\\s+\\[\\]\\s*=\\s*(\\d+)\\s*:=\\s*rfl`,
      "g",
    );
    matches = [...cleanSrc.matchAll(re)];
    label = `raStaticStackBound ${planName} ${progName} [] = N := rfl`;
  } else {
    const swRe = new RegExp(`swStaticStackBound\\s+${progName}\\s+\\[\\]\\s*=\\s*(\\d+)\\s*:=\\s*rfl`, "g");
    const swMatches = [...cleanSrc.matchAll(swRe)];
    if (swMatches.length > 0) {
      matches = swMatches;
      label = `swStaticStackBound ${progName} [] = N := rfl`;
    } else {
      const defRe = new RegExp(`\\bdef\\s+${progName}\\s*:\\s*Nat\\s*:=\\s*(\\d+)\\b`, "g");
      matches = [...cleanSrc.matchAll(defRe)];
      label = `def ${progName} : Nat := N`;
    }
  }
  if (matches.length !== 1) {
    throw new Error(
      `Expected exactly 1 '${label}' in ${sourceLabel}, found ${matches.length}`,
    );
  }
  const bound = Number.parseInt(matches[0][1], 10);
  if (!Number.isSafeInteger(bound) || bound <= 0) {
    throw new Error(`Invalid static stack bound '${matches[0][1]}' for '${progName}'`);
  }
  return bound;
}

const args = process.argv.slice(2);
if (args.length < 1) {
  console.error("Usage: extract_bytes.mjs <out_header.h> [--repo-root <DIR>]");
  process.exit(2);
}

const outHeader = path.resolve(args[0]);
let repoRoot = REPO_ROOT;
for (let i = 1; i < args.length; i++) {
  if (args[i] === "--repo-root" && i + 1 < args.length) {
    repoRoot = path.resolve(args[++i]);
  }
}

const lines = [];
lines.push("/* Auto-generated verbatim from Noble Lean 4.35 triple-kernel proofs. */");
lines.push("#ifndef NOBLE_SMP_CRYPTO_PIPELINE_BYTES_H");
lines.push("#define NOBLE_SMP_CRYPTO_PIPELINE_BYTES_H");
lines.push("#include <stddef.h>");
lines.push("#include <stdint.h>");
lines.push("");

const summary = [];
let totalBytes = 0;

for (const k of KERNELS) {
  const absPath = path.join(repoRoot, k.leanPath);
  const cleanSrc = stripLeanComments(fs.readFileSync(absPath, "utf8"));
  const bytes = extractLeanChunks(cleanSrc, k.defName, k.leanPath);
  const stackBound = extractStaticStackBound(cleanSrc, k.progName, k.planName ?? null, k.leanPath);
  totalBytes += bytes.length;

  lines.push(`/* ${k.name} (${k.leanPath} :: ${k.defName}, ${bytes.length} B, stack ${stackBound} B) */`);
  lines.push(`#define ${k.macroPrefix}_CODE_LEN ${bytes.length}u`);
  lines.push(`#define ${k.macroPrefix}_STACK_BOUND ${stackBound}u`);
  lines.push(`static const uint8_t ${k.macroPrefix}_CODE_BYTES[${k.macroPrefix}_CODE_LEN] = {`);
  for (let i = 0; i < bytes.length; i += 16) {
    const row = Array.from(bytes.slice(i, i + 16))
      .map((b) => `0x${b.toString(16).padStart(2, "0")}u`)
      .join(", ");
    lines.push(`  ${row}${i + 16 < bytes.length ? "," : ""}`);
  }
  lines.push("};");
  lines.push("");

  summary.push({
    name: k.name,
    lean_module: path.basename(k.leanPath),
    def_name: k.defName,
    byte_len: bytes.length,
    stack_bound_bytes: stackBound,
  });
}

lines.push("#endif /* NOBLE_SMP_CRYPTO_PIPELINE_BYTES_H */");
fs.mkdirSync(path.dirname(outHeader), { recursive: true });
fs.writeFileSync(outHeader, lines.join("\n") + "\n", "utf8");

console.log(
  JSON.stringify(
    {
      schema: "noble-smp-crypto-pipeline-extract/v1",
      kernel_count: summary.length,
      total_proved_code_bytes: totalBytes,
      out_header: outHeader,
      kernels: summary,
    },
    null,
    2,
  ),
);
