#!/usr/bin/env bun
/**
 * Comment-aware extractor for the verbatim Lean-proved x86-64 machine bytes
 * (`smpSpscChunks`) in `verification/gpu-lower/proofs/NobleSmpTsoSpscE2E.lean`.
 *
 * Strips nested Lean block comments (`/- ... -/`) and line comments (`-- ...`)
 * before parsing `def smpSpscChunks : List (List UInt8) := [ ... ]`, so
 * commented-out byte arrays can never spoof extraction.
 */
import fs from "node:fs";
import path from "node:path";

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

function extractChunks(cleanedSrc, defName) {
  const re = new RegExp(
    `def\\s+${defName}\\s*:\\s*List\\s*\\(\\s*List\\s+UInt8\\s*\\)\\s*:=\\s*\\[`,
    "m",
  );
  const m = re.exec(cleanedSrc);
  if (!m) {
    throw new Error(`Could not locate \`def ${defName} : List (List UInt8) :=\``);
  }
  let pos = m.index + m[0].length - 1; // at outer '['
  let depth = 0;
  let end = -1;
  for (let i = pos; i < cleanedSrc.length; i++) {
    if (cleanedSrc[i] === "[") depth++;
    else if (cleanedSrc[i] === "]") {
      depth--;
      if (depth === 0) {
        end = i;
        break;
      }
    }
  }
  if (end < 0) {
    throw new Error(`Unbalanced brackets in \`${defName}\``);
  }
  const inner = cleanedSrc.slice(pos + 1, end);
  const chunkMatches = inner.match(/\[[^\]]*\]/g);
  if (!chunkMatches || chunkMatches.length === 0) {
    throw new Error(`No byte chunks found inside \`${defName}\``);
  }
  const bytes = [];
  for (const chunk of chunkMatches) {
    const tokens = chunk
      .slice(1, -1)
      .split(",")
      .map((s) => s.trim())
      .filter((s) => s.length > 0);
    for (const tok of tokens) {
      if (!/^0x[0-9a-fA-F]{1,2}$/.test(tok) && !/^[0-9]+$/.test(tok)) {
        throw new Error(`Invalid byte literal \`${tok}\` in \`${defName}\``);
      }
      const val = Number(tok);
      if (!Number.isInteger(val) || val < 0 || val > 255) {
        throw new Error(`Byte literal out of range: ${tok}`);
      }
      bytes.push(val);
    }
  }
  return Uint8Array.from(bytes);
}

const args = process.argv.slice(2);
if (args.length < 2) {
  console.error("Usage: extract_bytes.mjs <NobleSmpTsoSpscE2E.lean> <out_header.h>");
  process.exit(2);
}

const leanPath = path.resolve(args[0]);
const outHeader = path.resolve(args[1]);
const src = fs.readFileSync(leanPath, "utf8");
const cleaned = stripLeanComments(src);
const bytes = extractChunks(cleaned, "smpSpscChunks");

const lines = [];
lines.push("/* Auto-generated verbatim from verification/gpu-lower/proofs/NobleSmpTsoSpscE2E.lean */");
lines.push("#ifndef NOBLE_SMP_SPSC_BYTES_H");
lines.push("#define NOBLE_SMP_SPSC_BYTES_H");
lines.push("#include <stddef.h>");
lines.push("#include <stdint.h>");
lines.push(`#define SMP_SPSC_CODE_LEN ${bytes.length}u`);
lines.push("static const uint8_t SMP_SPSC_CODE_BYTES[SMP_SPSC_CODE_LEN] = {");
for (let i = 0; i < bytes.length; i += 16) {
  const row = Array.from(bytes.slice(i, i + 16))
    .map((b) => `0x${b.toString(16).padStart(2, "0")}u`)
    .join(", ");
  lines.push(`  ${row}${i + 16 < bytes.length ? "," : ""}`);
}
lines.push("};");
lines.push("#endif");

fs.writeFileSync(outHeader, lines.join("\n") + "\n", "utf8");
console.log(
  JSON.stringify({
    extracted_from: path.basename(leanPath),
    symbol: "NobleSmpTsoSpscE2E.smpSpscChunks",
    byte_len: bytes.length,
    out_header: outHeader,
  }),
);
