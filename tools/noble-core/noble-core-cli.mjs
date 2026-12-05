#!/usr/bin/env bun
/**
 * Noble Core First-Class Dual-Target Verified Systems Compiler CLI
 * (`tools/noble-core/noble-core-cli.mjs`)
 *
 * One-command dual-target compiler & importable ES module:
 *   High-level `.ncore` (with cross-module `import @callee from "...";` & `call_sw @callee(...)`)
 *     -> Canonical deterministic `StoreWorld` `.nssa` (with `#<raw_text_blake3>` callee bindings)
 *     -> Target 1 (`T1_NATIVE_BYTES`): Pure `x86_64` ELF64 `.so` via `noble-lower compile-store-world`
 *        (0 Clang/LLVM) + optional dual-kernel PCC proof via `noble-pcc verify-store-world-pcc --independent-kernel`
 *        (Lean 4.35 `0 sorryAx` + `nanoda_bin` strict 8 MiB stack + `leanchecker-paranoid --fresh`)
 *     -> Target 2 (`T2_PORTABLE_BYTECODE`): Spec-valid `wasm32` binary via
 *        `tools/noble-wasm-unikernel/pure-os-wasm-peer.mjs` (0 C / 0 Clang / 0 `wasm-ld`, `WebAssembly.validate == true`)
 *
 * Zero external npm dependencies. Runs directly under Bun 1.3.10.
 */

import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import {
  compileNobleCoreToStoreWorld,
  NobleCoreStoreWorldError,
  blake3Hex,
  domainBlake3Hex,
} from "./noble-core-storeworld.mjs";
import { compileStoreWorldBundleToWasm } from "../noble-wasm-unikernel/pure-os-wasm-peer.mjs";

export { blake3Hex, domainBlake3Hex, NobleCoreStoreWorldError };

const REPO_ROOT = path.resolve(import.meta.dir, "../..");
const DEFAULT_PROOF_DIR = path.join(REPO_ROOT, "verification/gpu-lower/proofs");
const DEFAULT_LEAN_BIN_DIR =
  "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";
const PERMITTED_AXIOMS = new Set(["propext", "Classical.choice", "Quot.sound"]);

const HEX64_RE = /^[0-9a-fA-F]{64}$/;
const CALL_SENTINEL_PREFIX = "5A7C0000";

export class NobleCoreCliError extends Error {
  constructor(code, stage, message, details = {}) {
    super(`[${code}] (${stage}): ${message}`);
    this.name = "NobleCoreCliError";
    this.code = code;
    this.stage = stage;
    this.details = details;
  }
}

/* =========================================================================
 * 1. Toolchain & Callee Store Resolution (Never hardcodes /tmp worker paths)
 * ========================================================================= */

function findExecutable(candidates) {
  for (const cand of candidates) {
    if (!cand) continue;
    try {
      if (fs.existsSync(cand) && fs.statSync(cand).isFile()) {
        return cand;
      }
    } catch {
      // continue
    }
  }
  return null;
}

export function resolveToolPaths(overrides = {}) {
  const cargoTargetDir = process.env.CARGO_TARGET_DIR || "";
  const homeCargoTarget = path.join(os.homedir(), ".cargo-target");

  const resolveRustBin = (envVar, binName, overrideVal) => {
    const found = findExecutable([
      overrideVal,
      process.env[envVar],
      cargoTargetDir ? path.join(cargoTargetDir, "release", binName) : null,
      path.join(REPO_ROOT, "target", "release", binName),
      path.join(homeCargoTarget, "release", binName),
    ]);
    if (!found) {
      throw new NobleCoreCliError(
        "E_CLI_TOOL_MISSING",
        "toolchain",
        `Could not locate '${binName}' binary via ${envVar}, CARGO_TARGET_DIR, target/release, or ~/.cargo-target/release`,
        { binName }
      );
    }
    return found;
  };

  const leanBinDir =
    overrides.leanBinDir ||
    process.env.NOBLE_LEAN_BIN_DIR ||
    DEFAULT_LEAN_BIN_DIR;
  const leanBin = path.join(leanBinDir, "lean");
  const proofDir = overrides.proofDir || DEFAULT_PROOF_DIR;

  return {
    repoRoot: REPO_ROOT,
    nobleLowerBin: resolveRustBin("NOBLE_LOWER_BIN", "noble-lower", overrides.nobleLowerBin),
    noblePccBin: resolveRustBin("NOBLE_PCC_BIN", "noble-pcc", overrides.noblePccBin),
    leanBinDir,
    leanBin,
    proofDir,
  };
}

export function loadCalleeStoreHashes(calleeStorePath) {
  if (!calleeStorePath) {
    return { hashMap: {}, records: [], storeJsonPath: null };
  }
  const storeJsonPath = calleeStorePath.endsWith(".json")
    ? calleeStorePath
    : path.join(calleeStorePath, "store-world-callees.json");
  if (!fs.existsSync(storeJsonPath)) {
    throw new NobleCoreCliError(
      "E_CLI_STORE_NOT_FOUND",
      "callee_store",
      `StoreWorld callee store index not found: ${storeJsonPath}`,
      { storeJsonPath }
    );
  }
  const parsed = JSON.parse(fs.readFileSync(storeJsonPath, "utf8"));
  const records = Array.isArray(parsed.callees) ? parsed.callees : [];
  const hashMap = {};
  for (const rec of records) {
    if (rec.canonical_name && rec.raw_text_blake3) {
      hashMap[rec.canonical_name] = String(rec.raw_text_blake3).toLowerCase();
    }
  }
  return { hashMap, records, storeJsonPath };
}

/* =========================================================================
 * 2. Cross-Module `import @callee from "..."` + `call_sw @callee(...)` Front-End
 * ========================================================================= */

function normalizeCalleeHashMap(calleeHashMap) {
  const out = new Map();
  if (!calleeHashMap) return out;
  const entries =
    calleeHashMap instanceof Map
      ? Array.from(calleeHashMap.entries())
      : Object.entries(calleeHashMap);
  for (const [k, v] of entries) {
    if (typeof v !== "string") continue;
    const cleanKey = k.startsWith("@") ? k.slice(1) : k;
    out.set(cleanKey, v.trim().toLowerCase());
  }
  return out;
}

/**
 * Split balanced comma-separated argument expressions inside `call_sw @fn(a0, a1, ...)`.
 */
function splitBalancedArgs(argText, line) {
  const trimmed = argText.trim();
  if (trimmed.length === 0) return [];
  const args = [];
  let depthParen = 0;
  let depthBracket = 0;
  let start = 0;
  for (let i = 0; i < trimmed.length; i++) {
    const ch = trimmed[i];
    if (ch === "(") depthParen++;
    else if (ch === ")") {
      depthParen--;
      if (depthParen < 0) {
        throw new NobleCoreCliError("E_CORE_CALL_SW_SYNTAX", "parser", `Unbalanced ')' in call_sw args at line ${line}`, { line });
      }
    } else if (ch === "[") depthBracket++;
    else if (ch === "]") {
      depthBracket--;
      if (depthBracket < 0) {
        throw new NobleCoreCliError("E_CORE_CALL_SW_SYNTAX", "parser", `Unbalanced ']' in call_sw args at line ${line}`, { line });
      }
    } else if (ch === "," && depthParen === 0 && depthBracket === 0) {
      const part = trimmed.slice(start, i).trim();
      if (!part) {
        throw new NobleCoreCliError("E_CORE_CALL_SW_SYNTAX", "parser", `Empty argument in call_sw at line ${line}`, { line });
      }
      args.push(part);
      start = i + 1;
    }
  }
  if (depthParen !== 0 || depthBracket !== 0) {
    throw new NobleCoreCliError("E_CORE_CALL_SW_SYNTAX", "parser", `Unclosed delimiter in call_sw args at line ${line}`, { line });
  }
  const last = trimmed.slice(start).trim();
  if (!last) {
    throw new NobleCoreCliError("E_CORE_CALL_SW_SYNTAX", "parser", `Trailing comma in call_sw args at line ${line}`, { line });
  }
  args.push(last);
  return args;
}

/**
 * Strip comments while preserving exact line numbers and character positions for parsing,
 * returning segments of code vs comments so comments are never misinterpreted as syntax.
 */
function scanCodeSegments(source) {
  const segs = [];
  let i = 0;
  const n = source.length;
  let codeStart = 0;
  while (i < n) {
    if (source[i] === "/" && source[i + 1] === "/") {
      if (i > codeStart) segs.push({ kind: "code", text: source.slice(codeStart, i), start: codeStart });
      const cStart = i;
      i += 2;
      while (i < n && source[i] !== "\n") i++;
      segs.push({ kind: "comment", text: source.slice(cStart, i), start: cStart });
      codeStart = i;
      continue;
    }
    if (source[i] === "/" && source[i + 1] === "*") {
      if (i > codeStart) segs.push({ kind: "code", text: source.slice(codeStart, i), start: codeStart });
      const cStart = i;
      i += 2;
      while (i + 1 < n && !(source[i] === "*" && source[i + 1] === "/")) i++;
      if (i + 1 < n) i += 2;
      segs.push({ kind: "comment", text: source.slice(cStart, i), start: cStart });
      codeStart = i;
      continue;
    }
    i++;
  }
  if (n > codeStart) segs.push({ kind: "code", text: source.slice(codeStart, n), start: codeStart });
  return segs;
}

function lineNumberAt(source, offset) {
  let line = 1;
  for (let i = 0; i < offset && i < source.length; i++) {
    if (source[i] === "\n") line++;
  }
  return line;
}

function formatCallSentinelHex(callId) {
  const idHex = (callId >>> 0).toString(16).toUpperCase().padStart(8, "0");
  return `0x${CALL_SENTINEL_PREFIX}${idHex}`;
}

/**
 * Compile high-level Noble Core (`.ncore`) with cross-module:
 *   - `import @callee_name from "<path_or_hash>";`
 *   - `call_sw @callee_name(arg0, arg1, ...)`
 *
 * Lowers cleanly to canonical StoreWorld `.nssa` with `%dst = call_sw @callee#<raw_text_blake3>(...)`!
 */
export function compileNobleCoreWithImports(source, calleeHashMap = {}) {
  if (typeof source !== "string" || source.trim().length === 0) {
    throw new NobleCoreCliError("E_CORE_EMPTY", "parser", "Empty Noble Core source");
  }

  const hashLookup = normalizeCalleeHashMap(calleeHashMap);
  const imports = [];
  const importByName = new Map();

  // Pass 1: Extract & strip `import @callee_name from "<path_or_hash>";` declarations (outside comments)
  const segs1 = scanCodeSegments(source);
  const importRe = /\bimport\s+@([A-Za-z_][A-Za-z0-9_]*)\s+from\s+(?:"([^"]+)"|'([^']+)')\s*;?/g;
  let strippedParts = [];
  for (const seg of segs1) {
    if (seg.kind === "comment") {
      strippedParts.push(seg.text);
      continue;
    }
    let lastIdx = 0;
    importRe.lastIndex = 0;
    let m;
    while ((m = importRe.exec(seg.text)) !== null) {
      strippedParts.push(seg.text.slice(lastIdx, m.index));
      const calleeName = m[1];
      const fromSpec = (m[2] ?? m[3] ?? "").trim();
      const line = lineNumberAt(source, seg.start + m.index);

      let resolvedHash = null;
      if (HEX64_RE.test(fromSpec)) {
        resolvedHash = fromSpec.toLowerCase();
      } else if (hashLookup.has(calleeName)) {
        resolvedHash = hashLookup.get(calleeName);
      } else if (hashLookup.has(fromSpec)) {
        resolvedHash = hashLookup.get(fromSpec);
      }

      if (!resolvedHash || !HEX64_RE.test(resolvedHash)) {
        throw new NobleCoreCliError(
          "E_CORE_IMPORT_UNRESOLVED",
          "imports",
          `Cannot resolve 64-hex raw_text_blake3 for imported callee '@${calleeName}' (from "${fromSpec}") at line ${line}`,
          { calleeName, fromSpec, line }
        );
      }

      if (importByName.has(calleeName)) {
        const prev = importByName.get(calleeName);
        if (prev.rawTextBlake3 !== resolvedHash) {
          throw new NobleCoreCliError(
            "E_CORE_DUPLICATE_IMPORT",
            "imports",
            `Conflicting duplicate import for '@${calleeName}' at line ${line}`,
            { calleeName, line }
          );
        }
      } else {
        const rec = { calleeName, fromSpec, rawTextBlake3: resolvedHash, line };
        imports.push(rec);
        importByName.set(calleeName, rec);
      }

      // Preserve line breaks for accurate downstream error line numbers
      const newlines = m[0].match(/\n/g);
      strippedParts.push(newlines ? newlines.join("") : "");
      lastIdx = m.index + m[0].length;
    }
    strippedParts.push(seg.text.slice(lastIdx));
  }
  const sourceNoImports = strippedParts.join("");

  // Fast path: if no `import` and no `call_sw`, delegate directly to `compileNobleCoreToStoreWorld`
  const hasCallSw = scanCodeSegments(sourceNoImports).some(
    (s) => s.kind === "code" && /\bcall_sw\b/.test(s.text)
  );
  if (imports.length === 0 && !hasCallSw) {
    const base = compileNobleCoreToStoreWorld(source);
    return {
      ...base,
      imports: [],
      callSites: [],
    };
  }

  // Pass 2: Desugar `call_sw @callee[#hash](arg0, ...)` statements into sentinel let-mut sequences
  // so `compileNobleCoreToStoreWorld` handles all surrounding structured control flow, packed structs,
  // enums, constants, and expressions cleanly without modifying `noble-core-storeworld.mjs`!
  const callSites = []; // { id, calleeName, rawTextBlake3, argCount, sentinelHex, line }

  function registerCallSite(calleeName, inlineHash, rawArgsStr, line) {
    const args = splitBalancedArgs(rawArgsStr, line);
    if (args.length < 1 || args.length > 4) {
      throw new NobleCoreCliError(
        "E_CORE_CALL_SW_ARITY",
        "lowering",
        `call_sw @${calleeName} expects 1..4 arguments (got ${args.length}) at line ${line}`,
        { calleeName, arity: args.length, line }
      );
    }

    let resolvedHash = null;
    if (inlineHash) {
      if (!HEX64_RE.test(inlineHash)) {
        throw new NobleCoreCliError(
          "E_CORE_IMPORT_HASH_MISMATCH",
          "lowering",
          `Invalid inline BLAKE3 hash '#${inlineHash}' on call_sw @${calleeName} at line ${line}`,
          { calleeName, inlineHash, line }
        );
      }
      resolvedHash = inlineHash.toLowerCase();
      if (importByName.has(calleeName) && importByName.get(calleeName).rawTextBlake3 !== resolvedHash) {
        throw new NobleCoreCliError(
          "E_CORE_IMPORT_HASH_MISMATCH",
          "lowering",
          `Inline hash for @${calleeName} disagrees with imported hash at line ${line}`,
          { calleeName, line }
        );
      }
    } else if (importByName.has(calleeName)) {
      resolvedHash = importByName.get(calleeName).rawTextBlake3;
    } else if (hashLookup.has(calleeName)) {
      resolvedHash = hashLookup.get(calleeName);
    } else {
      throw new NobleCoreCliError(
        "E_CORE_UNDECLARED_CALLEE",
        "lowering",
        `Undeclared callee '@${calleeName}' in call_sw at line ${line}; add 'import @${calleeName} from "...";'`,
        { calleeName, line }
      );
    }

    if (!HEX64_RE.test(resolvedHash)) {
      throw new NobleCoreCliError(
        "E_CORE_IMPORT_UNRESOLVED",
        "lowering",
        `Resolved hash for '@${calleeName}' is not a valid 64-hex BLAKE3 digest`,
        { calleeName, resolvedHash, line }
      );
    }

    const id = callSites.length;
    const sentinelHex = formatCallSentinelHex(id);
    const site = { id, calleeName, rawTextBlake3: resolvedHash, argCount: args.length, sentinelHex, line };
    callSites.push(site);

    const setupStmts = [];
    for (let k = 0; k < args.length; k++) {
      setupStmts.push(`let mut __sw_a_${id}_${k} = ${args[k]};`);
    }
    setupStmts.push(`let mut __sw_r_${id} = ${sentinelHex};`);
    return { id, resVar: `__sw_r_${id}`, setupCode: setupStmts.join(" ") };
  }

  // Scan code segments for `call_sw` statement forms:
  //   1) `let [mut] ident [: ty] = call_sw @callee[#hash](...);`
  //   2) `ident = call_sw @callee[#hash](...);`
  //   3) `return call_sw @callee[#hash](...);`
  //   4) `call_sw @callee[#hash](...);`
  const segs2 = scanCodeSegments(sourceNoImports);
  const desugaredParts = [];

  for (const seg of segs2) {
    if (seg.kind === "comment") {
      desugaredParts.push(seg.text);
      continue;
    }
    const text = seg.text;
    let out = "";
    let idx = 0;

    while (idx < text.length) {
      const m = /\bcall_sw\s+@([A-Za-z_][A-Za-z0-9_]*)(?:#([0-9a-fA-F]+))?\s*\(/.exec(text.slice(idx));
      if (!m) {
        out += text.slice(idx);
        break;
      }

      const callRelStart = idx + m.index;
      const calleeName = m[1];
      const inlineHash = m[2] || null;
      const openParenPos = callRelStart + m[0].length - 1;
      const line = lineNumberAt(sourceNoImports, seg.start + callRelStart);

      // Find matching ')' for the call_sw argument list
      let depth = 1;
      let p = openParenPos + 1;
      while (p < text.length && depth > 0) {
        if (text[p] === "(") depth++;
        else if (text[p] === ")") depth--;
        p++;
      }
      if (depth !== 0) {
        throw new NobleCoreCliError(
          "E_CORE_CALL_SW_SYNTAX",
          "parser",
          `Unterminated argument list in call_sw @${calleeName} at line ${line}`,
          { calleeName, line }
        );
      }
      const closeParenPos = p - 1;
      const rawArgsStr = text.slice(openParenPos + 1, closeParenPos);

      // Expect trailing `;` after `)`
      let afterPos = closeParenPos + 1;
      while (afterPos < text.length && /[ \t\r\n]/.test(text[afterPos])) afterPos++;
      if (text[afterPos] !== ";") {
        throw new NobleCoreCliError(
          "E_CORE_CALL_SW_SYNTAX",
          "parser",
          `Expected ';' after call_sw @${calleeName}(...) at line ${line}`,
          { calleeName, line }
        );
      }
      const stmtEndPos = afterPos + 1;

      // Inspect prefix in `text.slice(idx, callRelStart)` to classify statement form
      const prefix = text.slice(idx, callRelStart);
      const letMatch = /(let\s+(?:mut\s+)?[A-Za-z_][A-Za-z0-9_]*(?:\s*:\s*[A-Za-z_][A-Za-z0-9_]*)?\s*=\s*)$/.exec(prefix);
      const assignMatch = /(%?[A-Za-z_][A-Za-z0-9_]*\s*=\s*)$/.exec(prefix);
      const retMatch = /(\breturn\s+)$/.exec(prefix);

      const { resVar, setupCode } = registerCallSite(calleeName, inlineHash, rawArgsStr, line);

      if (letMatch) {
        out += prefix.slice(0, prefix.length - letMatch[1].length);
        out += `${setupCode} ${letMatch[1]}${resVar};`;
      } else if (assignMatch) {
        out += prefix.slice(0, prefix.length - assignMatch[1].length);
        out += `${setupCode} ${assignMatch[1]}${resVar};`;
      } else if (retMatch) {
        out += prefix.slice(0, prefix.length - retMatch[1].length);
        out += `${setupCode} ${retMatch[1]}${resVar};`;
      } else {
        // Standalone `call_sw @callee(...);`
        out += prefix;
        out += setupCode;
      }

      idx = stmtEndPos;
    }

    desugaredParts.push(out);
  }

  const desugaredSource = desugaredParts.join("");
  const base = compileNobleCoreToStoreWorld(desugaredSource);

  // Pass 3: Rewrite sentinel `let mut %v___sw_a_<id>_<k> = ...` & `let mut %v___sw_r_<id>_<n> = 0x5A7C...`
  // into canonical `%v___sw_r_<id>_<n> = call_sw @callee#<raw_text_blake3>(%arg0, ...)`.
  const lines = base.nssa.split("\n");

  // Index existing hoisted constants (`%cN = const <imm>`) so immediate call_sw args reuse them!
  const hoistedConstByImm = new Map();
  for (const ln of lines) {
    const cm = /^\s+(%c\d+)\s+=\s+const\s+(\S+)\s*$/.exec(ln);
    if (cm) {
      hoistedConstByImm.set(cm[2], cm[1]);
    }
  }

  const argSlotMap = new Map(); // `${id}:${k}` -> ssaSlotName
  const extraConstDefs = new Map(); // immText -> constSlotName
  let swConstCounter = 0;

  function resolveImmToConstSlot(immText) {
    if (hoistedConstByImm.has(immText)) return hoistedConstByImm.get(immText);
    if (extraConstDefs.has(immText)) return extraConstDefs.get(immText);
    const slot = `%c_sw_${swConstCounter++}`;
    extraConstDefs.set(immText, slot);
    return slot;
  }

  const rewrittenLines = [];
  const resolvedCallIds = new Set();

  for (let i = 0; i < lines.length; i++) {
    const ln = lines[i];

    // Match argument capture: `let mut %v___sw_a_<id>_<k>_<n> = copy <slot>` OR `= <imm>`
    const argCopyM = /^(\s+)let mut %v___sw_a_(\d+)_(\d+)_\d+ = copy (%[A-Za-z0-9_]+)\s*$/.exec(ln);
    if (argCopyM) {
      const id = Number(argCopyM[2]);
      const k = Number(argCopyM[3]);
      argSlotMap.set(`${id}:${k}`, argCopyM[4]);
      // Eliminate redundant copy line!
      continue;
    }

    const argImmM = /^(\s+)let mut %v___sw_a_(\d+)_(\d+)_\d+ = (\S+)\s*$/.exec(ln);
    if (argImmM) {
      const id = Number(argImmM[2]);
      const k = Number(argImmM[3]);
      const slot = resolveImmToConstSlot(argImmM[4]);
      argSlotMap.set(`${id}:${k}`, slot);
      // Eliminate temporary let-mut line (hoisted into top-level const pool)!
      continue;
    }

    // Match result sentinel: `let mut %v___sw_r_<id>_<n> = 0x5A7C0000<id_hex>`
    const resM = /^(\s+)let mut (%v___sw_r_(\d+)_\d+) = (0x5A7C0000[0-9A-F]{8})\s*$/.exec(ln);
    if (resM) {
      const indent = resM[1];
      const resSlot = resM[2];
      const id = Number(resM[3]);
      const site = callSites[id];
      if (!site || site.sentinelHex !== resM[4]) {
        throw new NobleCoreCliError(
          "E_CORE_CALL_SW_LOWER",
          "lowering",
          `Internal call_sw sentinel mismatch for call site ${id}`,
          { id }
        );
      }

      const argSlots = [];
      for (let k = 0; k < site.argCount; k++) {
        const s = argSlotMap.get(`${id}:${k}`);
        if (!s) {
          throw new NobleCoreCliError(
            "E_CORE_CALL_SW_LOWER",
            "lowering",
            `Missing lowered argument slot ${k} for call_sw @${site.calleeName} (site ${id})`,
            { id, k, calleeName: site.calleeName }
          );
        }
        argSlots.push(s);
      }

      // Peephole: if the immediately following line is `<indent><dst> = copy <resSlot>` and
      // `<resSlot>` does not appear anywhere else in the function, bind `call_sw` directly to `<dst>`!
      let boundDirect = false;
      if (i + 1 < lines.length) {
        const nextM = new RegExp(`^${indent}(%[A-Za-z0-9_]+) = copy ${resSlot.replace(/\$/g, "\\$")}\\s*$`).exec(lines[i + 1]);
        if (nextM) {
          const restUsesRes = lines.slice(i + 2).some((r) => r.includes(resSlot));
          if (!restUsesRes) {
            rewrittenLines.push(
              `${indent}${nextM[1]} = call_sw @${site.calleeName}#${site.rawTextBlake3}(${argSlots.join(", ")})`
            );
            i++; // consume redundant copy
            boundDirect = true;
          }
        }
      }

      if (!boundDirect) {
        rewrittenLines.push(
          `${indent}${resSlot} = call_sw @${site.calleeName}#${site.rawTextBlake3}(${argSlots.join(", ")})`
        );
      }
      resolvedCallIds.add(id);
      continue;
    }

    rewrittenLines.push(ln);
  }

  if (resolvedCallIds.size !== callSites.length) {
    throw new NobleCoreCliError(
      "E_CORE_CALL_SW_LOWER",
      "lowering",
      `Expected ${callSites.length} lowered call_sw sites, resolved ${resolvedCallIds.size}`,
      { expected: callSites.length, resolved: resolvedCallIds.size }
    );
  }

  // Insert any extra hoisted constants immediately after the `fn ... {` header line
  if (extraConstDefs.size > 0) {
    const fnHeaderIdx = rewrittenLines.findIndex((l) => /^fn\s+[A-Za-z_][A-Za-z0-9_]*\(/.test(l));
    if (fnHeaderIdx < 0) {
      throw new NobleCoreCliError("E_CORE_CALL_SW_LOWER", "lowering", "Missing StoreWorld fn header in lowered .nssa");
    }
    const constLines = Array.from(extraConstDefs.entries()).map(
      ([imm, slot]) => `  ${slot} = const ${imm}`
    );
    rewrittenLines.splice(fnHeaderIdx + 1, 0, ...constLines);
  }

  // Replace generator comment line to document dual-target import lowering
  if (rewrittenLines[0]?.startsWith("// Generated deterministically by")) {
    rewrittenLines[0] =
      `// Generated deterministically by tools/noble-core/noble-core-cli.mjs (imports=${imports.length}, call_sw=${callSites.length})`;
  }

  const finalNssa = rewrittenLines.join("\n");
  const coreSourceBlake3 = blake3Hex(source);
  const coreAlphaBlake3 = domainBlake3Hex("noble-core-dual-imports/v1", {
    baseAlpha: base.coreAlphaBlake3,
    imports: imports
      .map((im) => [im.calleeName, im.rawTextBlake3])
      .sort((a, b) => a[0].localeCompare(b[0])),
    calls: callSites.map((cs) => [cs.calleeName, cs.rawTextBlake3, cs.argCount]),
  });
  const nssaBlake3 = blake3Hex(finalNssa);

  return {
    ...base,
    nssa: finalNssa,
    coreSourceBlake3,
    coreAlphaBlake3,
    nssaBlake3,
    imports: imports.map((im) => ({
      callee_name: im.calleeName,
      from: im.fromSpec,
      raw_text_blake3: im.rawTextBlake3,
    })),
    callSites: callSites.map((cs) => ({
      id: cs.id,
      callee_name: cs.calleeName,
      raw_text_blake3: cs.rawTextBlake3,
      arity: cs.argCount,
    })),
    stats: {
      ...base.stats,
      importCount: imports.length,
      callSwCount: callSites.length,
      lineCount: rewrittenLines.length - 1,
    },
  };
}

/* =========================================================================
 * 3. Subprocess Runner & Dual-Target Build Pipeline
 * ========================================================================= */

function runJsonTool(bin, args, leanBinDir, timeoutMs = 900000) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: "utf8",
    maxBuffer: 128 * 1024 * 1024,
    timeout: timeoutMs,
    env: {
      ...process.env,
      PATH: `${leanBinDir}:${process.env.PATH || ""}`,
    },
  });
  const elapsedMs = Math.round(performance.now() - t0);
  const raw = (res.stdout || "").trim();
  let json = null;
  if (raw.length > 0) {
    try {
      json = JSON.parse(raw);
    } catch {
      const firstBrace = raw.indexOf("{");
      if (firstBrace >= 0) {
        try {
          json = JSON.parse(raw.slice(firstBrace));
        } catch {
          json = null;
        }
      }
    }
  }
  return {
    status: res.status ?? -1,
    signal: res.signal || null,
    stdout: raw,
    stderr: (res.stderr || "").trim(),
    json,
    elapsedMs,
  };
}

function assertStrictPccResult(pcc, label) {
  if (!pcc || pcc.verified !== true || pcc.status !== "verified") {
    throw new NobleCoreCliError(
      "E_CLI_PCC_FAILED",
      "pcc",
      `${label}: PCC verification failed (status=${pcc?.status}, error_code=${pcc?.error_code})`,
      { pcc }
    );
  }
  const axioms = Array.isArray(pcc.axioms) ? pcc.axioms : [];
  for (const ax of axioms) {
    if (!PERMITTED_AXIOMS.has(ax)) {
      throw new NobleCoreCliError(
        "E_CLI_FORBIDDEN_AXIOM",
        "pcc",
        `${label}: forbidden axiom '${ax}' in proved theorem`,
        { axiom: ax }
      );
    }
  }
  const ind = pcc.independent_kernel_recheck;
  if (!ind || ind.nanoda_passed !== true || ind.nanoda_stack_size_bytes !== 8388608 || ind.leanchecker_paranoid_passed !== true) {
    throw new NobleCoreCliError(
      "E_CLI_INDEPENDENT_KERNEL_FAILED",
      "pcc",
      `${label}: independent dual-kernel recheck (nanoda_bin 8 MiB + leanchecker-paranoid --fresh) did not pass`,
      { ind }
    );
  }
  if (pcc.entry_pre_nonvacuous_verified !== true || pcc.inclusive_resource_verified !== true) {
    throw new NobleCoreCliError(
      "E_CLI_PCC_INCOMPLETE",
      "pcc",
      `${label}: entry_pre_nonvacuous_verified and inclusive_resource_verified must both be true`,
      { pcc }
    );
  }
}

/**
 * Compile, prove (Lean 4.35 + nanoda_bin 8 MiB + leanchecker-paranoid --fresh), and register
 * a `.ncore` module into a `StoreWorldCalleeStore` directory.
 */
export function registerCoreCallee({
  corePath,
  storeDir,
  expectedDestStoreBlake3 = "absent",
  outDir,
  oleanDir,
  requirePinnedOleans = false,
  expectedOleanBlake3 = null,
  calleeHashMap = {},
  toolOverrides = {},
}) {
  const tools = resolveToolPaths(toolOverrides);
  const absCorePath = path.resolve(corePath);
  const coreSrc = fs.readFileSync(absCorePath, "utf8");
  const comp = compileNobleCoreWithImports(coreSrc, calleeHashMap);

  fs.mkdirSync(outDir, { recursive: true });
  fs.mkdirSync(oleanDir, { recursive: true });

  const nssaPath = path.join(outDir, `${comp.fnName}.nssa`);
  const elfPath = path.join(outDir, `${comp.fnName}.so`);
  const witnessPath = path.join(outDir, `${comp.fnName}.witness.json`);
  const lowerJsonPath = path.join(outDir, `${comp.fnName}.lower.json`);
  fs.writeFileSync(nssaPath, comp.nssa, "utf8");

  const lowerRes = runJsonTool(
    tools.nobleLowerBin,
    [
      "compile-store-world",
      "--ssa", nssaPath,
      "--out-elf", elfPath,
      "--out-witness", witnessPath,
      "--out-json", lowerJsonPath,
    ],
    tools.leanBinDir
  );
  if (lowerRes.status !== 0) {
    throw new NobleCoreCliError(
      "E_CLI_LOWER_FAILED",
      "noble-lower",
      `noble-lower failed for ${comp.fnName} (rc=${lowerRes.status}): ${lowerRes.stderr || lowerRes.stdout}`
    );
  }
  const lowerJson = JSON.parse(fs.readFileSync(lowerJsonPath, "utf8"));

  const pccArgs = [
    "verify-store-world-pcc",
    "--ssa", nssaPath,
    "--elf", elfPath,
    "--witness", witnessPath,
    "--proof-dir", tools.proofDir,
    "--lean-bin", tools.leanBin,
    "--olean-dir", oleanDir,
    "--register-store", storeDir,
    "--expected-dest-store-blake3", expectedDestStoreBlake3,
    "--independent-kernel",
  ];
  if (requirePinnedOleans && expectedOleanBlake3) {
    pccArgs.push("--require-pinned-oleans", "--expected-olean-blake3", expectedOleanBlake3);
  }

  const pccRes = runJsonTool(tools.noblePccBin, pccArgs, tools.leanBinDir);
  if (pccRes.status !== 0) {
    throw new NobleCoreCliError(
      "E_CLI_PCC_FAILED",
      "noble-pcc",
      `noble-pcc register failed for ${comp.fnName} (rc=${pccRes.status}): ${pccRes.stderr || pccRes.stdout}`
    );
  }
  assertStrictPccResult(pccRes.json, comp.fnName);

  const storeIndexBlake3 = pccRes.json.store_index_blake3;
  if (typeof storeIndexBlake3 !== "string" || !HEX64_RE.test(storeIndexBlake3)) {
    throw new NobleCoreCliError(
      "E_CLI_REGISTER_NO_PIN",
      "noble-pcc",
      `Expected 64-hex store_index_blake3 from --register-store, got: ${storeIndexBlake3}`
    );
  }

  const { records } = loadCalleeStoreHashes(storeDir);
  const regRecord = records.find((r) => r.canonical_name === comp.fnName) || records[records.length - 1];

  return {
    compile: comp,
    lower: { json: lowerJson, elapsedMs: lowerRes.elapsedMs },
    pcc: { json: pccRes.json, elapsedMs: pccRes.elapsedMs },
    nssaPath,
    elfPath,
    witnessPath,
    lowerJsonPath,
    storeIndexBlake3,
    rawTextBlake3: regRecord?.raw_text_blake3 || lowerJson.artifact.raw_linked_text_blake3,
    authenticatedBaseOleanPins: pccRes.json.authenticated_base_olean_pins || null,
  };
}

/**
 * First-Class Dual-Target Build:
 *   1. Lowers `.ncore` (with cross-module `import` + `call_sw`) -> canonical `StoreWorld` `.nssa`
 *      and verifies byte-identical determinism.
 *   2. Compiles `.nssa` -> `x86_64` ELF64 `.so` + witness via `noble-lower compile-store-world`
 *      (0 Clang/LLVM).
 *   3. When `verifyIndependentKernel` is true: proves `x86_64` ELF64 via
 *      `noble-pcc verify-store-world-pcc --independent-kernel`
 *      (Lean 4.35 `0 sorryAx` + `nanoda_bin` 8 MiB stack + `leanchecker-paranoid --fresh`).
 *   4. Simultaneously compiles the EXACT same `.nssa` (+ callee `.nssa`s) -> spec-valid `wasm32`
 *      binary via `tools/noble-wasm-unikernel/pure-os-wasm-peer.mjs` (`WebAssembly.validate == true`,
 *      0 C / 0 Clang / 0 `wasm-ld`).
 *   5. Emits a clean JSON dual-target manifest.
 */
export function buildDualTarget({
  corePath,
  calleeStoreDir = null,
  expectedCalleeStoreBlake3 = null,
  allowUnpinnedCalleeStore = false,
  calleeHashMap = {},
  calleeNssaMap = {},
  outDir,
  oleanDir = null,
  requirePinnedOleans = false,
  expectedOleanBlake3 = null,
  verifyIndependentKernel = true,
  memoryMinPages = 2,
  toolOverrides = {},
}) {
  if (!corePath) {
    throw new NobleCoreCliError("E_CLI_USAGE", "args", "buildDualTarget requires corePath");
  }
  if (!outDir) {
    throw new NobleCoreCliError("E_CLI_USAGE", "args", "buildDualTarget requires outDir");
  }

  const tools = resolveToolPaths(toolOverrides);
  const absCorePath = path.resolve(corePath);
  const absOutDir = path.resolve(outDir);
  fs.mkdirSync(absOutDir, { recursive: true });

  // Merge callee hashes from StoreWorld callee store (if provided) + explicit calleeHashMap
  const mergedHashMap = {};
  if (calleeStoreDir) {
    const storeInfo = loadCalleeStoreHashes(calleeStoreDir);
    Object.assign(mergedHashMap, storeInfo.hashMap);
  }
  for (const [k, v] of normalizeCalleeHashMap(calleeHashMap).entries()) {
    mergedHashMap[k] = v;
  }

  // Stage 1: Lower `.ncore` -> canonical StoreWorld `.nssa` (check byte-identical determinism)
  const coreSrc = fs.readFileSync(absCorePath, "utf8");
  const comp1 = compileNobleCoreWithImports(coreSrc, mergedHashMap);
  const comp2 = compileNobleCoreWithImports(coreSrc, mergedHashMap);
  if (comp1.nssa !== comp2.nssa || comp1.nssaBlake3 !== comp2.nssaBlake3) {
    throw new NobleCoreCliError(
      "E_CLI_NONDETERMINISTIC_NSSA",
      "lowering",
      `Non-deterministic .nssa emission for ${comp1.fnName}`
    );
  }

  const nssaPath = path.join(absOutDir, `${comp1.fnName}.nssa`);
  const elfPath = path.join(absOutDir, `${comp1.fnName}.so`);
  const witnessPath = path.join(absOutDir, `${comp1.fnName}.witness.json`);
  const lowerJsonPath = path.join(absOutDir, `${comp1.fnName}.lower.json`);
  const wasmPath = path.join(absOutDir, `${comp1.fnName}.wasm`);
  const manifestPath = path.join(absOutDir, `${comp1.fnName}.dual-manifest.json`);

  fs.writeFileSync(nssaPath, comp1.nssa, "utf8");

  // Stage 2: Compile `.nssa` -> x86_64 ELF64 `.so` + witness via `noble-lower compile-store-world`
  const lowerArgs = [
    "compile-store-world",
    "--ssa", nssaPath,
    "--out-elf", elfPath,
    "--out-witness", witnessPath,
    "--out-json", lowerJsonPath,
  ];
  if (calleeStoreDir) {
    lowerArgs.push("--callee-store", calleeStoreDir);
  }
  const lowerRes = runJsonTool(tools.nobleLowerBin, lowerArgs, tools.leanBinDir);
  if (lowerRes.status !== 0) {
    throw new NobleCoreCliError(
      "E_CLI_LOWER_FAILED",
      "noble-lower",
      `noble-lower compile-store-world failed (rc=${lowerRes.status}): ${lowerRes.stderr || lowerRes.stdout}`
    );
  }
  const lowerJson = JSON.parse(fs.readFileSync(lowerJsonPath, "utf8"));
  const elfBytes = new Uint8Array(fs.readFileSync(elfPath));
  const elfBlake3 = blake3Hex(elfBytes);

  // Stage 3: Optional dual-kernel PCC proof via `noble-pcc verify-store-world-pcc --independent-kernel`
  let pccJson = null;
  let pccElapsedMs = 0;
  let tempOleanDirCreated = null;
  if (verifyIndependentKernel) {
    const useOleanDir = oleanDir || fs.mkdtempSync(path.join(os.tmpdir(), "noble-core-cli-oleans-"));
    if (!oleanDir) tempOleanDirCreated = useOleanDir;
    fs.mkdirSync(useOleanDir, { recursive: true });

    try {
      const pccArgs = [
        "verify-store-world-pcc",
        "--ssa", nssaPath,
        "--elf", elfPath,
        "--witness", witnessPath,
        "--proof-dir", tools.proofDir,
        "--lean-bin", tools.leanBin,
        "--olean-dir", useOleanDir,
        "--independent-kernel",
      ];
      if (calleeStoreDir) {
        pccArgs.push("--callee-store", calleeStoreDir);
        if (expectedCalleeStoreBlake3) {
          pccArgs.push("--expected-callee-store-blake3", expectedCalleeStoreBlake3);
        } else if (allowUnpinnedCalleeStore) {
          pccArgs.push("--allow-unpinned-callee-store");
        }
      }
      if (requirePinnedOleans && expectedOleanBlake3) {
        pccArgs.push("--require-pinned-oleans", "--expected-olean-blake3", expectedOleanBlake3);
      }

      const pccRes = runJsonTool(tools.noblePccBin, pccArgs, tools.leanBinDir);
      if (pccRes.status !== 0) {
        throw new NobleCoreCliError(
          "E_CLI_PCC_FAILED",
          "noble-pcc",
          `noble-pcc verify-store-world-pcc failed (rc=${pccRes.status}): ${pccRes.stderr || pccRes.stdout}`,
          { pcc: pccRes.json }
        );
      }
      assertStrictPccResult(pccRes.json, comp1.fnName);
      pccJson = pccRes.json;
      pccElapsedMs = pccRes.elapsedMs;
    } finally {
      if (tempOleanDirCreated) {
        fs.rmSync(tempOleanDirCreated, { recursive: true, force: true });
      }
    }
  }

  // Stage 4: Simultaneously compile the EXACT same `.nssa` (+ callee `.nssa`s) -> spec-valid `wasm32`
  const wasmBundle = new Map();
  const explicitEntries =
    calleeNssaMap instanceof Map
      ? Array.from(calleeNssaMap.entries())
      : Object.entries(calleeNssaMap || {});
  for (const [name, srcOrPath] of explicitEntries) {
    const cleanName = name.startsWith("@") ? name.slice(1) : name;
    if (typeof srcOrPath === "string" && !srcOrPath.includes("\n") && fs.existsSync(srcOrPath)) {
      const raw = fs.readFileSync(srcOrPath, "utf8");
      if (srcOrPath.endsWith(".ncore")) {
        wasmBundle.set(cleanName, compileNobleCoreWithImports(raw, mergedHashMap).nssa);
      } else {
        wasmBundle.set(cleanName, raw);
      }
    } else {
      wasmBundle.set(cleanName, String(srcOrPath));
    }
  }

  // Auto-resolve imported callee `.ncore` / `.nssa` files if not already supplied in `calleeNssaMap`
  for (const imp of comp1.imports) {
    if (wasmBundle.has(imp.callee_name)) continue;
    if (!HEX64_RE.test(imp.from)) {
      const candPaths = [
        path.resolve(path.dirname(absCorePath), imp.from),
        path.resolve(REPO_ROOT, imp.from),
      ];
      const foundPath = candPaths.find((p) => fs.existsSync(p) && fs.statSync(p).isFile());
      if (foundPath) {
        const raw = fs.readFileSync(foundPath, "utf8");
        if (foundPath.endsWith(".ncore")) {
          wasmBundle.set(imp.callee_name, compileNobleCoreWithImports(raw, mergedHashMap).nssa);
        } else {
          wasmBundle.set(imp.callee_name, raw);
        }
      }
    }
  }

  // Append top-level module `.nssa`
  wasmBundle.set(comp1.fnName, comp1.nssa);

  const wasmOut = compileStoreWorldBundleToWasm(wasmBundle, { memoryMinPages });
  const wasmValid = WebAssembly.validate(wasmOut.wasmBytes);
  if (!wasmValid) {
    throw new NobleCoreCliError(
      "E_CLI_WASM_INVALID",
      "wasm32",
      `Generated wasm32 module for ${comp1.fnName} failed WebAssembly.validate()`
    );
  }
  fs.writeFileSync(wasmPath, wasmOut.wasmBytes);

  // Stage 5: Construct clean Dual-Target Manifest (zero host-local paths!)
  const manifest = {
    schema_version: "noble-core-dual-manifest/v1",
    fn_name: comp1.fnName,
    core_blake3: comp1.coreSourceBlake3,
    core_alpha_blake3: comp1.coreAlphaBlake3,
    nssa_blake3: comp1.nssaBlake3,
    imports: comp1.imports,
    call_sites: comp1.callSites,
    x86_64_text_bytes: lowerJson.artifact.linked_text_len,
    x86_64_caller_bytes: pccJson?.caller_len ?? lowerJson.artifact.caller_len ?? lowerJson.artifact.linked_text_len,
    x86_64_linked_text_blake3: lowerJson.artifact.linked_text_blake3,
    x86_64_raw_linked_text_blake3: lowerJson.artifact.raw_linked_text_blake3,
    x86_64_elf_blake3: elfBlake3,
    x86_64_frame_bytes: lowerJson.artifact.frame_bytes,
    x86_64_static_stack_bound_bytes: lowerJson.artifact.static_stack_bound_bytes,
    x86_64_lower_ms: lowerRes.elapsedMs,
    wasm32_bytes: wasmOut.byteLength,
    wasm32_blake3: wasmOut.wasmBlake3,
    wasm32_valid: wasmValid,
    wasm32_exports: wasmOut.exports,
    wasm32_compile_ms: wasmOut.compileMs,
    pcc_verified: Boolean(pccJson?.verified === true),
    pcc: pccJson
      ? {
          trust_model: pccJson.trust_model,
          stmt_blake3: pccJson.stmt_blake3,
          semantics_blake3: pccJson.semantics_blake3,
          axioms: pccJson.axioms,
          sorry_count: 0,
          entry_pre_nonvacuous_verified: pccJson.entry_pre_nonvacuous_verified,
          inclusive_resource_verified: pccJson.inclusive_resource_verified,
          lean_ms: pccJson.lean_ms,
          leanexport_ms: pccJson.independent_kernel_recheck.leanexport_ms,
          leanexport_blake3: pccJson.independent_kernel_recheck.export_blake3,
          nanoda_passed: pccJson.independent_kernel_recheck.nanoda_passed,
          nanoda_ms: pccJson.independent_kernel_recheck.nanoda_ms,
          nanoda_declarations_checked: pccJson.independent_kernel_recheck.nanoda_declarations_checked,
          nanoda_stack_size_bytes: pccJson.independent_kernel_recheck.nanoda_stack_size_bytes,
          leanchecker_paranoid_passed: pccJson.independent_kernel_recheck.leanchecker_paranoid_passed,
          leanchecker_paranoid_ms: pccJson.independent_kernel_recheck.leanchecker_paranoid_ms,
          exported_theorem_roots: pccJson.independent_kernel_recheck.exported_theorem_roots || [],
          total_pcc_ms: pccElapsedMs,
        }
      : null,
  };

  fs.writeFileSync(manifestPath, JSON.stringify(manifest, null, 2) + "\n", "utf8");

  return {
    manifest,
    compile: comp1,
    lower: { json: lowerJson, elapsedMs: lowerRes.elapsedMs },
    pcc: pccJson ? { json: pccJson, elapsedMs: pccElapsedMs } : null,
    wasm: wasmOut,
    paths: {
      nssaPath,
      elfPath,
      witnessPath,
      lowerJsonPath,
      wasmPath,
      manifestPath,
    },
  };
}

/* =========================================================================
 * 4. CLI Entrypoint (`noble-core-cli.mjs`)
 * ========================================================================= */

function parseCliArgs(argv) {
  const args = argv.slice(2);
  if (args.length === 0 || args[0] === "-h" || args[0] === "--help") {
    return { cmd: "help" };
  }
  let cmd = "build";
  let idx = 0;
  if (args[0] === "build" || args[0] === "lower" || args[0] === "register") {
    cmd = args[0];
    idx = 1;
  }

  let corePath = null;
  let outDir = null;
  let outFile = null;
  let calleeStoreDir = null;
  let registerStoreDir = null;
  let expectedCalleeStoreBlake3 = null;
  let expectedDestStoreBlake3 = "absent";
  let allowUnpinnedCalleeStore = false;
  let oleanDir = null;
  let requirePinnedOleans = false;
  let expectedOleanBlake3 = null;
  let verifyIndependentKernel = true;
  let memoryMinPages = 2;
  const calleeHashMap = {};
  const calleeNssaMap = {};

  while (idx < args.length) {
    const a = args[idx++];
    if (a === "--out-dir") outDir = args[idx++];
    else if (a === "--out") outFile = args[idx++];
    else if (a === "--callee-store") calleeStoreDir = args[idx++];
    else if (a === "--register-store") registerStoreDir = args[idx++];
    else if (a === "--expected-callee-store-blake3") expectedCalleeStoreBlake3 = args[idx++];
    else if (a === "--expected-dest-store-blake3") expectedDestStoreBlake3 = args[idx++];
    else if (a === "--allow-unpinned-callee-store") allowUnpinnedCalleeStore = true;
    else if (a === "--olean-dir") oleanDir = args[idx++];
    else if (a === "--require-pinned-oleans") requirePinnedOleans = true;
    else if (a === "--expected-olean-blake3") expectedOleanBlake3 = args[idx++];
    else if (a === "--verify") verifyIndependentKernel = true;
    else if (a === "--no-verify") verifyIndependentKernel = false;
    else if (a === "--memory-pages") memoryMinPages = Number(args[idx++]);
    else if (a === "--callee-hash") {
      const pair = args[idx++] || "";
      const eq = pair.indexOf("=");
      if (eq <= 0) throw new NobleCoreCliError("E_CLI_USAGE", "args", `Expected name=hex for --callee-hash, got '${pair}'`);
      calleeHashMap[pair.slice(0, eq)] = pair.slice(eq + 1);
    } else if (a === "--callee-nssa") {
      const pair = args[idx++] || "";
      const eq = pair.indexOf("=");
      if (eq <= 0) throw new NobleCoreCliError("E_CLI_USAGE", "args", `Expected name=path for --callee-nssa, got '${pair}'`);
      calleeNssaMap[pair.slice(0, eq)] = pair.slice(eq + 1);
    } else if (!a.startsWith("-") && !corePath) {
      corePath = a;
    } else {
      throw new NobleCoreCliError("E_CLI_USAGE", "args", `Unknown CLI argument: '${a}'`);
    }
  }

  return {
    cmd,
    corePath,
    outDir,
    outFile,
    calleeStoreDir,
    registerStoreDir,
    expectedCalleeStoreBlake3,
    expectedDestStoreBlake3,
    allowUnpinnedCalleeStore,
    oleanDir,
    requirePinnedOleans,
    expectedOleanBlake3,
    verifyIndependentKernel,
    memoryMinPages,
    calleeHashMap,
    calleeNssaMap,
  };
}

function printUsage() {
  console.log(`Usage:
  noble-core-cli.mjs build <file.ncore> --out-dir <DIR> [options]
    --callee-store <DIR>                   StoreWorld callee store directory
    --expected-callee-store-blake3 <HEX>   Pinned 64-hex callee store digest
    --allow-unpinned-callee-store          Allow unpinned callee store (dev only)
    --callee-hash <name=64hex>             Explicit callee raw_text_blake3 binding
    --callee-nssa <name=path>              Explicit callee .nssa/.ncore path for wasm32
    --olean-dir <DIR>                      Private Lean .olean cache directory
    --require-pinned-oleans                Require pinned base .oleans
    --expected-olean-blake3 <CSV>          Pinned base .olean hashes
    --verify / --no-verify                 Enable/disable dual-kernel Lean PCC (default: --verify)
    --memory-pages <N>                     WASM initial memory pages (default: 2)

  noble-core-cli.mjs register <file.ncore> --register-store <DIR> --out-dir <DIR> --olean-dir <DIR>
    --expected-dest-store-blake3 <HEX|absent>

  noble-core-cli.mjs lower <file.ncore> [--callee-store <DIR>] [--callee-hash <name=hex>] [--out <file.nssa>]`);
}

if (import.meta.main) {
  try {
    const opts = parseCliArgs(process.argv);
    if (opts.cmd === "help") {
      printUsage();
      process.exit(0);
    }
    if (!opts.corePath) {
      throw new NobleCoreCliError("E_CLI_USAGE", "args", "Missing input .ncore file path");
    }

    if (opts.cmd === "lower") {
      const merged = {};
      if (opts.calleeStoreDir) Object.assign(merged, loadCalleeStoreHashes(opts.calleeStoreDir).hashMap);
      Object.assign(merged, opts.calleeHashMap);
      const src = fs.readFileSync(path.resolve(opts.corePath), "utf8");
      const comp = compileNobleCoreWithImports(src, merged);
      if (opts.outFile) {
        fs.mkdirSync(path.dirname(path.resolve(opts.outFile)), { recursive: true });
        fs.writeFileSync(opts.outFile, comp.nssa, "utf8");
      } else {
        process.stdout.write(comp.nssa);
      }
      process.exit(0);
    }

    if (opts.cmd === "register") {
      if (!opts.registerStoreDir || !opts.outDir || !opts.oleanDir) {
        throw new NobleCoreCliError(
          "E_CLI_USAGE",
          "args",
          "register requires --register-store <DIR>, --out-dir <DIR>, and --olean-dir <DIR>"
        );
      }
      const res = registerCoreCallee({
        corePath: opts.corePath,
        storeDir: opts.registerStoreDir,
        expectedDestStoreBlake3: opts.expectedDestStoreBlake3,
        outDir: opts.outDir,
        oleanDir: opts.oleanDir,
        requirePinnedOleans: opts.requirePinnedOleans,
        expectedOleanBlake3: opts.expectedOleanBlake3,
        calleeHashMap: opts.calleeHashMap,
      });
      console.log(
        JSON.stringify(
          {
            fn_name: res.compile.fnName,
            core_blake3: res.compile.coreSourceBlake3,
            nssa_blake3: res.compile.nssaBlake3,
            raw_text_blake3: res.rawTextBlake3,
            store_index_blake3: res.storeIndexBlake3,
            x86_64_text_bytes: res.lower.json.artifact.linked_text_len,
            pcc_verified: res.pcc.json.verified,
          },
          null,
          2
        )
      );
      process.exit(0);
    }

    // Default: `build` dual-target
    if (!opts.outDir) {
      throw new NobleCoreCliError("E_CLI_USAGE", "args", "build requires --out-dir <DIR>");
    }
    const built = buildDualTarget({
      corePath: opts.corePath,
      calleeStoreDir: opts.calleeStoreDir,
      expectedCalleeStoreBlake3: opts.expectedCalleeStoreBlake3,
      allowUnpinnedCalleeStore: opts.allowUnpinnedCalleeStore,
      calleeHashMap: opts.calleeHashMap,
      calleeNssaMap: opts.calleeNssaMap,
      outDir: opts.outDir,
      oleanDir: opts.oleanDir,
      requirePinnedOleans: opts.requirePinnedOleans,
      expectedOleanBlake3: opts.expectedOleanBlake3,
      verifyIndependentKernel: opts.verifyIndependentKernel,
      memoryMinPages: opts.memoryMinPages,
    });
    console.log(JSON.stringify(built.manifest, null, 2));
  } catch (err) {
    console.error(
      JSON.stringify(
        {
          status: "error",
          error_code: err?.code || "E_CLI_ERROR",
          stage: err?.stage || "cli",
          message: err?.message || String(err),
        },
        null,
        2
      )
    );
    process.exit(1);
  }
}
