#!/usr/bin/env bun
/**
 * Machine-Verified TCB Rule Ledger, Bedrock LOC Firewall & Declared tcb.lock Gate.
 * Zero external dependencies. Fail-closed (exit 1 on any missing symbol/test, LOC ratchet
 * regression, Cargo.lock / Cargo.toml drift, forbidden TCB dependency, pinned toolchain drift,
 * or host-local path leak).
 */

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, "..");

const LEDGER_REL = "docs/tcb-rule-ledger.json";
const LOCK_REL = "docs/tcb.lock";
const CARGO_LOCK_REL = "Cargo.lock";

const VALID_SEVERITIES = new Set(["P0_SOUNDNESS", "P1_ISOLATION", "P2_HYGIENE"]);
const HOST_LOCAL_PATH_PATTERNS = ["/" + "home/", "/" + "Users/", "/" + "tmp/"];

const errors = [];
const fileCache = new Map();

function fail(msg) {
  errors.push(msg);
}

function escapeRegExp(s) {
  return s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
}

function resolveRepoFile(relPath) {
  if (typeof relPath !== "string" || relPath.length === 0 || path.isAbsolute(relPath)) {
    return null;
  }
  const abs = path.resolve(REPO_ROOT, relPath);
  const relCheck = path.relative(REPO_ROOT, abs);
  if (relCheck.startsWith("..") || path.isAbsolute(relCheck)) {
    return null;
  }
  return abs;
}

function readRepoFile(relPath) {
  if (fileCache.has(relPath)) {
    return fileCache.get(relPath);
  }
  const abs = resolveRepoFile(relPath);
  if (!abs || !fs.existsSync(abs) || !fs.statSync(abs).isFile()) {
    return null;
  }
  const text = fs.readFileSync(abs, "utf8");
  fileCache.set(relPath, text);
  return text;
}

function checkNoHostLocalPaths(relPath, rawText) {
  for (const pat of HOST_LOCAL_PATH_PATTERNS) {
    if (rawText.includes(pat)) {
      fail(`${relPath}: contains forbidden host-local path substring "${pat}"`);
    }
  }
}

/**
 * Exact Rust-aware comment/string/raw-string/char-literal + #[cfg(test)]-excluding
 * production LOC counter matching scripts/check-tcb-hygiene.sh bit-for-bit.
 */
function countProdLoc(src) {
  const n = src.length;
  const codeChars = Array.from(src);
  let i = 0;

  const isAlnumOrUnderscore = (ch) =>
    (ch >= "a" && ch <= "z") ||
    (ch >= "A" && ch <= "Z") ||
    (ch >= "0" && ch <= "9") ||
    ch === "_";

  while (i < n) {
    const ch = src[i];
    if (ch === "/" && i + 1 < n && src[i + 1] === "/") {
      while (i < n && src[i] !== "\n") {
        codeChars[i] = " ";
        i += 1;
      }
      continue;
    }
    if (ch === "/" && i + 1 < n && src[i + 1] === "*") {
      let depth = 1;
      codeChars[i] = " ";
      codeChars[i + 1] = " ";
      i += 2;
      while (i < n && depth > 0) {
        if (src[i] === "/" && i + 1 < n && src[i + 1] === "*") {
          depth += 1;
          codeChars[i] = " ";
          codeChars[i + 1] = " ";
          i += 2;
        } else if (src[i] === "*" && i + 1 < n && src[i + 1] === "/") {
          depth -= 1;
          codeChars[i] = " ";
          codeChars[i + 1] = " ";
          i += 2;
        } else {
          if (src[i] !== "\n") {
            codeChars[i] = " ";
          }
          i += 1;
        }
      }
      continue;
    }
    if (ch === "r" || (ch === "b" && i + 1 < n && src[i + 1] === "r")) {
      let j = i + (ch === "b" ? 2 : 1);
      let hashes = 0;
      while (j < n && src[j] === "#") {
        hashes += 1;
        j += 1;
      }
      if (j < n && src[j] === '"') {
        if (i === 0 || !isAlnumOrUnderscore(src[i - 1])) {
          for (let k = i; k <= j; k += 1) {
            codeChars[k] = " ";
          }
          i = j + 1;
          const endSeq = '"' + "#".repeat(hashes);
          const endPos = src.indexOf(endSeq, i);
          const stop = endPos === -1 ? n : endPos + endSeq.length;
          for (let k = i; k < stop; k += 1) {
            if (src[k] !== "\n") {
              codeChars[k] = " ";
            }
          }
          i = stop;
          continue;
        }
      }
    }
    if (ch === '"') {
      codeChars[i] = " ";
      i += 1;
      while (i < n) {
        const c = src[i];
        if (c === "\\" && i + 1 < n) {
          if (src[i] !== "\n") {
            codeChars[i] = " ";
          }
          if (src[i + 1] !== "\n") {
            codeChars[i + 1] = " ";
          }
          i += 2;
        } else if (c === '"') {
          codeChars[i] = " ";
          i += 1;
          break;
        } else {
          if (c !== "\n") {
            codeChars[i] = " ";
          }
          i += 1;
        }
      }
      continue;
    }
    if (ch === "'" && i + 2 < n) {
      if (src[i + 1] === "\\") {
        let k = i + 2;
        while (k < n && src[k] !== "\n" && src[k] !== "'") {
          k += 1;
        }
        if (k < n && src[k] === "'") {
          for (let m = i; m <= k; m += 1) {
            codeChars[m] = " ";
          }
          i = k + 1;
          continue;
        }
      } else if (src[i + 2] === "'") {
        codeChars[i] = " ";
        codeChars[i + 1] = " ";
        codeChars[i + 2] = " ";
        i += 3;
        continue;
      }
    }
    i += 1;
  }

  const splitLinesPy = (text) => {
    if (text.length === 0) return [];
    const stripped = text.endsWith("\r\n")
      ? text.slice(0, -2)
      : text.endsWith("\n") || text.endsWith("\r")
        ? text.slice(0, -1)
        : text;
    return stripped.split(/\r\n|\n|\r/);
  };

  const cleanLines = splitLinesPy(codeChars.join(""));
  const rawLines = splitLinesPy(src);
  const total = rawLines.length;
  let prod = 0;
  let inCfgTest = false;
  let awaitingItem = false;
  let braceDepth = 0;

  for (const clean of cleanLines) {
    const cs = clean.trim();
    if (!inCfgTest && !awaitingItem) {
      if (cs.startsWith("#[cfg(test)]")) {
        awaitingItem = true;
        continue;
      }
      prod += 1;
      continue;
    }
    let opens = 0;
    let closes = 0;
    for (let idx = 0; idx < clean.length; idx += 1) {
      if (clean[idx] === "{") opens += 1;
      else if (clean[idx] === "}") closes += 1;
    }
    if (awaitingItem) {
      if (opens > 0) {
        inCfgTest = true;
        awaitingItem = false;
        braceDepth = opens - closes;
        if (braceDepth <= 0) {
          inCfgTest = false;
          braceDepth = 0;
        }
      } else if (cs.endsWith(";")) {
        awaitingItem = false;
      }
    } else if (inCfgTest) {
      braceDepth += opens - closes;
      if (braceDepth <= 0) {
        inCfgTest = false;
        braceDepth = 0;
      }
    }
  }
  return { total, prod };
}

function symbolExistsInFile(relPath, content, symbol) {
  const esc = escapeRegExp(symbol);
  if (relPath.endsWith(".rs")) {
    const re = new RegExp(
      `(^|\\n)\\s*(?:pub(?:\\s*\\([^)]*\\))?\\s+)?(?:const\\s+|async\\s+|unsafe\\s+)?(?:fn|struct|enum|const|type|trait|mod|static)\\s+${esc}\\b`
    );
    return re.test(content);
  }
  if (relPath.endsWith(".lean")) {
    const re = new RegExp(
      `(^|\\n)\\s*(?:@\\[[^\\]]*\\]\\s*)*(?:private\\s+|protected\\s+|noncomputable\\s+)?(?:def|theorem|lemma|structure|inductive|abbrev|axiom|opaque)\\s+(?:[A-Za-z0-9_]+\\.)?${esc}\\b`
    );
    return re.test(content);
  }
  return new RegExp(`\\b${esc}\\b`).test(content);
}

function testExistsInFile(relPath, content, testName) {
  const esc = escapeRegExp(testName);
  if (relPath.endsWith(".rs")) {
    const fnRe = new RegExp(`(^|\\n)\\s*(?:async\\s+)?fn\\s+${esc}\\s*\\(`);
    return fnRe.test(content) && content.includes("#[test]");
  }
  if (relPath.endsWith(".lean")) {
    const thmRe = new RegExp(
      `(^|\\n)\\s*(?:@\\[[^\\]]*\\]\\s*)*(?:private\\s+|protected\\s+)?(?:theorem|lemma|def)\\s+(?:[A-Za-z0-9_]+\\.)?${esc}\\b`
    );
    return thmRe.test(content);
  }
  return new RegExp(`\\b${esc}\\b`).test(content);
}

function parseAllCargoDependencies(tomlText) {
  const lines = tomlText.split(/\r?\n/);
  let inDeps = false;
  const deps = [];
  for (const rawLine of lines) {
    const trimmed = rawLine.trim();
    if (trimmed.startsWith("[")) {
      inDeps =
        trimmed === "[dependencies]" ||
        trimmed === "[dev-dependencies]" ||
        trimmed === "[build-dependencies]" ||
        /^\[target\..*\.(?:dev-|build-)?dependencies\]$/.test(trimmed);
      continue;
    }
    if (!inDeps || trimmed.length === 0 || trimmed.startsWith("#")) {
      continue;
    }
    const eqIdx = trimmed.indexOf("=");
    const dotIdx = trimmed.indexOf(".");
    let cut = trimmed.length;
    if (eqIdx !== -1 && eqIdx < cut) cut = eqIdx;
    if (dotIdx !== -1 && dotIdx < cut) cut = dotIdx;
    const depName = trimmed.slice(0, cut).trim();
    if (depName.length > 0) {
      deps.push(depName);
    }
  }
  return deps;
}

function parseCargoDependenciesSection(tomlText) {
  const lines = tomlText.split(/\r?\n/);
  let inDeps = false;
  const deps = [];
  for (const rawLine of lines) {
    const trimmed = rawLine.trim();
    if (trimmed.startsWith("[")) {
      inDeps =
        trimmed === "[dependencies]" ||
        trimmed === "[build-dependencies]" ||
        /^\[target\..*\.(?:build-)?dependencies\]$/.test(trimmed);
      continue;
    }
    if (!inDeps || trimmed.length === 0 || trimmed.startsWith("#")) {
      continue;
    }
    const eqIdx = trimmed.indexOf("=");
    const dotIdx = trimmed.indexOf(".");
    let cut = trimmed.length;
    if (eqIdx !== -1 && eqIdx < cut) cut = eqIdx;
    if (dotIdx !== -1 && dotIdx < cut) cut = dotIdx;
    const depName = trimmed.slice(0, cut).trim();
    if (depName.length > 0) {
      deps.push(depName);
    }
  }
  return deps;
}

function parseCargoLockPackages(lockText) {
  const packages = [];
  const blocks = lockText.split(/^\[\[package\]\]\s*$/m).slice(1);
  for (const block of blocks) {
    const nameMatch = block.match(/^name\s*=\s*"([^"]+)"/m);
    const versionMatch = block.match(/^version\s*=\s*"([^"]+)"/m);
    const checksumMatch = block.match(/^checksum\s*=\s*"([^"]+)"/m);
    const sourceMatch = block.match(/^source\s*=\s*"([^"]+)"/m);
    if (!nameMatch || !versionMatch) continue;
    const deps = [];
    const depsMatch = block.match(/^dependencies\s*=\s*\[([\s\S]*?)\]/m);
    if (depsMatch) {
      const strRe = /"([^"]+)"/g;
      let m;
      while ((m = strRe.exec(depsMatch[1])) !== null) {
        const parts = m[1].split(/\s+/);
        deps.push({ name: parts[0], version: parts[1] ?? null });
      }
    }
    packages.push({
      name: nameMatch[1],
      version: versionMatch[1],
      checksum: checksumMatch ? checksumMatch[1] : null,
      source: sourceMatch ? sourceMatch[1] : null,
      dependencies: deps,
    });
  }
  return packages;
}

function extractRustConstString(src, constName) {
  const esc = escapeRegExp(constName);
  const re = new RegExp(`pub\\s+const\\s+${esc}\\s*:\\s*&str\\s*=\\s*"([^"]+)"\\s*;`, "m");
  const m = src.match(re);
  return m ? m[1] : null;
}

function extractRustConstInt(src, constName) {
  const esc = escapeRegExp(constName);
  const re = new RegExp(`pub\\s+const\\s+${esc}\\s*:\\s*(?:u32|u64|usize)\\s*=\\s*([^;]+);`, "m");
  const m = src.match(re);
  if (!m) return null;
  const raw = m[1].trim().replace(/_/g, "");
  if (raw.startsWith("0x") || raw.startsWith("0X")) {
    return Number.parseInt(raw.slice(2), 16);
  }
  return Number.parseInt(raw, 10);
}

// ============================================================================
// 1. Load & Check Host-Local Path Hygiene
// ============================================================================

const ledgerRaw = readRepoFile(LEDGER_REL);
if (ledgerRaw === null) {
  fail(`missing required file ${LEDGER_REL}`);
} else {
  checkNoHostLocalPaths(LEDGER_REL, ledgerRaw);
}

const lockRaw = readRepoFile(LOCK_REL);
if (lockRaw === null) {
  fail(`missing required file ${LOCK_REL}`);
} else {
  checkNoHostLocalPaths(LOCK_REL, lockRaw);
}

let ledger = null;
let tcbLock = null;
if (ledgerRaw !== null) {
  try {
    ledger = JSON.parse(ledgerRaw);
  } catch (e) {
    fail(`${LEDGER_REL}: invalid JSON: ${e.message}`);
  }
}
if (lockRaw !== null) {
  try {
    tcbLock = JSON.parse(lockRaw);
  } catch (e) {
    fail(`${LOCK_REL}: invalid JSON: ${e.message}`);
  }
}

// ============================================================================
// 2. Verify docs/tcb-rule-ledger.json Rules & Bedrock LOC Firewalls
// ============================================================================

let rulesVerified = 0;
let symbolsVerified = 0;
let testsVerified = 0;
let bedrockFilesChecked = 0;
let bedrockTotalProdLoc = 0;

if (ledger !== null) {
  if (ledger.schema !== "noble-tcb-rule-ledger/v1") {
    fail(`${LEDGER_REL}: expected schema "noble-tcb-rule-ledger/v1", got ${JSON.stringify(ledger.schema)}`);
  }
  if (!Array.isArray(ledger.rules) || ledger.rules.length !== 31) {
    fail(`${LEDGER_REL}: expected exactly 31 rules, got ${Array.isArray(ledger.rules) ? ledger.rules.length : typeof ledger.rules}`);
  } else {
    const seenRuleIds = new Set();
    for (const rule of ledger.rules) {
      if (!rule || typeof rule.rule_id !== "string" || rule.rule_id.length === 0) {
        fail(`${LEDGER_REL}: rule missing valid string rule_id`);
        continue;
      }
      if (seenRuleIds.has(rule.rule_id)) {
        fail(`${LEDGER_REL}: duplicate rule_id "${rule.rule_id}"`);
      }
      seenRuleIds.add(rule.rule_id);
      if (typeof rule.title !== "string" || rule.title.trim().length === 0) {
        fail(`${LEDGER_REL}: rule ${rule.rule_id} missing non-empty title`);
      }
      if (!VALID_SEVERITIES.has(rule.severity)) {
        fail(`${LEDGER_REL}: rule ${rule.rule_id} has invalid severity "${rule.severity}"`);
      }

      if (!Array.isArray(rule.enforced_in) || rule.enforced_in.length === 0) {
        fail(`${LEDGER_REL}: rule ${rule.rule_id} must declare non-empty enforced_in`);
      } else {
        for (const entry of rule.enforced_in) {
          const text = readRepoFile(entry?.path);
          if (text === null) {
            fail(`${LEDGER_REL}: rule ${rule.rule_id} enforced_in missing file "${entry?.path}"`);
            continue;
          }
          if (typeof entry.symbol !== "string" || !symbolExistsInFile(entry.path, text, entry.symbol)) {
            fail(`${LEDGER_REL}: rule ${rule.rule_id} symbol "${entry?.symbol}" not found in "${entry.path}"`);
          } else {
            symbolsVerified += 1;
          }
        }
      }

      for (const field of ["positive_tests", "negative_exploit_tests"]) {
        const arr = rule[field];
        if (!Array.isArray(arr) || arr.length === 0) {
          fail(`${LEDGER_REL}: rule ${rule.rule_id} must declare non-empty ${field}`);
          continue;
        }
        for (const entry of arr) {
          const text = readRepoFile(entry?.path);
          if (text === null) {
            fail(`${LEDGER_REL}: rule ${rule.rule_id} ${field} missing file "${entry?.path}"`);
            continue;
          }
          if (typeof entry.test_name !== "string" || !testExistsInFile(entry.path, text, entry.test_name)) {
            fail(`${LEDGER_REL}: rule ${rule.rule_id} ${field} test_name "${entry?.test_name}" not found in "${entry.path}"`);
          } else {
            testsVerified += 1;
          }
        }
      }
      rulesVerified += 1;
    }
  }

  if (!Array.isArray(ledger.bedrock_loc_firewalls) || ledger.bedrock_loc_firewalls.length === 0) {
    fail(`${LEDGER_REL}: missing non-empty bedrock_loc_firewalls array`);
  } else {
    const seenPaths = new Set();
    for (const fw of ledger.bedrock_loc_firewalls) {
      if (!fw || typeof fw.path !== "string" || !Number.isInteger(fw.max_prod_loc) || fw.max_prod_loc <= 0) {
        fail(`${LEDGER_REL}: invalid bedrock_loc_firewalls entry ${JSON.stringify(fw)}`);
        continue;
      }
      if (seenPaths.has(fw.path)) {
        fail(`${LEDGER_REL}: duplicate bedrock_loc_firewalls path "${fw.path}"`);
      }
      seenPaths.add(fw.path);
      const text = readRepoFile(fw.path);
      if (text === null) {
        fail(`${LEDGER_REL}: bedrock firewall file missing: "${fw.path}"`);
        continue;
      }
      const { prod } = countProdLoc(text);
      bedrockTotalProdLoc += prod;
      if (prod > fw.max_prod_loc) {
        fail(
          `${LEDGER_REL}: bedrock LOC firewall breached for ${fw.path}: prod_loc=${prod} > max_prod_loc=${fw.max_prod_loc}`
        );
      } else {
        bedrockFilesChecked += 1;
      }
    }
  }
  let leanMinimalDefsChecked = 0;
  let leanMinimalDefsTotalLoc = 0;
  if (Array.isArray(ledger.lean_minimal_defs_firewalls)) {
    for (const lfw of ledger.lean_minimal_defs_firewalls) {
      if (!lfw || typeof lfw.path !== "string" || !Number.isInteger(lfw.max_loc) || lfw.max_loc <= 0) {
        fail(`${LEDGER_REL}: invalid lean_minimal_defs_firewalls entry ${JSON.stringify(lfw)}`);
        continue;
      }
      const text = readRepoFile(lfw.path);
      if (text === null) {
        fail(`${LEDGER_REL}: lean minimal defs firewall file missing: "${lfw.path}"`);
        continue;
      }
      const lines = text.split(/\r?\n/);
      if (lines.length > 0 && lines[lines.length - 1] === "") lines.pop();
      const loc = lines.length;
      leanMinimalDefsTotalLoc += loc;
      if (loc > lfw.max_loc) {
        fail(`${LEDGER_REL}: lean minimal defs LOC firewall breached for ${lfw.path}: loc=${loc} > max_loc=${lfw.max_loc}`);
      } else {
        leanMinimalDefsChecked += 1;
      }
      if (lfw.zero_local_imports === true) {
        for (const line of lines) {
          if (/^import\s+/.test(line.trim())) {
            fail(`${LEDGER_REL}: ${lfw.path} declares forbidden import "${line.trim()}" (zero_local_imports=true)`);
          }
        }
      }
    }
  }
  ledger._leanMinimalDefsChecked = leanMinimalDefsChecked;
  ledger._leanMinimalDefsTotalLoc = leanMinimalDefsTotalLoc;
}

// ============================================================================
// 3. Verify docs/tcb.lock Against Cargo.lock, Cargo.toml & Pinned Constants
// ============================================================================

let tcbLockVerified = false;
const tcbLockErrorsBefore = errors.length;

if (tcbLock !== null) {
  if (tcbLock.schema !== "noble-tcb-lock/v1") {
    fail(`${LOCK_REL}: expected schema "noble-tcb-lock/v1", got ${JSON.stringify(tcbLock.schema)}`);
  }

  const forbiddenDeps = new Set(Array.isArray(tcbLock.forbidden_transitive_deps) ? tcbLock.forbidden_transitive_deps : []);
  if (forbiddenDeps.size === 0) {
    fail(`${LOCK_REL}: forbidden_transitive_deps must be non-empty`);
  }

  const workspaceCrates = new Map();
  if (!Array.isArray(tcbLock.workspace_tcb_crates) || tcbLock.workspace_tcb_crates.length === 0) {
    fail(`${LOCK_REL}: workspace_tcb_crates must be non-empty`);
  } else {
    for (const wc of tcbLock.workspace_tcb_crates) {
      workspaceCrates.set(wc.name, wc);
      const manifestText = readRepoFile(wc.manifest_path);
      if (manifestText === null) {
        fail(`${LOCK_REL}: missing workspace manifest ${wc.manifest_path}`);
      } else {
        const allManifestDeps = parseAllCargoDependencies(manifestText);
        for (const forb of forbiddenDeps) {
          const under = forb.replace(/-/g, "_");
          if (allManifestDeps.includes(forb) || allManifestDeps.includes(under)) {
            fail(`${LOCK_REL}: forbidden dependency "${forb}" found in ${wc.manifest_path}`);
          }
        }
        const actualDeps = parseCargoDependenciesSection(manifestText);
        const expectedDeps = new Set([
          ...(wc.direct_workspace_deps ?? []),
          ...(wc.direct_external_deps ?? []),
        ]);
        for (const dep of actualDeps) {
          if (!expectedDeps.has(dep)) {
            fail(`${LOCK_REL}: undeclared dependency "${dep}" in ${wc.manifest_path}`);
          }
        }
        for (const exp of expectedDeps) {
          if (!actualDeps.includes(exp)) {
            fail(`${LOCK_REL}: declared dependency "${exp}" missing from ${wc.manifest_path}`);
          }
        }
      }
      if (wc.forbid_unsafe_code !== true) {
        fail(`${LOCK_REL}: workspace TCB crate "${wc.name}" must enforce forbid_unsafe_code: true`);
      }
      for (const rf of wc.root_files ?? []) {
        const rootText = readRepoFile(rf);
        if (rootText === null) {
          fail(`${LOCK_REL}: missing crate root file ${rf}`);
        } else if (!rootText.includes("#![forbid(unsafe_code)]")) {
          fail(`${LOCK_REL}: missing #![forbid(unsafe_code)] in ${rf}`);
        }
      }
    }
  }

  const cargoLockText = readRepoFile(CARGO_LOCK_REL);
  if (cargoLockText === null) {
    fail(`missing ${CARGO_LOCK_REL}`);
  } else {
    const lockPkgs = parseCargoLockPackages(cargoLockText);
    const byName = new Map();
    for (const pkg of lockPkgs) {
      if (!byName.has(pkg.name)) byName.set(pkg.name, []);
      byName.get(pkg.name).push(pkg);
    }

    const allowedExternal = new Map();
    if (!Array.isArray(tcbLock.allowed_external_crates) || tcbLock.allowed_external_crates.length === 0) {
      fail(`${LOCK_REL}: allowed_external_crates must be non-empty`);
    } else {
      for (const ext of tcbLock.allowed_external_crates) {
        allowedExternal.set(ext.name, ext);
        const matches = byName.get(ext.name) ?? [];
        const matched = matches.find((p) => p.version === ext.version);
        if (!matched) {
          const foundVers = matches.map((p) => p.version).join(", ") || "none";
          fail(
            `${LOCK_REL}: external crate "${ext.name}@${ext.version}" drifted from ${CARGO_LOCK_REL} (found: ${foundVers})`
          );
        } else if (ext.checksum && matched.checksum !== ext.checksum) {
          fail(
            `${LOCK_REL}: external crate "${ext.name}@${ext.version}" checksum drifted from ${CARGO_LOCK_REL}`
          );
        }
      }
    }

    // Walk full transitive Cargo.lock closure of noble-pcc and noble-witness-check.
    const queue = [
      { name: "noble-pcc", version: null },
      { name: "noble-witness-check", version: null },
    ];
    const visited = new Set();
    while (queue.length > 0) {
      const cur = queue.shift();
      const candidates = byName.get(cur.name) ?? [];
      if (candidates.length === 0) {
        fail(`${CARGO_LOCK_REL}: package "${cur.name}" not found during transitive closure walk`);
        continue;
      }
      let pkg = null;
      if (cur.version) {
        pkg = candidates.find((p) => p.version === cur.version) ?? null;
        if (!pkg) {
          fail(`${CARGO_LOCK_REL}: package "${cur.name}@${cur.version}" not found during transitive closure walk`);
          continue;
        }
      } else if (candidates.length === 1) {
        pkg = candidates[0];
      } else if (allowedExternal.has(cur.name)) {
        const expectedVer = allowedExternal.get(cur.name).version;
        pkg = candidates.find((p) => p.version === expectedVer) ?? null;
        if (!pkg) {
          fail(`${CARGO_LOCK_REL}: package "${cur.name}@${expectedVer}" not found among multiple candidates`);
          continue;
        }
      } else {
        fail(`${CARGO_LOCK_REL}: ambiguous multiple versions for "${cur.name}" without explicit version`);
        continue;
      }
      const visitKey = `${pkg.name}@${pkg.version}`;
      if (visited.has(visitKey)) continue;
      visited.add(visitKey);
      for (const dep of pkg.dependencies) {
        if (forbiddenDeps.has(dep.name)) {
          fail(`${LOCK_REL}: forbidden transitive dependency "${dep.name}" reachable from "${visitKey}" in ${CARGO_LOCK_REL}`);
          continue;
        }
        if (workspaceCrates.has(dep.name)) {
          queue.push({ name: dep.name, version: dep.version });
          continue;
        }
        const decl = allowedExternal.get(dep.name);
        if (!decl) {
          fail(`${LOCK_REL}: undeclared transitive external crate "${dep.name}" reachable from "${visitKey}" in ${CARGO_LOCK_REL}`);
          continue;
        }
        if (dep.version && dep.version !== decl.version) {
          fail(`${LOCK_REL}: transitive dep "${dep.name}" version "${dep.version}" disagrees with declared "${decl.version}"`);
        }
        queue.push({ name: dep.name, version: dep.version ?? decl.version });
      }
    }
  }

  // Verify pinned toolchain constants directly against Rust TCB sources.
  const tc = tcbLock.pinned_toolchain;
  const pccElfSrc = readRepoFile("crates/noble-pcc/src/pcc_elf/toolchain.rs");
  const custodySrc = readRepoFile("crates/noble-pcc/src/release/custody.rs");
  const optbSrc = readRepoFile("crates/noble-pcc/src/release/option_b_sandbox.rs");
  const lmsSrc = readRepoFile("crates/noble-pcc/src/pqc_lms.rs");

  if (!tc || !pccElfSrc || !custodySrc || !optbSrc || !lmsSrc) {
    fail(`${LOCK_REL}: missing pinned_toolchain section or TCB Rust source files`);
  } else {
    const pccElfStrConsts = [
      "PINNED_LEAN_435_STORE_PREFIX",
      "PINNED_LEAN_435_BINARY_SHA256",
      "PINNED_LIBLEANSHARED_435_SHA256",
      "PINNED_LIBINIT_SHARED_435_SHA256",
      "PINNED_LEANEXPORT_435_SHA256",
      "PINNED_NANODA_435_SHA256",
      "PINNED_CON_RON_435_SHA256",
      "PINNED_LEANCHECKER_PARANOID_435_SHA256",
    ];
    for (const cName of pccElfStrConsts) {
      const actual = extractRustConstString(pccElfSrc, cName);
      if (actual === null || actual !== tc[cName]) {
        fail(`${LOCK_REL}: pinned_toolchain.${cName} drifted from crates/noble-pcc/src/pcc_elf/toolchain.rs`);
      }
    }

    const actualStack = extractRustConstInt(custodySrc, "RELEASE_NANODA_STACK_BYTES");
    if (actualStack !== 8388608 || tc.STRICT_NANODA_STACK_BYTES !== actualStack) {
      fail(`${LOCK_REL}: STRICT_NANODA_STACK_BYTES drifted from RELEASE_NANODA_STACK_BYTES (${actualStack})`);
    }
    const actualTrustModel = extractRustConstString(custodySrc, "RELEASE_TRUST_MODEL");
    if (actualTrustModel === null || tc.RELEASE_TRUST_MODEL !== actualTrustModel) {
      fail(`${LOCK_REL}: RELEASE_TRUST_MODEL drifted from crates/noble-pcc/src/release/custody.rs`);
    }

    const actualLmsLabel = extractRustConstString(lmsSrc, "LMS_ALGORITHM_LABEL");
    if (actualLmsLabel === null || tc.LMS_ALGORITHM_LABEL !== actualLmsLabel) {
      fail(`${LOCK_REL}: LMS_ALGORITHM_LABEL drifted from crates/noble-pcc/src/pqc_lms.rs`);
    }
    for (const intConst of ["LMS_SHAKE_M32_H5", "LMOTS_SHAKE_N32_W8", "LMS_PUBKEY_BYTES", "LMS_SIGNATURE_BYTES"]) {
      const actualInt = extractRustConstInt(lmsSrc, intConst);
      if (actualInt === null || tc[intConst] !== actualInt) {
        fail(`${LOCK_REL}: pinned_toolchain.${intConst} drifted from crates/noble-pcc/src/pqc_lms.rs (${actualInt})`);
      }
    }

    if (!Array.isArray(tc.permitted_axioms) || tc.permitted_axioms.length !== 3) {
      fail(`${LOCK_REL}: pinned_toolchain.permitted_axioms must list exactly 3 axioms`);
    } else {
      const expectedAxiomOrder = ["propext", "Classical.choice", "Quot.sound"];
      for (let idx = 0; idx < expectedAxiomOrder.length; idx += 1) {
        const entry = tc.permitted_axioms[idx];
        const expectedName = expectedAxiomOrder[idx];
        if (!entry || entry.axiom !== expectedName) {
          fail(`${LOCK_REL}: permitted_axioms[${idx}] expected "${expectedName}", got ${JSON.stringify(entry?.axiom)}`);
          continue;
        }
        const pairRe = new RegExp(
          `\\("${escapeRegExp(entry.axiom)}"\\s*,\\s*"${escapeRegExp(entry.merkle_pin_blake3)}"\\)`
        );
        if (!pairRe.test(optbSrc)) {
          fail(
            `${LOCK_REL}: permitted axiom pin ("${entry.axiom}", "${entry.merkle_pin_blake3}") not found in crates/noble-pcc/src/release/option_b_sandbox.rs`
          );
        }
      }
    }
  }

  tcbLockVerified = errors.length === tcbLockErrorsBefore;
}

// ============================================================================
// 4. Emit Crisp JSON Summary & Exit
// ============================================================================

if (errors.length > 0) {
  console.error(
    JSON.stringify(
      {
        status: "failed",
        error_count: errors.length,
        errors,
      },
      null,
      2
    )
  );
  process.exit(1);
}

console.log(
  JSON.stringify({
    status: "passed",
    rules_verified: rulesVerified,
    symbols_verified: symbolsVerified,
    tests_verified: testsVerified,
    bedrock_files_checked: bedrockFilesChecked,
    bedrock_total_prod_loc: bedrockTotalProdLoc,
    lean_minimal_defs_checked: ledger?._leanMinimalDefsChecked ?? 0,
    lean_minimal_defs_total_loc: ledger?._leanMinimalDefsTotalLoc ?? 0,
    tcb_lock_verified: tcbLockVerified,
  })
);
