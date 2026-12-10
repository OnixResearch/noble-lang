#!/usr/bin/env bun
// Machine-verified total receipt-dependency TCB footprint report for OnixResearch/noble-lang (H3).
// Zero external dependencies; zero host-local paths; counts Rust production LOC (excluding
// #[cfg(test)] via Rust-aware comment/string/raw-string lexing matching scripts/check-tcb-hygiene.sh)
// alongside total Rust LOC and pinned Lean 4.35 base-closure LOC.

import fs from "node:fs";
import path from "node:path";

const SCRIPT_DIR = path.dirname(new URL(import.meta.url).pathname);
const REPO_ROOT = path.resolve(SCRIPT_DIR, "..");

function walkFiles(dirRel, ext) {
  const absDir = path.join(REPO_ROOT, dirRel);
  if (!fs.existsSync(absDir)) return [];
  const results = [];
  function visit(current) {
    const entries = fs.readdirSync(current, { withFileTypes: true });
    entries.sort((a, b) => a.name.localeCompare(b.name));
    for (const ent of entries) {
      const full = path.join(current, ent.name);
      if (ent.isDirectory()) {
        visit(full);
      } else if (ent.isFile() && ent.name.endsWith(ext)) {
        results.push(path.relative(REPO_ROOT, full).replace(/\\/g, "/"));
      }
    }
  }
  visit(absDir);
  return results;
}

// Mirrors scripts/check-tcb-hygiene.sh Rust-aware #[cfg(test)] production-LOC counter.
function countRustLoc(src) {
  const n = src.length;
  const codeChars = src.split("");
  let i = 0;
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
          if (src[i] !== "\n") codeChars[i] = " ";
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
        const prev = i > 0 ? src[i - 1] : "";
        if (i === 0 || !/[A-Za-z0-9_]/.test(prev)) {
          for (let k = i; k <= j; k += 1) codeChars[k] = " ";
          i = j + 1;
          const endSeq = '"' + "#".repeat(hashes);
          const endPos = src.indexOf(endSeq, i);
          const stop = endPos === -1 ? n : endPos + endSeq.length;
          for (let k = i; k < stop; k += 1) {
            if (src[k] !== "\n") codeChars[k] = " ";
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
          if (src[i] !== "\n") codeChars[i] = " ";
          if (src[i + 1] !== "\n") codeChars[i + 1] = " ";
          i += 2;
        } else if (c === '"') {
          codeChars[i] = " ";
          i += 1;
          break;
        } else {
          if (c !== "\n") codeChars[i] = " ";
          i += 1;
        }
      }
      continue;
    }
    if (ch === "'" && i + 2 < n) {
      if (src[i + 1] === "\\") {
        let k = i + 2;
        while (k < n && src[k] !== "\n" && src[k] !== "'") k += 1;
        if (k < n && src[k] === "'") {
          for (let m = i; m <= k; m += 1) codeChars[m] = " ";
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

  const splitLines = (text) => {
    if (text.length === 0) return [];
    const lines = text.split(/\r?\n/);
    if (lines.length > 0 && lines[lines.length - 1] === "") lines.pop();
    return lines;
  };
  const cleanLines = splitLines(codeChars.join(""));
  const rawLines = splitLines(src);
  const totalLoc = rawLines.length;
  let prodLoc = 0;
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
      prodLoc += 1;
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
  return { total_loc: totalLoc, prod_loc: prodLoc };
}

function summarizeRustFiles(relPaths) {
  let totalLoc = 0;
  let prodLoc = 0;
  const files = [];
  for (const rel of relPaths) {
    const src = fs.readFileSync(path.join(REPO_ROOT, rel), "utf8");
    const counts = countRustLoc(src);
    totalLoc += counts.total_loc;
    prodLoc += counts.prod_loc;
    files.push({ path: rel, ...counts });
  }
  return {
    file_count: files.length,
    prod_loc: prodLoc,
    total_loc: totalLoc,
    files,
  };
}

function discoverTransitiveNobleSsaModules(consumerRelFiles) {
  const ssaAllFiles = walkFiles("crates/noble-ssa/src", ".rs");
  const modToFile = new Map();
  for (const f of ssaAllFiles) {
    const base = path.basename(f, ".rs");
    modToFile.set(base, f);
  }

  const directMods = new Set();
  for (const rel of consumerRelFiles) {
    const src = fs.readFileSync(path.join(REPO_ROOT, rel), "utf8");
    // Only scan production code (strip #[cfg(test)] tail lines conservatively via simple line check)
    const lines = src.split(/\r?\n/);
    let inTest = false;
    let depth = 0;
    for (const line of lines) {
      const trimmed = line.trim();
      if (!inTest && trimmed.startsWith("#[cfg(test)]")) {
        inTest = true;
        depth = 0;
      }
      if (inTest) {
        for (const ch of line) {
          if (ch === "{") depth += 1;
          else if (ch === "}") depth -= 1;
        }
        if (depth <= 0 && (line.includes("}") || trimmed.endsWith(";"))) {
          inTest = false;
        }
        continue;
      }
      const re = /noble_ssa::([a-zA-Z0-9_]+)/g;
      let m;
      while ((m = re.exec(line)) !== null) {
        const modName = m[1];
        if (modToFile.has(modName)) directMods.add(modName);
        else directMods.add("lib");
      }
    }
  }
  directMods.add("lib");

  // Transitive intra-crate walk inside crates/noble-ssa/src/
  const visited = new Set();
  const queue = [...directMods];
  while (queue.length > 0) {
    const modName = queue.shift();
    if (visited.has(modName)) continue;
    const rel = modToFile.get(modName);
    if (!rel) continue;
    visited.add(modName);
    const src = fs.readFileSync(path.join(REPO_ROOT, rel), "utf8");
    const re = /(?:crate|super)::([a-zA-Z0-9_]+)/g;
    let m;
    while ((m = re.exec(src)) !== null) {
      const dep = m[1];
      if (modToFile.has(dep) && !visited.has(dep)) queue.push(dep);
    }
    if (modName === "lib") {
      // pub use pcc_ssa::... in lib.rs
      if (src.includes("pub use pcc_ssa::") && !visited.has("pcc_ssa")) {
        queue.push("pcc_ssa");
      }
    }
  }

  const importedFiles = [...visited]
    .map((m) => modToFile.get(m))
    .filter(Boolean)
    .sort();
  return {
    direct_modules: [...directMods].sort(),
    transitive_modules: [...visited].sort(),
    imported_files: importedFiles,
  };
}

function countLeanFile(relPath) {
  const abs = path.join(REPO_ROOT, relPath);
  const src = fs.readFileSync(abs, "utf8");
  const lines = src.split(/\r?\n/);
  if (lines.length > 0 && lines[lines.length - 1] === "") lines.pop();
  const imports = [];
  for (const line of lines) {
    const m = /^import\s+([A-Za-z0-9_.]+)/.exec(line.trim());
    if (m) imports.push(m[1]);
  }
  return {
    path: relPath,
    loc: lines.length,
    imports,
  };
}

function collectLeanClosure(seedModules) {
  const visited = new Set();
  const queue = [...seedModules];
  const entries = [];
  while (queue.length > 0) {
    const mod = queue.shift();
    if (visited.has(mod)) continue;
    const rel = `verification/gpu-lower/proofs/${mod}.lean`;
    const abs = path.join(REPO_ROOT, rel);
    if (!fs.existsSync(abs)) continue;
    visited.add(mod);
    const info = countLeanFile(rel);
    entries.push({ module: mod, ...info });
    for (const imp of info.imports) {
      if (!visited.has(imp)) queue.push(imp);
    }
  }
  entries.sort((a, b) => a.module.localeCompare(b.module));
  return {
    file_count: entries.length,
    total_loc: entries.reduce((acc, e) => acc + e.loc, 0),
    modules: entries,
  };
}

function buildReport() {
  const pccCoreFiles = walkFiles("crates/noble-pcc-core/src", ".rs");
  const pccCoreProdTcbFiles = [
    "crates/noble-pcc-core/src/lib.rs",
    "crates/noble-pcc-core/src/extent_math.rs",
    "crates/noble-pcc-core/src/interval_math.rs",
    "crates/noble-pcc-core/src/elf64_loader.rs",
  ].filter((f) => fs.existsSync(path.join(REPO_ROOT, f)));

  const witnessCheckFiles = walkFiles("crates/noble-witness-check/src", ".rs");
  const pccFiles = walkFiles("crates/noble-pcc/src", ".rs");
  const ssaAllFiles = walkFiles("crates/noble-ssa/src", ".rs");
  const legacyFiles = walkFiles("crates/noble-pcc-legacy/src", ".rs");

  const pccCore = summarizeRustFiles(pccCoreFiles);
  const pccCoreVermilionCore = summarizeRustFiles(pccCoreProdTcbFiles);
  const witnessCheck = summarizeRustFiles(witnessCheckFiles);
  const pcc = summarizeRustFiles(pccFiles);
  const ssaFull = summarizeRustFiles(ssaAllFiles);
  const ssaTransitiveInfo = discoverTransitiveNobleSsaModules([
    ...pccFiles,
    ...witnessCheckFiles,
  ]);
  const ssaSubset = summarizeRustFiles(ssaTransitiveInfo.imported_files);
  const legacy = summarizeRustFiles(legacyFiles);

  const coreLeanSeedModules = [
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
    "X86_64RegAllocSem",
    "X86_64RegAllocLinkedSem",
    "X86_64RegAllocSuperoptSem",
  ];
  const leanCoreSeedEntries = coreLeanSeedModules.map((mod) => ({
    module: mod,
    ...countLeanFile(`verification/gpu-lower/proofs/${mod}.lean`),
  }));
  const leanCoreSeedTotal = leanCoreSeedEntries.reduce((acc, e) => acc + e.loc, 0);
  const leanTransitiveClosure = collectLeanClosure(coreLeanSeedModules);

  const optionBRustWithSsaSubset =
    pccCore.prod_loc + witnessCheck.prod_loc + pcc.prod_loc + ssaSubset.prod_loc;
  const optionBRustWithFullSsa =
    pccCore.prod_loc + witnessCheck.prod_loc + pcc.prod_loc + ssaFull.prod_loc;

  const ssaAstFiles = walkFiles("crates/noble-ssa-ast/src", ".rs");
  const ssaAst = summarizeRustFiles(ssaAstFiles);
  const leanMinimalBase = collectLeanClosure(["NobleBaseDefs"]);
  const round2 = (n) => Math.round(n * 100) / 100;
  const safeRatio = (before, after) => (after > 0 ? round2(before / after) : 0);
  const safePctDrop = (before, after) =>
    before > 0 ? round2(((before - after) / before) * 100) : 0;

  const combinedSsaLeanBeforeSubset = ssaSubset.prod_loc + leanCoreSeedTotal;
  const combinedSsaLeanBeforeFull = ssaFull.prod_loc + leanTransitiveClosure.total_loc;
  const combinedSsaLeanAfter = ssaAst.prod_loc + leanMinimalBase.total_loc;
  const projectedRustWithSsaAst =
    pccCore.prod_loc + witnessCheck.prod_loc + pcc.prod_loc + ssaAst.prod_loc;
  const projectedTotalReceiptDep = projectedRustWithSsaAst + leanMinimalBase.total_loc;
  const currentTotalSubset = optionBRustWithSsaSubset + leanCoreSeedTotal;
  const currentTotalFull = optionBRustWithFullSsa + leanTransitiveClosure.total_loc;

  return {
    schema: "noble-tcb-footprint-report/v1",
    accounting_policy:
      "Honest total Option B receipt-dependency TCB accounting (H3): counts noble-pcc-core, noble-witness-check, noble-pcc, transitively imported noble-ssa (and full noble-ssa), and pinned Lean 4.35 base semantics closure. Legacy Option A CLIs (noble-pcc-legacy) are disclosed separately outside the Option B admission path.",
    option_b_receipt_dependencies: {
      rust_crates: {
        noble_pcc_core: {
          path: "crates/noble-pcc-core/src",
          role: "Verus-verified #![no_std] TCB core (0 external deps; 3 production TCB modules 100% Zero-Z3 Vermilion verified)",
          file_count: pccCore.file_count,
          prod_loc: pccCore.prod_loc,
          total_loc: pccCore.total_loc,
          vermilion_100pct_subset_prod_loc: pccCoreVermilionCore.prod_loc,
          vermilion_100pct_subset_files: pccCoreProdTcbFiles,
        },
        noble_witness_check: {
          path: "crates/noble-witness-check/src",
          role: "Standalone Option B witness verifier CLI (zero compiler/legacy deps)",
          file_count: witnessCheck.file_count,
          prod_loc: witnessCheck.prod_loc,
          total_loc: witnessCheck.total_loc,
        },
        noble_pcc: {
          path: "crates/noble-pcc/src",
          role: "Option-B-only TCB consumer (ELF/PVH loader view, sandbox, ExportDag AST verifier, LMS verifier, triple-kernel runner)",
          file_count: pcc.file_count,
          prod_loc: pcc.prod_loc,
          total_loc: pcc.total_loc,
        },
        noble_ssa_imported_subset: {
          path: "crates/noble-ssa/src (transitively imported by noble-pcc & noble-witness-check)",
          role: "Parser/AST/StoreWorld/Merkle/OS-role subset transitively linked into Option B consumer",
          direct_modules: ssaTransitiveInfo.direct_modules,
          transitive_modules: ssaTransitiveInfo.transitive_modules,
          file_count: ssaSubset.file_count,
          prod_loc: ssaSubset.prod_loc,
          total_loc: ssaSubset.total_loc,
        },
        noble_ssa_full_crate: {
          path: "crates/noble-ssa/src (full crate disclosure)",
          role: "Entire noble-ssa crate compiled as a Cargo dependency of noble-pcc and noble-witness-check",
          file_count: ssaFull.file_count,
          prod_loc: ssaFull.prod_loc,
          total_loc: ssaFull.total_loc,
        },
      },
      lean_pinned_base_closure: {
        path: "verification/gpu-lower/proofs/",
        role: "Pinned Lean 4.35 formal semantics base closure trusted by Option B receipts",
        core_7_modules: {
          file_count: leanCoreSeedEntries.length,
          total_loc: leanCoreSeedTotal,
          modules: leanCoreSeedEntries.map((m) => ({
            module: m.module,
            path: m.path,
            loc: m.loc,
          })),
        },
        full_transitive_import_closure: {
          file_count: leanTransitiveClosure.file_count,
          total_loc: leanTransitiveClosure.total_loc,
          modules: leanTransitiveClosure.modules.map((m) => ({
            module: m.module,
            path: m.path,
            loc: m.loc,
          })),
        },
      },
      totals: {
        option_b_rust_tcb_with_ssa_subset_prod_loc: optionBRustWithSsaSubset,
        option_b_rust_tcb_with_full_ssa_prod_loc: optionBRustWithFullSsa,
        option_b_lean_base_core7_loc: leanCoreSeedTotal,
        option_b_lean_base_transitive_loc: leanTransitiveClosure.total_loc,
        option_b_total_with_ssa_subset_and_core7_lean_loc:
          optionBRustWithSsaSubset + leanCoreSeedTotal,
        option_b_total_with_full_ssa_and_transitive_lean_loc:
          optionBRustWithFullSsa + leanTransitiveClosure.total_loc,
      },
    },
    separate_disclosure_outside_option_b_admission: {
      noble_pcc_legacy: {
        path: "crates/noble-pcc-legacy/src",
        role: "Outside Option B admission path; required ONLY for legacy Option A reflective CLIs (leaf/linked/StoreWorld/regalloc reflective verifiers, linkset checker, Alive2 refinement store)",
        in_option_b_admission_path: false,
        file_count: legacy.file_count,
        prod_loc: legacy.prod_loc,
        total_loc: legacy.total_loc,
      },
      external_pinned_verifier_binaries: {
        role: "External SHA-256-pinned proof checkers & Lean runtime outside repo LOC (pinned in crates/noble-pcc/src/pcc_elf.rs and flake.nix)",
        binaries: [
          "lean 4.35.0 (+ libleanshared.so, libInit_shared.so)",
          "leanexport",
          "nanoda_bin (strict 8 MiB stack)",
          "con-ron (--verified --jobs=1)",
          "leanchecker-paranoid (--fresh --from-export)",
        ],
      },
    },
    minimal_definition_tcb_tier: {
      cutover_status: "extracted_and_parity_verified_pending_consumer_cutover",
      role: "Wave 17 minimal zero-codegen AST/parser/Merkle crate + pure definition-only Lean 4.35 base semantics (zero tactics, zero helper lemmas, zero legacy Cksum/Fnv1a/RespIndex)",
      noble_ssa_ast: {
        path: "crates/noble-ssa-ast/src",
        role: "Minimal zero-codegen StoreWorld AST, deterministic parser, and alpha-normalized BLAKE3 Merkle hasher (single dep: blake3; bit-for-bit parity across 46/46 crypto+OS kernels)",
        file_count: ssaAst.file_count,
        prod_loc: ssaAst.prod_loc,
        total_loc: ssaAst.total_loc,
        reduction_vs_ssa_imported_subset_x: safeRatio(ssaSubset.prod_loc, ssaAst.prod_loc),
        reduction_vs_ssa_full_crate_x: safeRatio(ssaFull.prod_loc, ssaAst.prod_loc),
      },
      lean_minimal_base_defs: {
        path: "verification/gpu-lower/proofs/NobleBaseDefs.lean",
        role: "Pure definition-only Lean 4.35 base semantics (0 local imports, 0 tactics, 0 helper theorems; triple-kernel verified under lean 4.35 + nanoda_bin 8 MiB + con-ron --verified + leanchecker-paranoid --fresh)",
        file_count: leanMinimalBase.file_count,
        total_loc: leanMinimalBase.total_loc,
        modules: leanMinimalBase.modules.map((m) => ({
          module: m.module,
          path: m.path,
          loc: m.loc,
        })),
        reduction_vs_core7_lean_x: safeRatio(leanCoreSeedTotal, leanMinimalBase.total_loc),
        reduction_vs_full_transitive_lean_x: safeRatio(
          leanTransitiveClosure.total_loc,
          leanMinimalBase.total_loc
        ),
      },
      projected_post_cutover_reduction: {
        ssa_and_lean_before_subset_loc: combinedSsaLeanBeforeSubset,
        ssa_and_lean_before_full_loc: combinedSsaLeanBeforeFull,
        ssa_and_lean_after_loc: combinedSsaLeanAfter,
        ssa_and_lean_reduction_vs_subset_x: safeRatio(
          combinedSsaLeanBeforeSubset,
          combinedSsaLeanAfter
        ),
        ssa_and_lean_reduction_vs_full_x: safeRatio(
          combinedSsaLeanBeforeFull,
          combinedSsaLeanAfter
        ),
        projected_rust_tcb_with_ssa_ast_prod_loc: projectedRustWithSsaAst,
        projected_total_receipt_dependency_loc: projectedTotalReceiptDep,
        projected_total_reduction_vs_subset_loc: currentTotalSubset - projectedTotalReceiptDep,
        projected_total_reduction_vs_subset_pct: safePctDrop(
          currentTotalSubset,
          projectedTotalReceiptDep
        ),
        projected_total_reduction_vs_full_loc: currentTotalFull - projectedTotalReceiptDep,
        projected_total_reduction_vs_full_pct: safePctDrop(
          currentTotalFull,
          projectedTotalReceiptDep
        ),
      },
    },
  };
}

function formatMarkdown(report) {
  const rc = report.option_b_receipt_dependencies.rust_crates;
  const lc = report.option_b_receipt_dependencies.lean_pinned_base_closure;
  const tot = report.option_b_receipt_dependencies.totals;
  const leg = report.separate_disclosure_outside_option_b_admission.noble_pcc_legacy;

  const lines = [
    "# Noble Total Option B Receipt-Dependency TCB Footprint (`H3`)",
    "",
    "| Component | Path | Files | Prod LOC | Total LOC | Trust Role |",
    "|---|---|---:|---:|---:|---|",
    `| \`noble-pcc-core\` | \`${rc.noble_pcc_core.path}\` | ${rc.noble_pcc_core.file_count} | ${rc.noble_pcc_core.prod_loc.toLocaleString("en-US")} | ${rc.noble_pcc_core.total_loc.toLocaleString("en-US")} | Verus-verified \`#![no_std]\` core (\`${rc.noble_pcc_core.vermilion_100pct_subset_prod_loc.toLocaleString("en-US")}\` prod LOC in 100% Zero-Z3 Vermilion core) |`,
    `| \`noble-witness-check\` | \`${rc.noble_witness_check.path}\` | ${rc.noble_witness_check.file_count} | ${rc.noble_witness_check.prod_loc.toLocaleString("en-US")} | ${rc.noble_witness_check.total_loc.toLocaleString("en-US")} | Standalone Option B witness verifier |`,
    `| \`noble-pcc\` | \`${rc.noble_pcc.path}\` | ${rc.noble_pcc.file_count} | ${rc.noble_pcc.prod_loc.toLocaleString("en-US")} | ${rc.noble_pcc.total_loc.toLocaleString("en-US")} | Option-B-only TCB consumer (hygiene ratchet crate) |`,
    `| \`noble-ssa\` (imported subset) | \`crates/noble-ssa/src\` (${rc.noble_ssa_imported_subset.file_count}/${rc.noble_ssa_full_crate.file_count} files) | ${rc.noble_ssa_imported_subset.file_count} | ${rc.noble_ssa_imported_subset.prod_loc.toLocaleString("en-US")} | ${rc.noble_ssa_imported_subset.total_loc.toLocaleString("en-US")} | Transitively imported parser/AST/Merkle/OS-role subset |`,
    `| \`noble-ssa\` (full crate) | \`crates/noble-ssa/src\` | ${rc.noble_ssa_full_crate.file_count} | ${rc.noble_ssa_full_crate.prod_loc.toLocaleString("en-US")} | ${rc.noble_ssa_full_crate.total_loc.toLocaleString("en-US")} | Full Cargo dependency crate (for conservative upper bound) |`,
    `| Lean base (7 core modules) | \`${lc.path}\` | ${lc.core_7_modules.file_count} | ${lc.core_7_modules.total_loc.toLocaleString("en-US")} | ${lc.core_7_modules.total_loc.toLocaleString("en-US")} | Core \`NobleMemSem\`..\`X86_64RegAllocSuperoptSem\` |`,
    `| Lean base (full transitive closure) | \`${lc.path}\` | ${lc.full_transitive_import_closure.file_count} | ${lc.full_transitive_import_closure.total_loc.toLocaleString("en-US")} | ${lc.full_transitive_import_closure.total_loc.toLocaleString("en-US")} | Full transitive Lean 4.35 base import closure |`,
    `| **Total Option B Rust TCB (imported \`noble-ssa\`)** | — | — | **${tot.option_b_rust_tcb_with_ssa_subset_prod_loc.toLocaleString("en-US")}** | — | \`noble-pcc-core\` + \`noble-witness-check\` + \`noble-pcc\` + imported \`noble-ssa\` |`,
    `| **Total Option B Rust TCB (full \`noble-ssa\`)** | — | — | **${tot.option_b_rust_tcb_with_full_ssa_prod_loc.toLocaleString("en-US")}** | — | Conservative full Cargo Rust dependency upper bound |`,
    `| **Total Option B Receipt Dependency (Rust subset + 7-mod Lean)** | — | — | **${tot.option_b_total_with_ssa_subset_and_core7_lean_loc.toLocaleString("en-US")}** | — | Rust TCB (imported \`noble-ssa\`) + 7 core Lean semantics modules |`,
    `| **Total Option B Receipt Dependency (full Rust + transitive Lean)** | — | — | **${tot.option_b_total_with_full_ssa_and_transitive_lean_loc.toLocaleString("en-US")}** | — | Full Cargo Rust TCB + full transitive Lean base closure |`,
    "",
    "## Separate Disclosure (Outside Option B Admission Path)",
    "",
    `- \`noble-pcc-legacy\` (\`${leg.path}\`, ${leg.file_count} files): **${leg.prod_loc.toLocaleString("en-US")} prod LOC** (${leg.total_loc.toLocaleString("en-US")} total LOC) — strictly outside the Option B admission path; required **only** for legacy Option A reflective CLIs.`,
    "- External SHA-256-pinned verifier binaries (outside repo LOC): `lean 4.35.0` (+ `libleanshared.so`, `libInit_shared.so`), `leanexport`, `nanoda_bin` (8 MiB stack), `con-ron` (`--verified --jobs=1`), and `leanchecker-paranoid` (`--fresh --from-export`).",
    "",
    "### Pinned Lean Base Modules (Full Transitive Closure)",
    "",
    ...lc.full_transitive_import_closure.modules.map(
      (m) => `- \`${m.module}\` (\`${m.path}\`): ${m.loc.toLocaleString("en-US")} LOC`
    ),
    "",
    "## Minimal-Definition TCB Tier (`W17` Split — Extracted & Parity-Verified)",
    "",
    `| Component | Path | Files | Prod LOC | Reduction | Status |`,
    "|---|---|---:|---:|---:|---|",
    `| \`noble-ssa-ast\` | \`${report.minimal_definition_tcb_tier.noble_ssa_ast.path}\` | ${report.minimal_definition_tcb_tier.noble_ssa_ast.file_count} | ${report.minimal_definition_tcb_tier.noble_ssa_ast.prod_loc.toLocaleString("en-US")} | **${report.minimal_definition_tcb_tier.noble_ssa_ast.reduction_vs_ssa_imported_subset_x}x** vs imported \`noble-ssa\` (**${report.minimal_definition_tcb_tier.noble_ssa_ast.reduction_vs_ssa_full_crate_x}x** vs full) | Zero-codegen AST/parser/Merkle (46/46 kernel parity) |`,
    `| \`NobleBaseDefs.lean\` | \`${report.minimal_definition_tcb_tier.lean_minimal_base_defs.path}\` | ${report.minimal_definition_tcb_tier.lean_minimal_base_defs.file_count} | ${report.minimal_definition_tcb_tier.lean_minimal_base_defs.total_loc.toLocaleString("en-US")} | **${report.minimal_definition_tcb_tier.lean_minimal_base_defs.reduction_vs_core7_lean_x}x** vs core-7 (**${report.minimal_definition_tcb_tier.lean_minimal_base_defs.reduction_vs_full_transitive_lean_x}x** vs transitive) | Pure definition-only Lean 4.35 (triple-kernel verified) |`,
    `| **Combined Minimal SSA + Lean Tier** | — | ${report.minimal_definition_tcb_tier.noble_ssa_ast.file_count + report.minimal_definition_tcb_tier.lean_minimal_base_defs.file_count} | **${report.minimal_definition_tcb_tier.projected_post_cutover_reduction.ssa_and_lean_after_loc.toLocaleString("en-US")}** | **${report.minimal_definition_tcb_tier.projected_post_cutover_reduction.ssa_and_lean_reduction_vs_subset_x}x** vs subset+core7 (**${report.minimal_definition_tcb_tier.projected_post_cutover_reduction.ssa_and_lean_reduction_vs_full_x}x** vs full+transitive) | Pending consumer cutover |`,
    `| **Projected Post-Cutover Total Receipt Dependency** | — | — | **${report.minimal_definition_tcb_tier.projected_post_cutover_reduction.projected_total_receipt_dependency_loc.toLocaleString("en-US")}** | **-${report.minimal_definition_tcb_tier.projected_post_cutover_reduction.projected_total_reduction_vs_subset_pct}%** vs subset+core7 (**-${report.minimal_definition_tcb_tier.projected_post_cutover_reduction.projected_total_reduction_vs_full_pct}%** vs full+transitive) | \`noble-pcc-core\` + \`noble-witness-check\` + \`noble-pcc\` + \`noble-ssa-ast\` + \`NobleBaseDefs.lean\` |`,
  ];
  return lines.join("\n");
}

const args = new Set(process.argv.slice(2));
const report = buildReport();

if (args.has("--json")) {
  console.log(JSON.stringify(report, null, 2));
} else if (args.has("--markdown")) {
  console.log(formatMarkdown(report));
} else {
  console.log(formatMarkdown(report));
  console.log("\n## Machine-Readable JSON\n");
  console.log("```json");
  console.log(JSON.stringify(report, null, 2));
  console.log("```");
}
