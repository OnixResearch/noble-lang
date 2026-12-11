#!/usr/bin/env bun
/**
 * noble-proof-oracle.mjs
 * ======================
 * Sub-Second Structured Proof Oracle & Terrane-Inspired Proof-Review Scanner/Loop
 * for OnixResearch/noble-lang (Verus `noble-pcc-core` + Lean 4.35 Option B).
 *
 * Architecture (FCIS — Functional Core, Imperative Shell):
 *   - Pure deterministic scanners, Lean diagnostic parser, DreamCoder combinator
 *     indexer/matcher, pattern distiller, critique packet generator, and bounded
 *     proof-review loop planner are exported as pure functions.
 *   - Imperative shell handles filesystem reads, pinned Lean 4.35 invocation,
 *     Nickel policy export, git worktree inspection, and deterministic JSON receipts.
 *
 * Subcommands:
 *   scan        [--root DIR] [--max N] [--format json|md] [--write-report PATH] [--write-packets DIR]
 *   diagnose    --lean FILE [--timeout-ms 15000] [--proof-dir DIR] [--lean-bin PATH] [--combinators FILE]
 *   distill     --lean FILE [--combinators FILE]
 *   review-loop --mode dry-run|assisted|apply [--root DIR] [--max-iterations 1] [--push] [--receipt-dir DIR]
 */

import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { spawnSync } from "node:child_process";

export const PINNED_LEAN_BIN =
  "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean";
export const PINNED_NICKEL_BIN =
  "/nix/store/pac5iqpjwzikq5gagg3vp3bcr6fj6ahh-nickel-1.18.0/bin/nickel";

export const DEFAULT_POLICY = {
  version: "1",
  schema: "noble-proof-review-policy/v1",
  default_report: "target/proof-review/candidates.md",
  default_packet_dir: "target/proof-review/packets",
  max_candidates: 12,
  max_packet_findings: 8,
  max_score_findings_per_rule: 6,
  ignored_permanent_markers: [
    "@verified-logic:permanent-axiom",
    "@verified-logic:permanent-z3-limit",
    "@noble-proof:permanent-boundary",
  ],
  verus_core: {
    src_dir: "crates/noble-pcc-core/src",
    exemption_marker: "@verified-logic:no-ensures",
    trust_boundary_markers: [
      "#[verifier::external_body]",
      "assume_specification[",
      "assume(",
      "admit(",
      "@verified-logic:no-ensures",
    ],
    require_ensures_on_pub_fn: true,
    forbid_vacuous_ensures_true: true,
  },
  lean_option_b: {
    proof_dir: "verification/gpu-lower/proofs",
    combinator_library: "verification/gpu-lower/proofs/NobleOptionBTactics.lean",
    permitted_axioms: ["propext", "Classical.choice", "Quot.sound"],
    forbidden_tokens: ["sorry", "admit", "native_decide", "bv_decide"],
    legacy_non_canonical_files: [
      "verification/gpu-lower/proofs/X86_64Sem.lean",
      "verification/gpu-lower/proofs/NobleSsaSem.lean",
    ],
    nanoda_stack_size_bytes: 8388608,
    require_triple_kernel: true,
    high_loc_per_byte_threshold: 4,
  },
  critique_contract: {
    sublemma_classifications: ["simpler", "equivalent", "stronger", "unknown"],
    progress_classifications: ["simpler"],
    blocked_classifications: ["equivalent", "stronger", "unknown"],
    forbid_trust_boundary_expansion: true,
    forbid_spec_weakening: true,
    rules: [
      "Propose concrete postconditions or DreamCoder combinator extractions using existing Noble specs only.",
      "Classify every proposed helper lemma or reduction as `simpler`, `equivalent`, `stronger`, or `unknown`; `equivalent`, `stronger`, and `unknown` remain blocked, not proof progress.",
      "NEVER suggest weakening an existing `ensures` clause, dropping a `NobleNonVacuous` witness, adding `sorry`/`admit`/`native_decide`/`bv_decide`, or hiding/expanding trust boundaries.",
      "Audit precondition satisfiability, vacuity, arbitrary initial `stackMem0`, definite assignment, integer/BitVec wrap bounds, and strict 8 MiB `nanoda_bin` stack safety.",
      "For rejected sub-lemmas, provide a concrete counterexample or failed proof obligation.",
      "Separate accepted actionable items from rejected/non-actionable advisory items.",
      "If no concrete proof, spec, or compression gap remains, say `no focused concerns`.",
    ],
  },
  rules: [
    { id: "lean-forbidden-token", domain: "lean-option-b", score: 200, severity: "blocker", rationale: "Non-comment `sorry`, `admit`, `native_decide`, or `bv_decide` violates Option B triple-kernel pure-axiom soundness." },
    { id: "verus-missing-ensures", domain: "verus", score: 150, severity: "blocker", rationale: "Every public exec function inside `verus!` or `verus_spec` in `crates/noble-pcc-core/src/` must carry an explicit postcondition unless exempted with `@verified-logic:no-ensures`." },
    { id: "verus-untrusted-boundary", domain: "verus", score: 100, severity: "high", rationale: "Untrusted Verus boundaries (`external_body`, `assume_specification`, `assume(`, `admit(`) must be audited and minimized before release claims." },
    { id: "verus-vacuous-ensures-true", domain: "verus", score: 90, severity: "high", rationale: "Vacuous `ensures true` clauses prove nothing and mask missing functional postconditions." },
    { id: "lean-trust-boundary-marker", domain: "lean-option-b", score: 80, severity: "high", rationale: "Custom Lean `axiom` declarations or opaque trust boundaries in canonical proof modules require explicit review and cannot be silently expanded." },
    { id: "lean-missing-nonvacuous-witness", domain: "lean-option-b", score: 45, severity: "review", rationale: "Canonical Option B proof modules should include constructive non-vacuity witnesses (`NobleNonVacuous` / `non_vacuous`)." },
    { id: "lean-high-proof-loc-ratio", domain: "lean-option-b", score: 40, severity: "review", rationale: "High proof-LOC-per-machine-byte ratios identify prime DreamCoder combinator compression targets." },
    { id: "verus-empty-nontrivial-proof", domain: "verus", score: 35, severity: "review", rationale: "Empty proof bodies with nontrivial postconditions should be audited for vacuity or brittle Z3 triggers." },
    { id: "lean-stack-depth-risk", domain: "lean-option-b", score: 30, severity: "review", rationale: "Long per-instruction decode chains or deep monolithic proofs risk 8 MiB `nanoda_bin` stack exhaustion and should use chunked O(1) combinators." },
    { id: "verus-missing-negative-test-hints", domain: "verus", score: 20, severity: "review", rationale: "Verified TCB core modules should pair positive proofs with fail-closed negative runtime tests." },
    { id: "permanent-boundary-marker", domain: "shared", score: 10, severity: "note", rationale: "Permanent documented trust boundaries are review context, never automatic hardening targets." },
  ],
  loop: {
    default_mode: "dry-run",
    default_max_iterations: 1,
    max_iterations_limit: 3,
    receipt_dir: "target/proof-review/loop-receipts",
    no_push_default: true,
    slug_prefix: "noble-proof-review",
    preferred_candidate_rules: [
      "verus-vacuous-ensures-true",
      "lean-high-proof-loc-ratio",
      "lean-stack-depth-risk",
      "lean-missing-nonvacuous-witness",
      "verus-empty-nontrivial-proof",
      "verus-missing-negative-test-hints",
    ],
    skip_trust_boundary_rules: [
      "verus-untrusted-boundary",
      "lean-trust-boundary-marker",
      "permanent-boundary-marker",
    ],
    modes: [
      { name: "dry-run", description: "Scan Verus + Lean Option B proof corpus, rank candidates, generate critique packets, and write a deterministic loop receipt without mutating source, commits, or remotes.", mutates_lifecycle: false, mutates_source: false, runs_validation: false },
      { name: "assisted", description: "Prepare a reviewable focused critique packet and stop before source edits.", mutates_lifecycle: true, mutates_source: false, runs_validation: false },
      { name: "apply", description: "Apply only deterministic proof-hardening or combinator-extraction recipes that pass all stop conditions, Verus, and triple-kernel Lean Option B gates.", mutates_lifecycle: true, mutates_source: true, runs_validation: true },
    ],
    stop_conditions: [
      { id: "dirty-tree", severity: "blocker", rationale: "Fail closed on a dirty git worktree so unrelated edits never mix into proof-review evidence or commits." },
      { id: "trust-boundary-only", severity: "blocker", rationale: "Trust-boundary findings are human review context, never automatic proof-hardening targets." },
      { id: "push-disabled", severity: "blocker", rationale: "Pushing to remotes is forbidden by default and requires explicit human invocation." },
      { id: "no-weakened-spec", severity: "blocker", rationale: "Any candidate or edit that removes `ensures`, introduces vacuous `ensures true`, or weakens a Lean theorem statement is rejected fail-closed." },
      { id: "no-native-axioms", severity: "blocker", rationale: "Any non-comment `sorry`, `admit`, `native_decide`, `bv_decide`, or axiom outside `[propext, Classical.choice, Quot.sound]` halts the loop immediately." },
      { id: "unsupported-apply-pattern", severity: "blocker", rationale: "Apply mode permits only deterministic registered proof-hardening or combinator-compression recipes." },
      { id: "validation-failed", severity: "blocker", rationale: "Real Verus and triple-kernel Lean verification outputs, never advisory model claims, decide pass/fail." },
      { id: "missing-evidence", severity: "blocker", rationale: "Completion requires scanner report, critique packet, and deterministic JSON receipt evidence." },
      { id: "max-iterations-exceeded", severity: "blocker", rationale: "Iteration count must stay within `1 ..= max_iterations_limit` to enforce bounded execution." },
    ],
    validation_commands: [
      { id: "noble-proof-oracle-scan", modes: ["dry-run", "assisted", "apply"], command: ["bun", "tools/noble-proof-oracle/noble-proof-oracle.mjs", "scan", "--format", "json"], evidence: "oracle-scan.json", required: true },
      { id: "tcb-hygiene", modes: ["assisted", "apply"], command: ["./scripts/check-tcb-hygiene.sh"], evidence: "tcb-hygiene.log", required: true },
      { id: "verus-core", modes: ["apply"], command: ["./scripts/verify-verus.sh"], evidence: "verus-core.log", required: true },
      { id: "lean-triple-kernel", modes: ["apply"], command: ["./scripts/verify-pqc-ci.sh", "--lean-triple-kernel"], evidence: "lean-triple-kernel.log", required: true },
    ],
    apply_recipes: [
      { id: "verus-strengthen-vacuous-ensures", rule_id: "verus-vacuous-ensures-true", requires_no_trust_markers: true, mutates_source: true, validation_gate: "verus-core", rationale: "Replace vacuous `ensures true` with an explicit functional postcondition verified by Verus." },
      { id: "lean-combinator-compression", rule_id: "lean-high-proof-loc-ratio", requires_no_trust_markers: true, mutates_source: true, validation_gate: "lean-triple-kernel", rationale: "Factor repeated arithmetic/frame/decode boilerplate into `NobleOptionBTactics` combinators verified by all three kernels." },
    ],
  },
};

const NEGATIVE_TEST_KEYWORDS = [
  "reject", "invalid", "malformed", "zero", "inactive",
  "out_of_range", "overlarge", "mismatch", "overflow", "tamper", "fail",
];

const NONTRIVIAL_POSTCONDITION_TOKENS = [
  "==>", "<==>", "forall", "exists", "!", "&&", "||", "==", "<", ">", "valid", "disjoint",
];

// ============================================================================
// SECTION 1: Functional Core — Comment Strippers & Helpers
// ============================================================================

/** Strip Lean `--` line comments and nested `/- ... -/` block comments while preserving line numbers. */
export function stripLeanComments(src) {
  const out = [];
  let i = 0;
  const n = src.length;
  let blockDepth = 0;
  let inString = false;

  while (i < n) {
    const ch = src[i];
    const next = i + 1 < n ? src[i + 1] : "";

    if (blockDepth > 0) {
      if (ch === "/" && next === "-") {
        blockDepth++;
        out.push("  ");
        i += 2;
      } else if (ch === "-" && next === "/") {
        blockDepth--;
        out.push("  ");
        i += 2;
      } else {
        out.push(ch === "\n" ? "\n" : " ");
        i++;
      }
      continue;
    }

    if (inString) {
      if (ch === "\\" && i + 1 < n) {
        out.push(" ", src[i + 1] === "\n" ? "\n" : " ");
        i += 2;
      } else if (ch === '"') {
        inString = false;
        out.push(" ");
        i++;
      } else {
        out.push(ch === "\n" ? "\n" : " ");
        i++;
      }
      continue;
    }

    if (ch === "/" && next === "-") {
      blockDepth = 1;
      out.push("  ");
      i += 2;
      continue;
    }

    if (ch === "-" && next === "-") {
      while (i < n && src[i] !== "\n") {
        out.push(" ");
        i++;
      }
      continue;
    }

    if (ch === '"') {
      inString = true;
      out.push(" ");
      i++;
      continue;
    }

    out.push(ch);
    i++;
  }

  return out.join("");
}

/** Strip Rust `//` line comments and nested block comments while preserving line numbers. */
export function stripRustComments(src) {
  const out = [];
  let i = 0;
  const n = src.length;
  let blockDepth = 0;
  let inString = false;

  while (i < n) {
    const ch = src[i];
    const next = i + 1 < n ? src[i + 1] : "";

    if (blockDepth > 0) {
      if (ch === "/" && next === "*") {
        blockDepth++;
        out.push("  ");
        i += 2;
      } else if (ch === "*" && next === "/") {
        blockDepth--;
        out.push("  ");
        i += 2;
      } else {
        out.push(ch === "\n" ? "\n" : " ");
        i++;
      }
      continue;
    }

    if (inString) {
      if (ch === "\\" && i + 1 < n) {
        out.push(ch, src[i + 1]);
        i += 2;
      } else if (ch === '"') {
        inString = false;
        out.push(ch);
        i++;
      } else {
        out.push(ch);
        i++;
      }
      continue;
    }

    if (ch === "/" && next === "*") {
      blockDepth = 1;
      out.push("  ");
      i += 2;
      continue;
    }

    if (ch === "/" && next === "/") {
      while (i < n && src[i] !== "\n") {
        out.push(" ");
        i++;
      }
      continue;
    }

    if (ch === '"') {
      inString = true;
      out.push(ch);
      i++;
      continue;
    }

    out.push(ch);
    i++;
  }

  return out.join("");
}

function ruleWeight(policy, ruleId) {
  const found = (policy.rules || []).find((r) => r.id === ruleId);
  return found ? found.score : 0;
}

function capScore(findings, policy) {
  const maxPerRule = policy.max_score_findings_per_rule ?? 6;
  const counts = new Map();
  let total = 0;
  for (const f of findings) {
    const c = counts.get(f.rule_id) ?? 0;
    if (c < maxPerRule) {
      total += f.score;
      counts.set(f.rule_id, c + 1);
    }
  }
  return total;
}

// ============================================================================
// SECTION 2: Functional Core — Terrane-Style Verus Scanner (`check-ensures`+)
// ============================================================================

function compactWs(line) {
  return line.replace(/\s+/g, "");
}

function isVerusStart(line) {
  const c = compactWs(line);
  return c === "verus!{" || c.startsWith("verus!{");
}

function isVerusEnd(line) {
  const t = line.trim();
  return t === "} // verus!" || t === "} // verus";
}

function isNonExecVerusFn(trimmed) {
  return (
    /^(?:pub\s+)?(?:open\s+|closed\s+)?spec\s+fn\s+/.test(trimmed) ||
    /^(?:pub\s+)?proof\s+fn\s+/.test(trimmed) ||
    /^fn\s+/.test(trimmed)
  );
}

function hasWord(code, word) {
  const re = new RegExp(`\\b${word}\\b`);
  return re.test(code);
}

/** Detect whether an `ensures` clause body is vacuous (`ensures true` alone). */
export function isVacuousEnsuresClause(clauseText) {
  // Normalize whitespace and strip trailing comma / closing parens / braces
  const cleaned = clauseText
    .replace(/\s+/g, " ")
    .trim()
    .replace(/,\s*$/, "")
    .trim();
  if (!cleaned) return false;
  // Split top-level ensures clauses separated by commas or whitespace
  // Match pure `true` or `true,` or `(true)`
  return /^\(*\s*true\s*\)*$/.test(cleaned);
}

function extractPrecedingVerusSpec(rawLines, cleanLines, fnLineIdx) {
  // Walk backwards up to 120 lines looking for #[cfg_attr(verus_keep_ghost, verus_spec(...))]
  // stopping if we hit a closing brace or semicolon of a previous item.
  let attrStart = -1;
  for (let k = fnLineIdx - 1; k >= Math.max(0, fnLineIdx - 120); k--) {
    const t = cleanLines[k].trim();
    if (!t) continue;
    if (t.endsWith("}") || t.endsWith(";")) break;
    if (t.includes("verus_spec")) {
      attrStart = k;
      break;
    }
  }
  if (attrStart === -1) return null;
  // Walk back to the `#[` opening if `verus_spec` was on an inner line
  let openIdx = attrStart;
  for (let k = attrStart; k >= Math.max(0, attrStart - 5); k--) {
    if (cleanLines[k].trim().startsWith("#[")) {
      openIdx = k;
      break;
    }
  }
  const block = cleanLines.slice(openIdx, fnLineIdx).join("\n");
  if (!block.includes("verus_spec")) return null;
  return { startLine: openIdx + 1, text: block };
}

function extractEnsuresSegment(text) {
  const m = text.match(/\bensures\b([\s\S]*)/);
  if (!m) return null;
  let rest = m[1];
  // Cut at next Verus clause keyword or body opening brace or end of verus_spec attribute
  const stopRe = /\b(?:requires|recommends|decreases|opens_invariants|returns|no_unwind)\b|\)\s*\)\s*\]|\{/;
  const stopMatch = rest.match(stopRe);
  if (stopMatch) {
    rest = rest.slice(0, stopMatch.index);
  }
  // Remove trailing balanced attribute parens if present
  rest = rest.replace(/\)\s*$/, "").trim();
  return rest;
}

/**
 * Deterministic Verus scanner over a single Rust source file in `crates/noble-pcc-core/src/`.
 * Checks BOTH `pub fn` inside `verus! { ... }` blocks AND `pub fn` decorated with
 * `#[cfg_attr(verus_keep_ghost, verus_spec(...))]`, plus vacuous `ensures true`,
 * untrusted boundary markers, empty nontrivial proof bodies, and negative test hints.
 */
export function scanVerusFile(displayPath, text, policy = DEFAULT_POLICY) {
  const rawLines = text.split(/\r?\n/);
  const cleanText = stripRustComments(text);
  const cleanLines = cleanText.split(/\r?\n/);

  const findings = [];
  const exemptionMarker = policy.verus_core?.exemption_marker ?? "@verified-logic:no-ensures";
  const permanentMarkers = policy.ignored_permanent_markers ?? [];
  const trustMarkers = policy.verus_core?.trust_boundary_markers ?? [
    "#[verifier::external_body]",
    "assume_specification[",
    "assume(",
    "admit(",
    exemptionMarker,
  ];

  let inVerus = false;
  let inTestMod = false;
  let checkedPubFns = 0;
  let exemptPubFns = 0;
  let missingEnsuresCount = 0;
  let vacuousEnsuresCount = 0;
  let trustBoundaryCount = 0;

  for (let i = 0; i < rawLines.length; i++) {
    const rawLine = rawLines[i];
    const cleanLine = cleanLines[i];
    const trimmedClean = cleanLine.trimStart();

    if (compactWs(cleanLine).startsWith("#[cfg(test)]")) {
      inTestMod = true;
    }
    if (isVerusStart(rawLine)) {
      inVerus = true;
    }

    if (!inTestMod) {
      // 1. Trust boundary marker scan (outside #[cfg(test)])
      const contextWindow = rawLines.slice(Math.max(0, i - 3), i + 1).join("\n");
      const hasPermanent = permanentMarkers.some((pm) => contextWindow.includes(pm));
      for (const marker of trustMarkers) {
        if (marker === exemptionMarker) {
          if (rawLine.includes(marker)) {
            if (hasPermanent) {
              findings.push({
                rule_id: "permanent-boundary-marker",
                score: ruleWeight(policy, "permanent-boundary-marker"),
                line: i + 1,
                title: `Permanent documented boundary (${marker})`,
                detail: rawLine.trim(),
              });
            }
          }
          continue;
        }
        if (cleanLine.includes(marker)) {
          if (hasPermanent) {
            findings.push({
              rule_id: "permanent-boundary-marker",
              score: ruleWeight(policy, "permanent-boundary-marker"),
              line: i + 1,
              title: `Permanent trust boundary (${marker})`,
              detail: rawLine.trim(),
            });
          } else {
            trustBoundaryCount++;
            findings.push({
              rule_id: "verus-untrusted-boundary",
              score: ruleWeight(policy, "verus-untrusted-boundary"),
              line: i + 1,
              title: `Untrusted Verus boundary marker \`${marker}\``,
              detail: rawLine.trim(),
            });
          }
        }
      }

      // 2. Empty nontrivial proof fn check inside verus!
      if (inVerus && /^(?:pub\s+)?proof\s+fn\s+/.test(trimmedClean)) {
        const fnNameMatch = trimmedClean.match(/proof\s+fn\s+([A-Za-z0-9_]+)/);
        const fnName = fnNameMatch ? fnNameMatch[1] : "<anonymous>";
        let sigAndBody = "";
        let braceLine = -1;
        for (let k = i; k < Math.min(cleanLines.length, i + 60); k++) {
          sigAndBody += cleanLines[k] + "\n";
          if (cleanLines[k].includes("{")) {
            braceLine = k;
            break;
          }
        }
        if (braceLine !== -1) {
          const ensSeg = extractEnsuresSegment(sigAndBody);
          if (ensSeg !== null && isVacuousEnsuresClause(ensSeg)) {
            vacuousEnsuresCount++;
            findings.push({
              rule_id: "verus-vacuous-ensures-true",
              score: ruleWeight(policy, "verus-vacuous-ensures-true"),
              line: i + 1,
              title: `Vacuous \`ensures true\` on proof fn \`${fnName}\``,
              detail: rawLine.trim(),
            });
          } else if (ensSeg !== null) {
            // Check if body between `{` and matching `}` is empty
            const afterBrace = cleanLines
              .slice(braceLine, Math.min(cleanLines.length, braceLine + 6))
              .join("\n");
            const bodyMatch = afterBrace.match(/\{([\s\S]*?)\}/);
            if (bodyMatch && bodyMatch[1].trim() === "") {
              const nontrivial = NONTRIVIAL_POSTCONDITION_TOKENS.some((tok) => ensSeg.includes(tok));
              if (nontrivial) {
                findings.push({
                  rule_id: "verus-empty-nontrivial-proof",
                  score: ruleWeight(policy, "verus-empty-nontrivial-proof"),
                  line: i + 1,
                  title: `Empty proof body with nontrivial postcondition on \`${fnName}\``,
                  detail: `Proof fn \`${fnName}\` discharges nontrivial \`ensures\` with empty body; audit for vacuity or Z3 trigger fragility.`,
                });
              }
            }
          }
        }
      }

      // 3. `pub fn` check: inside verus! OR decorated with `verus_spec`
      const isPubExecFn = /^pub\s+(?:const\s+)?fn\s+/.test(trimmedClean) && !isNonExecVerusFn(trimmedClean);
      if (isPubExecFn) {
        const fnNameMatch = trimmedClean.match(/fn\s+([A-Za-z0-9_]+)/);
        const fnName = fnNameMatch ? fnNameMatch[1] : "<anonymous>";
        const precedingSpec = !inVerus ? extractPrecedingVerusSpec(rawLines, cleanLines, i) : null;

        if (inVerus || precedingSpec !== null) {
          checkedPubFns++;
          // Walk backwards only through contiguous comment/attribute/blank lines immediately
          // preceding this `pub fn` (stop at any prior item boundary `}` / `;` / `fn`).
          let isExempt = false;
          for (let k = i - 1; k >= Math.max(0, i - 10); k--) {
            const rl = rawLines[k];
            const cl = cleanLines[k].trim();
            if (rl.includes(exemptionMarker)) {
              isExempt = true;
              break;
            }
            if (cl.endsWith("}") || cl.endsWith(";") || /\bfn\s+/.test(cl)) {
              break;
            }
          }
          if (isExempt) {
            exemptPubFns++;
          } else {
            let sigText = precedingSpec ? precedingSpec.text + "\n" : "";
            for (let k = i; k < Math.min(cleanLines.length, i + 45); k++) {
              const line = cleanLines[k];
              const braceIdx = line.indexOf("{");
              if (braceIdx !== -1) {
                sigText += line.slice(0, braceIdx) + "\n";
                break;
              }
              sigText += line + "\n";
            }
            if (!hasWord(sigText, "ensures")) {
              missingEnsuresCount++;
              findings.push({
                rule_id: "verus-missing-ensures",
                score: ruleWeight(policy, "verus-missing-ensures"),
                line: i + 1,
                title: `Missing \`ensures\` clause on verified \`pub fn ${fnName}\``,
                detail: `Add \`ensures ...\` to \`${fnName}\` or document \`// ${exemptionMarker} <reason>\`.`,
              });
            } else {
              const ensSeg = extractEnsuresSegment(sigText);
              if (ensSeg !== null && isVacuousEnsuresClause(ensSeg)) {
                vacuousEnsuresCount++;
                findings.push({
                  rule_id: "verus-vacuous-ensures-true",
                  score: ruleWeight(policy, "verus-vacuous-ensures-true"),
                  line: i + 1,
                  title: `Vacuous \`ensures true\` on verified \`pub fn ${fnName}\``,
                  detail: `Replace \`ensures true\` on \`${fnName}\` with an explicit functional postcondition.`,
                });
              }
            }
          }
        }
      }
    }

    if (isVerusEnd(rawLine)) {
      inVerus = false;
    }
  }

  // 4. Negative test hints check (if file has verified pub fns and a #[cfg(test)] block or none)
  if (checkedPubFns > 0 && path.basename(displayPath) !== "lib.rs") {
    const testIdx = cleanLines.findIndex((l) => compactWs(l).startsWith("#[cfg(test)]"));
    const testRegion = testIdx >= 0 ? cleanLines.slice(testIdx).join("\n").toLowerCase() : "";
    const hasNegativeHints =
      testIdx >= 0 && NEGATIVE_TEST_KEYWORDS.some((kw) => testRegion.includes(kw));
    if (!hasNegativeHints && testIdx >= 0) {
      findings.push({
        rule_id: "verus-missing-negative-test-hints",
        score: ruleWeight(policy, "verus-missing-negative-test-hints"),
        line: testIdx + 1,
        title: "Missing negative/sad-path test hints in #[cfg(test)] module",
        detail: "Add fail-closed negative tests covering malformed, zero, overflow, or boundary inputs.",
      });
    }
  }

  return {
    path: displayPath,
    domain: "verus",
    checked_pub_fns: checkedPubFns,
    exempt_pub_fns: exemptPubFns,
    missing_ensures: missingEnsuresCount,
    vacuous_ensures: vacuousEnsuresCount,
    trust_markers: trustBoundaryCount,
    findings,
    score: capScore(findings, policy),
  };
}

// ============================================================================
// SECTION 3: Functional Core — Lean 4.35 Option B Proof Scanner
// ============================================================================

/** Estimate machine byte count proved by a Lean byte-proof file, if present. */
export function estimateLeanMachineBytes(cleanText) {
  // Pattern 1: `theorem ..._length : ...Bytes.length = 454 := rfl` or `Bytes_len ... = 399`
  const lenMatches = [...cleanText.matchAll(/\b[A-Za-z0-9_]*(?:Bytes|bytes)\.length\s*=\s*(\d+)/g)];
  if (lenMatches.length > 0) {
    return lenMatches.reduce((sum, m) => sum + Number(m[1]), 0);
  }
  // Pattern 2: literal `0xNN` byte lists inside `def ...Bytes : List UInt8 := [...]`
  const listMatches = [...cleanText.matchAll(/def\s+[A-Za-z0-9_]*Bytes\s*:\s*List\s+UInt8\s*:=\s*\[([\s\S]*?)\]/g)];
  if (listMatches.length > 0) {
    let total = 0;
    for (const m of listMatches) {
      const bytes = m[1].match(/0x[0-9a-fA-F]+|\b\d+\b/g);
      if (bytes) total += bytes.length;
    }
    if (total > 0) return total;
  }
  return 0;
}

/** Compute structural theorem/LOC metrics for a Lean file. */
export function computeLeanMetrics(text) {
  const rawLines = text.split(/\r?\n/);
  const cleanText = stripLeanComments(text);
  const cleanLines = cleanText.split(/\r?\n/);

  let codeLoc = 0;
  for (const l of cleanLines) {
    if (l.trim().length > 0) codeLoc++;
  }

  const theoremSpans = [];
  let current = null;
  let decTheoremCount = 0;

  for (let i = 0; i < cleanLines.length; i++) {
    const trimmed = cleanLines[i].trimStart();
    const thmMatch = trimmed.match(/^(private\s+)?(theorem|lemma)\s+([A-Za-z0-9_'.]+)/);
    const declBreak =
      /^(?:private\s+)?(?:def|inductive|structure|abbrev|class|instance|macro|elab|syntax|section|end|namespace|#|set_option|open)\b/.test(
        trimmed,
      );

    if (thmMatch) {
      if (current) {
        current.endLine = i;
        theoremSpans.push(current);
      }
      const isPrivate = Boolean(thmMatch[1]);
      const name = thmMatch[3];
      if (/^dec_0x|^dec_|decode.*At/i.test(name)) decTheoremCount++;
      current = {
        name,
        isPrivate,
        startLine: i + 1,
        endLine: cleanLines.length,
      };
    } else if (declBreak && current) {
      current.endLine = i;
      theoremSpans.push(current);
      current = null;
    }
  }
  if (current) {
    current.endLine = cleanLines.length;
    theoremSpans.push(current);
  }

  let proofLoc = 0;
  const lengths = [];
  for (const sp of theoremSpans) {
    let nonEmpty = 0;
    for (let k = sp.startLine - 1; k < sp.endLine; k++) {
      if (cleanLines[k] && cleanLines[k].trim().length > 0) nonEmpty++;
    }
    sp.lines = nonEmpty;
    proofLoc += nonEmpty;
    lengths.push(nonEmpty);
  }

  const sortedLens = [...lengths].sort((a, b) => a - b);
  const avgLines = lengths.length > 0 ? Number((proofLoc / lengths.length).toFixed(2)) : 0;
  const medianLines =
    sortedLens.length > 0 ? sortedLens[Math.floor(sortedLens.length / 2)] : 0;
  const maxLines = sortedLens.length > 0 ? sortedLens[sortedLens.length - 1] : 0;
  const machineBytes = estimateLeanMachineBytes(cleanText);
  const locPerByte =
    machineBytes > 0 ? Number((proofLoc / machineBytes).toFixed(2)) : null;

  const largestTheorems = [...theoremSpans]
    .sort((a, b) => b.lines - a.lines)
    .slice(0, 8)
    .map((t) => ({ name: t.name, line: t.startLine, lines: t.lines, private: t.isPrivate }));

  return {
    total_loc: rawLines.length,
    code_loc: codeLoc,
    proof_loc: proofLoc,
    theorem_count: theoremSpans.length,
    public_theorem_count: theoremSpans.filter((t) => !t.isPrivate).length,
    private_theorem_count: theoremSpans.filter((t) => t.isPrivate).length,
    dec_theorem_count: decTheoremCount,
    avg_lines_per_theorem: avgLines,
    median_lines_per_theorem: medianLines,
    max_theorem_lines: maxLines,
    machine_bytes: machineBytes,
    proof_loc_per_machine_byte: locPerByte,
    largest_theorems: largestTheorems,
  };
}

/** Deterministic Lean Option B scanner over a single `.lean` proof module. */
export function scanLeanFile(displayPath, text, policy = DEFAULT_POLICY) {
  const cleanText = stripLeanComments(text);
  const cleanLines = cleanText.split(/\r?\n/);
  const rawLines = text.split(/\r?\n/);
  const metrics = computeLeanMetrics(text);
  const findings = [];

  const forbiddenTokens = policy.lean_option_b?.forbidden_tokens ?? [
    "sorry",
    "admit",
    "native_decide",
    "bv_decide",
  ];
  const forbiddenRe = new RegExp(`\\b(${forbiddenTokens.join("|")})\\b`, "g");
  const permanentMarkers = policy.ignored_permanent_markers ?? [];
  const legacySet = new Set(policy.lean_option_b?.legacy_non_canonical_files ?? []);
  const isLegacyNonCanonical = legacySet.has(displayPath);

  let forbiddenCount = 0;
  let legacyForbiddenCount = 0;
  let trustBoundaryCount = 0;

  for (let i = 0; i < cleanLines.length; i++) {
    const line = cleanLines[i];
    let m;
    forbiddenRe.lastIndex = 0;
    while ((m = forbiddenRe.exec(line)) !== null) {
      if (isLegacyNonCanonical) {
        legacyForbiddenCount++;
        findings.push({
          rule_id: "permanent-boundary-marker",
          score: ruleWeight(policy, "permanent-boundary-marker"),
          line: i + 1,
          title: `Legacy pre-Option-B token \`${m[1]}\` (excluded from canonical Option B proof set)`,
          detail: rawLines[i].trim(),
        });
      } else {
        forbiddenCount++;
        findings.push({
          rule_id: "lean-forbidden-token",
          score: ruleWeight(policy, "lean-forbidden-token"),
          line: i + 1,
          title: `Forbidden Option B token \`${m[1]}\``,
          detail: rawLines[i].trim(),
        });
      }
    }

    if (/^\s*(?:private\s+)?axiom\s+([A-Za-z0-9_'.]+)/.test(line)) {
      const ctx = rawLines.slice(Math.max(0, i - 3), i + 1).join("\n");
      const isPerm = permanentMarkers.some((pm) => ctx.includes(pm));
      if (isPerm) {
        findings.push({
          rule_id: "permanent-boundary-marker",
          score: ruleWeight(policy, "permanent-boundary-marker"),
          line: i + 1,
          title: "Permanent documented Lean axiom",
          detail: rawLines[i].trim(),
        });
      } else {
        trustBoundaryCount++;
        findings.push({
          rule_id: "lean-trust-boundary-marker",
          score: ruleWeight(policy, "lean-trust-boundary-marker"),
          line: i + 1,
          title: "Custom Lean `axiom` trust boundary",
          detail: rawLines[i].trim(),
        });
      }
    }
  }

  // High proof-LOC-per-machine-byte compression opportunity
  const ratioThreshold = policy.lean_option_b?.high_loc_per_byte_threshold ?? 4;
  if (
    metrics.machine_bytes > 0 &&
    metrics.proof_loc_per_machine_byte !== null &&
    metrics.proof_loc_per_machine_byte > ratioThreshold
  ) {
    findings.push({
      rule_id: "lean-high-proof-loc-ratio",
      score: ruleWeight(policy, "lean-high-proof-loc-ratio"),
      line: 1,
      title: `High proof-LOC/byte ratio (${metrics.proof_loc_per_machine_byte} LOC/B across ${metrics.machine_bytes} B)`,
      detail: `Proof has ${metrics.proof_loc} proof LOC for ${metrics.machine_bytes} machine bytes (> ${ratioThreshold} LOC/B threshold); strong DreamCoder combinator compression candidate.`,
    });
  }

  // Stack depth / monolithic proof risk for strict 8 MiB nanoda_bin
  if (metrics.dec_theorem_count >= 60 || metrics.max_theorem_lines >= 150) {
    const largest = metrics.largest_theorems[0];
    findings.push({
      rule_id: "lean-stack-depth-risk",
      score: ruleWeight(policy, "lean-stack-depth-risk"),
      line: largest ? largest.line : 1,
      title: `8 MiB \`nanoda_bin\` stack/size risk (${metrics.dec_theorem_count} decode lemmas, max theorem ${metrics.max_theorem_lines} LOC)`,
      detail: largest
        ? `Largest theorem \`${largest.name}\` is ${largest.lines} LOC; factor using O(1) chunked cursor or arithmetic combinators from \`NobleOptionBTactics\`.`
        : "Factor repeated decode steps using `NobleOptionBTactics` chunked cursor combinators.",
    });
  }

  // Missing constructive non-vacuity witness on byte/E2E proofs
  const isByteOrE2e = /(?:ByteProof|E2E)\.lean$/.test(displayPath);
  const hasNonVacuous =
    /\b(NobleNonVacuous|non_vacuous|nonvacuous|noble_nonvacuous_check)\b/i.test(cleanText);
  if (isByteOrE2e && !hasNonVacuous) {
    findings.push({
      rule_id: "lean-missing-nonvacuous-witness",
      score: ruleWeight(policy, "lean-missing-nonvacuous-witness"),
      line: 1,
      title: "Missing constructive `NobleNonVacuous` witness",
      detail: "Add an explicit `NobleNonVacuous` / `noble_nonvacuous_of_witness` theorem to guard against vacuous entry preconditions.",
    });
  }

  return {
    path: displayPath,
    domain: "lean-option-b",
    canonical: !isLegacyNonCanonical,
    forbidden_tokens: forbiddenCount,
    legacy_forbidden_tokens: legacyForbiddenCount,
    trust_markers: trustBoundaryCount,
    metrics,
    findings,
    score: capScore(findings, policy),
  };
}

// ============================================================================
// SECTION 4: Functional Core — Combinator Catalog & Lean Diagnostic Oracle
// ============================================================================

/** Dynamically index all combinators and tactics from a Lean combinator module
 * (defaults to `NobleOptionBTactics`, also supports `NobleReflectiveExecCertSem` and `NobleReflectiveRingSem`). */
export function indexCombinatorCatalog(tacticsSource, moduleNamespace = "NobleOptionBTactics") {
  const lines = tacticsSource.split(/\r?\n/);
  const catalog = [];

  for (let i = 0; i < lines.length; i++) {
    const trimmed = lines[i].trimStart();
    if (trimmed.startsWith("private ")) continue;
    const thmMatch = trimmed.match(/^(theorem|def|elab|macro)\s+(?:"([^"]+)"|([A-Za-z0-9_'.]+))/);
    if (!thmMatch) continue;
    const kind = thmMatch[1];
    const name = thmMatch[2] || thmMatch[3];
    if (name.startsWith("noble_ladder_demo_") || name.startsWith("default")) continue;

    // Collect preceding doc comment `/-- ... -/`
    let doc = "";
    let j = i - 1;
    const docLines = [];
    while (j >= 0 && lines[j].trim() === "") j--;
    if (j >= 0 && lines[j].includes("-/")) {
      while (j >= 0) {
        docLines.unshift(lines[j]);
        if (lines[j].includes("/--")) break;
        j--;
      }
      doc = docLines.join(" ").replace(/\/--|-?\//g, "").replace(/\s+/g, " ").trim();
    }

    const catMatch = doc.match(/@combinator\[([A-Za-z0-9_.-]+)\]/);
    const category = catMatch
      ? catMatch[1]
      : moduleNamespace === "NobleReflectiveExecCertSem"
        ? "reflective.exec_cert"
        : moduleNamespace === "NobleReflectiveRingSem"
          ? "reflective.ring"
          : kind === "elab" || kind === "macro"
            ? "tactic.core"
            : name.includes("NonVacuous") || name.includes("nonvacuous")
              ? "vacuity"
              : "helper";

    // Collect signature lines up to `:=` or `=>`
    const sigLines = [];
    for (let k = i; k < Math.min(lines.length, i + 12); k++) {
      sigLines.push(lines[k].trim());
      if (lines[k].includes(":=") || lines[k].includes("=>")) break;
    }
    const signature = sigLines
      .join(" ")
      .replace(/:=[\s\S]*$/, "")
      .replace(/\s+/g, " ")
      .trim();

    catalog.push({
      name: `${moduleNamespace}.${name}`,
      short_name: name,
      module: moduleNamespace,
      kind,
      category,
      line: i + 1,
      doc: doc.replace(/`@combinator\[[^\]]+\]`\s*/, "").trim(),
      signature,
    });
  }

  return catalog;
}

/** Parse Lean 4.35 stderr/stdout into structured diagnostic objects. */
export function parseLeanDiagnostics(rawOutput) {
  const lines = rawOutput.split(/\r?\n/);
  const blocks = [];
  const headerRe = /^(.+?):(\d+):(\d+):\s*(error|warning|info)(?:\([^)]+\))?:\s*(.*)$/;

  let cur = null;
  for (const line of lines) {
    const m = line.match(headerRe);
    if (m) {
      if (cur) blocks.push(cur);
      cur = {
        file: m[1],
        line: Number(m[2]),
        col: Number(m[3]),
        severity: m[4],
        headline: m[5].trim(),
        bodyLines: [],
      };
    } else if (cur) {
      cur.bodyLines.push(line);
    }
  }
  if (cur) blocks.push(cur);

  return blocks
    .filter((b) => b.severity === "error" || b.severity === "warning")
    .map((b) => {
      const fullMessage = [b.headline, ...b.bodyLines].join("\n").trim();
      const hypotheses = [];
      let goal = null;

      // Extract hypotheses and `⊢ ...` goal from unsolved goals or tactic failure blocks
      const body = b.bodyLines;
      let capturingGoal = false;
      const goalLines = [];
      for (const bl of body) {
        const t = bl.trim();
        if (!t) {
          if (capturingGoal) capturingGoal = false;
          continue;
        }
        if (t.startsWith("⊢")) {
          capturingGoal = true;
          goalLines.push(t.slice(1).trim());
        } else if (capturingGoal && /^\s{2,}/.test(bl) && !t.startsWith("case ")) {
          goalLines.push(t);
        } else {
          capturingGoal = false;
          if (/^[A-Za-z_][A-Za-z0-9_'✝\s]*\s*:\s*.+/.test(t) && !t.startsWith("case ") && !t.startsWith("Note:") && !t.startsWith("Hint:")) {
            hypotheses.push(t);
          }
        }
      }

      if (goalLines.length > 0) {
        goal = goalLines.join(" ").replace(/\s+/g, " ").trim();
      } else {
        // Fallback: extract expected type from `type mismatch`
        const expectedMatch = fullMessage.match(/is expected to have type\s*\n\s*(.+)/);
        if (expectedMatch) {
          goal = expectedMatch[1].trim();
        }
      }

      let kind = "lean_error";
      const low = fullMessage.toLowerCase();
      if (b.severity === "warning") kind = "warning";
      else if (low.includes("unsolved goals")) kind = "unsolved_goals";
      else if (low.includes("type mismatch")) kind = "type_mismatch";
      else if (low.includes("unknown constant") || low.includes("unknown identifier")) kind = "unknown_identifier";
      else if (low.includes("deterministic timeout") || low.includes("heartbeats")) kind = "heartbeat_timeout";
      else if (low.includes("maximum recursion depth")) kind = "recursion_depth";
      else if (low.includes("tactic") && low.includes("failed")) kind = "tactic_failed";

      return {
        file: b.file,
        line: b.line,
        col: b.col,
        severity: b.severity,
        kind,
        message: b.headline,
        goal,
        hypotheses,
      };
    });
}

const COMBINATOR_MATCH_RULES = [
  {
    test: (txt) => /bvAddC|nobleBvAddC|\+\s*2\s*\^\s*64\s*\*/.test(txt),
    names: ["noble_bvAddC_nat", "noble_bvAddC_no_carry", "noble_radix64_chain3_add"],
    reason: "64-bit add carry decomposition / radix-2^64 limb addition",
    weight: 95,
  },
  {
    test: (txt) => /bvAdcC|nobleBvAdcC|if\s+\w+\s+then\s+1\s+else\s+0/.test(txt),
    names: ["noble_bvAdcC_nat", "noble_bvAdcC_no_carry", "noble_radix64_chain3_add"],
    reason: "64-bit add-with-carry (`adc`) carry decomposition",
    weight: 95,
  },
  {
    test: (txt) => /mulHi64|nobleMulHi64|\*\s*2\s*\^\s*64|2\s*\^\s*64\s*\*/.test(txt),
    names: ["noble_mul64_nat", "noble_mulHi64_lt_bound"],
    reason: "64x64->128-bit unsigned multiply high/low limb decomposition",
    weight: 92,
  },
  {
    test: (txt) => /2\s*\^\s*130\s*-\s*5|limbsVal|nobleLimbsVal3|%\s*\(2\s*\^/.test(txt),
    names: ["noble_pseudo_mersenne_fold", "noble_poly1305_split130_fold", "noble_radix64_chain3_add"],
    reason: "Pseudo-Mersenne / Poly1305 radix-2^130-5 modular reduction fold",
    weight: 94,
  },
  {
    test: (txt) => /rotateLeft|rotateRight/.test(txt),
    names: ["noble_bv64_rotl_rotr_inv", "noble_bv64_rotr_rotl_inv"],
    reason: "BitVec 64 rotate-left / rotate-right inverse identity",
    weight: 94,
  },
  {
    test: (txt) => /BitVec\s+64.*>>>|>>>/.test(txt),
    names: ["noble_bv64_ushr_toNat", "noble_poly1305_split130_fold"],
    reason: "BitVec 64 logical right shift to Nat division",
    weight: 86,
  },
  {
    test: (txt) => /BitVec\s+64.*<<<|<</.test(txt),
    names: ["noble_bv64_shl_toNat"],
    reason: "BitVec 64 logical left shift to Nat multiplication mod 2^64",
    weight: 86,
  },
  {
    test: (txt) => /&&&/.test(txt),
    names: ["noble_bv64_and_mask_toNat_le", "noble_bv64_and_pow2_sub_one_toNat", "noble_bv64_and_idem"],
    reason: "BitVec 64 bitmask upper bound / power-of-two mod reduction",
    weight: 88,
  },
  {
    test: (txt) => /\^\^\^/.test(txt),
    names: ["noble_bv64_xor_cancel_right"],
    reason: "BitVec 64 XOR cancellation identity",
    weight: 86,
  },
  {
    test: (txt) => /BitVec\.ofNat\s+64/.test(txt) && /[-+]/.test(txt),
    names: [
      "noble_bv64_sub_ofNat_sub_ofNat",
      "noble_bv64_sub_ofNat_add_ofNat",
      "noble_bv64_ofNat_add",
      "noble_bv64_add_ofNat_toNat",
      "noble_bv64_sub_ofNat_toNat",
    ],
    reason: "BitVec 64 stack/buffer offset normalization",
    weight: 88,
  },
  {
    test: (txt) => /zeroExtend|truncate|signExtend/.test(txt),
    names: ["noble_bv64_zeroExtend_truncate_eq", "noble_bv64_signExtend8_ofNat_lt128"],
    reason: "BitVec 64 zero/sign extension normalization",
    weight: 90,
  },
  {
    test: (txt) => /memFramePreserved|NobleFramePreserved|FramePreserved/.test(txt),
    names: [
      "noble_framePreserved_trans",
      "noble_framePreserved_refl",
      "noble_framePreserved_write_in",
      "noble_framePreserved_mono",
      "noble_framePreserved_disjoint_read",
    ],
    reason: "Memory frame preservation transitivity, write-in-writable, or disjoint read",
    weight: 95,
  },
  {
    test: (txt) => /rangesDisjoint|HalfOpenDisjoint|disjoint/i.test(txt),
    names: [
      "noble_halfOpenDisjoint_symm",
      "noble_halfOpenDisjoint_ne",
      "noble_halfOpenDisjoint_subrange_left",
    ],
    reason: "Half-open memory interval disjointness",
    weight: 90,
  },
  {
    test: (txt) => /CalleeSaved|calleeSaved|rbx|rbp|r12|r13|r14|r15/i.test(txt),
    names: [
      "noble_calleeSaved_trans",
      "noble_calleeSaved_update_caller_saved",
      "noble_calleeSaved_restore",
      "noble_calleeSaved_refl",
    ],
    reason: "Callee-saved GPR preservation across caller-saved writes or push/pop",
    weight: 92,
  },
  {
    test: (txt) => /CtLeakEvent|TraceBranchFree|isBranch|execLogged|PubEq|leak/i.test(txt),
    names: [
      "noble_ct_multi_step_secret_indep",
      "noble_ct_multi_step_branch_free",
      "noble_execLoggedN_append",
      "noble_traceBranchFree_append",
    ],
    reason: "Constant-time branchless leakage trace composition & secret-independence induction",
    weight: 95,
  },
  {
    test: (txt) => /chunkPopByte|chunkConsume|chunkDrop|flatten|List\.drop|decode.*At/i.test(txt),
    names: [
      "noble_chunkCursor_step_sound",
      "noble_chunkConsumeExpected_sound",
      "noble_chunkPopByte_sound",
      "noble_chunkDrop_sound",
      "noble_chunksLen_eq_flatten_length",
    ],
    reason: "O(1) stack-safe chunked machine-byte decode cursor step (8 MiB nanoda_bin safe)",
    weight: 94,
  },
  {
    test: (txt) => /ExecCert|checkExecCert|execMachineBytes|decodeInstrPrefix|CertStep|SymExpr64|CtTraceCert|ValidEntryState/i.test(txt),
    names: ["checkExecCert_sound", "checkExecCert", "decodeInstrPrefix_drop", "mkStepsFromPc", "unrollLoopSteps"],
    reason: "Reflective x86-64/SSE2 symbolic execution & constant-time certificate checker (`NobleReflectiveExecCertSem`)",
    weight: 98,
  },
  {
    test: (txt) => /ModPoly|checkModPolyEq|canonMod|modSub|nttEval|ntt_intt|ctEqBytes|zeroWipeOnErr/i.test(txt),
    names: ["checkModPolyEq_sound", "canonMod_add", "canonMod_mul", "ntt_intt_butterfly_roundtrip", "ctEqBytes_iff_eq"],
    reason: "Reflective modular polynomial ring / NTT / CT byte-equality combinator (`NobleReflectiveRingSem`)",
    weight: 96,
  },
  {
    test: (txt) => /NobleNonVacuous|∃/.test(txt),
    names: ["noble_nonvacuous_of_witness"],
    reason: "Constructive non-vacuity witness",
    weight: 80,
  },
];

// ============================================================================
// SECTION 4B: Proof Oracle v2 — Structured Diagnosis & Corpus Lemma Miner
// ============================================================================

const REFLECTIVE_COMBINATOR_MODULES = [
  "NobleOptionBTactics",
  "NobleReflectiveExecCertSem",
  "NobleReflectiveRingSem",
];

/** Extract hex/decimal instruction offsets / PCs referenced in a diagnostic or source line. */
export function extractInstructionOffsets(text) {
  const found = new Map();
  const addOffset = (offset, raw, source) => {
    if (!Number.isFinite(offset) || offset < 0 || offset > 0x100000) return;
    if (!found.has(offset)) {
      found.set(offset, { offset, hex: `0x${offset.toString(16)}`, raw, source });
    }
  };
  for (const m of text.matchAll(/\bdec_(?:[a-z0-9]+_)?0x([0-9a-fA-F]+)\b/g)) {
    addOffset(parseInt(m[1], 16), m[0], "decode_lemma");
  }
  for (const m of text.matchAll(/\b(?:pc|offset|rip)\s*(?::=|=|:)\s*(0x[0-9a-fA-F]+|\d+)\b/gi)) {
    const val = m[1].startsWith("0x") || m[1].startsWith("0X") ? parseInt(m[1], 16) : Number(m[1]);
    addOffset(val, m[0], "pc_field");
  }
  for (const m of text.matchAll(/\bfetchPc\s+(0x[0-9a-fA-F]+|\d+)\b/g)) {
    const val = m[1].startsWith("0x") ? parseInt(m[1], 16) : Number(m[1]);
    addOffset(val, m[0], "ct_trace_pc");
  }
  for (const m of text.matchAll(/\b(?:step|insn|instr)\s*#(\d+)\b/gi)) {
    addOffset(Number(m[1]), m[0], "step_index");
  }
  return [...found.values()].sort((a, b) => a.offset - b.offset);
}

/** Extract structured counterexample / witness details from a Lean 4.35 failure message. */
export function extractCounterexampleWitness(fullMessage, goal, expectedType, actualType) {
  const text = `${fullMessage || ""}\n${goal || ""}`;
  const low = text.toLowerCase();
  // 0. Lean 4.35 `Not a definitional equality: the left-hand side <LHS> is not definitionally equal to the right-hand side <RHS>`
  const lhsRhs = text.match(/the left-hand side\s+([\s\S]+?)\s+is not definitionally equal to the right-hand side\s+([^\n]+)/i);
  if (lhsRhs) {
    const lhs = lhsRhs[1].replace(/\s+/g, " ").trim();
    const rhs = lhsRhs[2].replace(/\s+/g, " ").trim();
    const chk = lhs.match(/\b(check[A-Za-z0-9_']+)\s+([A-Za-z0-9_.']+)/);
    if (chk && (rhs === "true" || rhs === "false")) {
      const obs = rhs === "true" ? "false" : "true";
      return {
        kind: "reflective_checker_rejected",
        checker: chk[1],
        certificate: chk[2],
        expected: rhs,
        observed: obs,
        summary: `Reflective checker \`${chk[1]} ${chk[2]}\` evaluated to \`${obs}\` instead of \`${rhs}\`.`,
      };
    }
    return {
      kind: "defeq_mismatch",
      expected: rhs,
      observed: lhs,
      summary: `Definitional equality failed: LHS \`${lhs}\` != RHS \`${rhs}\`.`,
    };
  }
  // 1. Reflective boolean certificate failure: `checkExecCert ... = true` reduced to `false = true`
  const boolEqFail = text.match(/\b(check[A-Za-z0-9_']+)\s+([A-Za-z0-9_.']+)\s*=\s*(true|false)\b/);
  if (boolEqFail && (low.includes("rfl") || low.includes("type mismatch") || low.includes("is not definitionally equal") || low.includes("expected to have type"))) {
    return {
      kind: "reflective_checker_rejected",
      checker: boolEqFail[1],
      certificate: boolEqFail[2],
      expected: boolEqFail[3],
      observed: boolEqFail[3] === "true" ? "false" : "true",
      summary: `Reflective checker \`${boolEqFail[1]} ${boolEqFail[2]}\` evaluated to \`${boolEqFail[3] === "true" ? "false" : "true"}\` instead of \`${boolEqFail[3]}\`.`,
    };
  }
  // 2. Concrete definitional-equality mismatch (`rfl` / `decide` / `type mismatch`)
  const defeqMatch = text.match(/has type\s+([\s\S]+?)\s+but is expected to have type\s+([^\n]+)/i);
  if (defeqMatch || (expectedType && actualType)) {
    const actual = (actualType || defeqMatch?.[1] || "").replace(/\s+/g, " ").trim();
    const expected = (expectedType || defeqMatch?.[2] || "").replace(/\s+/g, " ").trim();
    const concreteMismatch = /\b(?:false|true|none|some|0x[0-9a-fA-F]+|\d+)\b/.test(expected);
    return {
      kind: concreteMismatch ? "concrete_equality_mismatch" : "type_mismatch_witness",
      expected,
      observed: actual,
      summary: `Expected \`${expected}\` but got \`${actual}\`.`,
    };
  }
  // 3. Explicit `decide` counterexample failure (`tactic 'decide' proved that the proposition ... is false`)
  const decideFalse = text.match(/proved that the proposition\s+([\s\S]+?)\s+is false/i);
  if (decideFalse) {
    const prop = decideFalse[1].replace(/\s+/g, " ").trim();
    return {
      kind: "decide_refuted_proposition",
      expected: prop,
      observed: "false",
      summary: `Kernel \`decide\` refuted \`${prop}\` (evaluated to false).`,
    };
  }
  return null;
}

function tokenizeMathIdentifiers(text) {
  if (!text) return [];
  const raw = text.match(/[A-Za-z_][A-Za-z0-9_'.]*/g) || [];
  const stop = new Set([
    "Prop", "Type", "Nat", "Bool", "List", "Option", "Prod", "And", "Or", "Not", "Eq",
    "true", "false", "fun", "let", "by", "in", "of", "the", "to", "is", "has", "type",
    "error", "expected", "but", "got", "with", "for", "and", "or", "if", "then", "else",
  ]);
  return [...new Set(raw.filter((t) => t.length >= 3 && !stop.has(t)))];
}

/** Pure functional core: mine reusable public theorems/defs across an array of `{ module, path, text }`. */
export function mineCorpusLemmasFromFiles(fileEntries) {
  const lemmas = [];
  const byModule = {};

  for (const entry of fileEntries) {
    const mod = entry.module || path.basename(entry.path, ".lean");
    const clean = stripLeanComments(entry.text);
    const cleanLines = clean.split(/\r?\n/);
    const rawLines = entry.text.split(/\r?\n/);
    const isReflectiveLib = REFLECTIVE_COMBINATOR_MODULES.includes(mod);
    let modCount = 0;

    for (let i = 0; i < cleanLines.length; i++) {
      const trimmed = cleanLines[i].trimStart();
      if (trimmed.startsWith("private ")) continue;
      const m = trimmed.match(/^(theorem|lemma|def)\s+([A-Za-z0-9_'.]+)/);
      if (!m) continue;
      const kind = m[1];
      const shortName = m[2];
      // Skip noise helper defs in non-combinator modules unless theorem/lemma or reflective checker
      if (kind === "def" && !isReflectiveLib && !/^check|^eval|^mk|^unroll/i.test(shortName)) {
        continue;
      }
      const sigLines = [];
      for (let k = i; k < Math.min(cleanLines.length, i + 8); k++) {
        sigLines.push(cleanLines[k].trim());
        if (cleanLines[k].includes(":=") || cleanLines[k].includes("where")) break;
      }
      const signature = sigLines
        .join(" ")
        .replace(/:=[\s\S]*$/, "")
        .replace(/\s+/g, " ")
        .trim();
      if (signature.length < 8) continue;

      let doc = "";
      let j = i - 1;
      while (j >= 0 && rawLines[j].trim() === "") j--;
      if (j >= 0 && rawLines[j].includes("-/")) {
        const docLines = [];
        while (j >= 0) {
          docLines.unshift(rawLines[j]);
          if (rawLines[j].includes("/--")) break;
          j--;
        }
        doc = docLines.join(" ").replace(/\/--|-?\//g, "").replace(/\s+/g, " ").trim();
      }

      const tokens = tokenizeMathIdentifiers(`${shortName} ${signature} ${doc}`);
      lemmas.push({
        name: `${mod}.${shortName}`,
        short_name: shortName,
        module: mod,
        path: entry.path,
        kind,
        line: i + 1,
        reflective_combinator: isReflectiveLib,
        signature,
        doc,
        tokens,
      });
      modCount++;
    }
    byModule[mod] = modCount;
  }

  return {
    schema: "noble-proof-oracle-corpus-index/v1",
    files_indexed: fileEntries.length,
    total_lemmas: lemmas.length,
    reflective_combinator_count: lemmas.filter((l) => l.reflective_combinator).length,
    by_module: byModule,
    lemmas,
  };
}

/** Rank reusable corpus lemmas matching a goal/diagnostic text. */
export function suggestCorpusLemmasForGoal(diagText, corpusIndex, maxResults = 6) {
  const queryTokens = new Set(tokenizeMathIdentifiers(diagText));
  if (queryTokens.size === 0 || !corpusIndex?.lemmas?.length) return [];

  const scored = [];
  for (const lemma of corpusIndex.lemmas) {
    let overlap = 0;
    for (const tok of lemma.tokens) {
      if (queryTokens.has(tok)) overlap++;
    }
    if (overlap === 0) continue;
    const score = overlap * 20 + (lemma.reflective_combinator ? 35 : 0) + (lemma.kind === "theorem" ? 10 : 0);
    scored.push({
      name: lemma.name,
      short_name: lemma.short_name,
      module: lemma.module,
      kind: lemma.kind,
      line: lemma.line,
      reflective_combinator: lemma.reflective_combinator,
      score,
      signature: lemma.signature,
    });
  }

  return scored
    .sort((a, b) => b.score - a.score || a.name.localeCompare(b.name))
    .slice(0, maxResults);
}

/**
 * Pure Proof Oracle v2 structured diagnosis extractor.
 * Combines Lean 4.35 goal-state parsing, line/col & source snippet extraction,
 * instruction-offset extraction, counterexample witness synthesis, reflective
 * combinator matching (`NobleReflectiveExecCertSem`, `NobleReflectiveRingSem`,
 * `NobleOptionBTactics`), and corpus-mined lemma suggestions.
 */
export function extractStructuredDiagnosis(rawOutput, leanSource = "", catalog = [], corpusIndex = null) {
  const rawLines = rawOutput.split(/\r?\n/);
  const srcLines = leanSource ? leanSource.split(/\r?\n/) : [];
  const parsed = parseLeanDiagnostics(rawOutput);

  // Re-collect raw message blocks keyed by `line:col` for expected/actual & counterexample parsing
  const headerRe = /^(.+?):(\d+):(\d+):\s*(error|warning|info)(?:\([^)]+\))?:\s*(.*)$/;
  const rawBlocks = [];
  let cur = null;
  for (const line of rawLines) {
    const m = line.match(headerRe);
    if (m) {
      if (cur) rawBlocks.push(cur);
      cur = { line: Number(m[2]), col: Number(m[3]), severity: m[4], text: [m[5].trim()] };
    } else if (cur) {
      cur.text.push(line);
    }
  }
  if (cur) rawBlocks.push(cur);
  const filteredBlocks = rawBlocks.filter((b) => b.severity === "error" || b.severity === "warning");

  return parsed.map((d, idx) => {
    const fullText = filteredBlocks[idx] ? filteredBlocks[idx].text.join("\n") : d.message;
    const sourceLine = d.line >= 1 && d.line <= srcLines.length ? srcLines[d.line - 1].trim() : null;
    const actualMatch = fullText.match(/has type\s*\n?\s*([^\n]+)/);
    const expectedMatch = fullText.match(/is expected to have type\s*\n?\s*([^\n]+)/);
    const actualType = actualMatch ? actualMatch[1].trim() : null;
    const expectedType = expectedMatch ? expectedMatch[1].trim() : null;

    const searchContext = [d.message, fullText, d.goal || "", ...(d.hypotheses || []), sourceLine || ""].join("\n");
    const instructionOffsets = extractInstructionOffsets(searchContext);
    const counterexampleWitness = extractCounterexampleWitness(fullText, d.goal, expectedType, actualType);
    const suggestedCombinators = suggestCombinatorsForDiagnostic(
      { ...d, message: `${d.message}\n${sourceLine || ""}\n${expectedType || ""}` },
      catalog,
    );
    const suggestedCorpusLemmas = corpusIndex
      ? suggestCorpusLemmasForGoal(searchContext, corpusIndex, 5)
      : [];

    return {
      ...d,
      source_line: sourceLine,
      expected_type: expectedType,
      actual_type: actualType,
      instruction_offsets: instructionOffsets,
      counterexample_witness: counterexampleWitness,
      suggested_combinators: suggestedCombinators,
      suggested_corpus_lemmas: suggestedCorpusLemmas,
    };
  });
}

/** Match a parsed Lean diagnostic against the indexed `NobleOptionBTactics` combinator catalog. */
export function suggestCombinatorsForDiagnostic(diag, catalog) {
  const byShort = new Map(catalog.map((c) => [c.short_name, c]));
  const combinedText = [diag.goal || "", ...(diag.hypotheses || []), diag.message || ""].join("\n");
  const scored = new Map();

  for (const rule of COMBINATOR_MATCH_RULES) {
    if (rule.test(combinedText)) {
      for (const shortName of rule.names) {
        const entry = byShort.get(shortName);
        if (!entry) continue;
        const prev = scored.get(entry.name);
        if (!prev || rule.weight > prev.score) {
          scored.set(entry.name, {
            name: entry.name,
            short_name: entry.short_name,
            category: entry.category,
            score: rule.weight,
            reason: rule.reason,
            signature: entry.signature,
          });
        }
      }
    }
  }

  // Always offer `noble_ladder` / `noble_first` on unsolved goals or timeouts
  if (diag.kind === "heartbeat_timeout" || diag.kind === "recursion_depth") {
    for (const fallback of ["noble_ladder", "noble_first", "noble_chunkCursor_step_sound"]) {
      const entry = byShort.get(fallback);
      if (entry && !scored.has(entry.name)) {
        scored.set(entry.name, {
          name: entry.name,
          short_name: entry.short_name,
          category: entry.category,
          score: 85,
          reason: "Heartbeat/recursion isolation or O(1) stack-safe chunked decode",
          signature: entry.signature,
        });
      }
    }
  } else if (scored.size === 0 && (diag.kind === "unsolved_goals" || diag.kind === "tactic_failed")) {
    const ladder = byShort.get("noble_ladder");
    if (ladder) {
      scored.set(ladder.name, {
        name: ladder.name,
        short_name: ladder.short_name,
        category: ladder.category,
        score: 60,
        reason: "Heartbeat-bounded pure-Lean 4.35 discharger ladder",
        signature: ladder.signature,
      });
    }
  }

  return [...scored.values()].sort((a, b) => b.score - a.score || a.name.localeCompare(b.name)).slice(0, 6);
}

// ============================================================================
// SECTION 5: Functional Core — DreamCoder Pattern Distiller (`distill`)
// ============================================================================

const DISTILL_PATTERNS = [
  {
    pattern_id: "per-pc-decode-lemmas",
    regex: /^(?:private\s+)?theorem\s+dec_(?:[a-z0-9]+_)?0x[0-9a-fA-F]+/gm,
    existing_combinator: "NobleOptionBTactics.noble_chunkCursor_step_sound",
    est_loc_per_hit: 1,
    suggestion: "Replace repeated per-offset `dec_*0x...` decode lemmas with chunked cursor steps via `noble_chunkCursor_step_sound`.",
  },
  {
    pattern_id: "simd-xmm-lane-rotate-algebra",
    regex: /\b(xmmOfDwords|xmmRotr32|xmmRotl32|xmmShufD|xmmShufPs|BitVec\.rotateRight|BitVec\.rotateLeft)\b/g,
    existing_combinator: "NobleOptionBTactics.noble_bv64_rotr_rotl_inv",
    est_loc_per_hit: 2,
    suggestion: "Reuse shared XMM lane-wise rotate/shuffle normalization combinators (`xmmRotr32_ofDwords`, `ushr_or_shl_eq_rotateRight`, `noble_bv64_rotr_rotl_inv`) across ChaCha20/BLAKE3 SIMD byte proofs.",
  },
  {
    pattern_id: "bv64-toNat-eq-boilerplate",
    regex: /apply\s+BitVec\.eq_of_toNat_eq/g,
    existing_combinator: "NobleOptionBTactics.noble_bv64_sub_ofNat_sub_ofNat",
    est_loc_per_hit: 3,
    suggestion: "Factor repeated `apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_*]; omega` blocks into `NobleOptionBTactics.noble_bv64_*` normalization combinators.",
  },
  {
    pattern_id: "carry-mul-adc-decomposition",
    regex: /\b(bvAddC|bvAdcC|mulHi64|limbsVal)\b/g,
    existing_combinator: "NobleOptionBTactics.noble_radix64_chain3_add",
    est_loc_per_hit: 2,
    suggestion: "Reuse `noble_bvAddC_nat`, `noble_bvAdcC_nat`, `noble_mul64_nat`, and `noble_poly1305_split130_fold` instead of local private arithmetic lemmas.",
  },
  {
    pattern_id: "frame-preservation-chains",
    regex: /\b(memFramePreserved|writeU64_preserves_frame|writeU8Bv_preserves_frame|rangesDisjoint)\b/g,
    existing_combinator: "NobleOptionBTactics.noble_framePreserved_trans",
    est_loc_per_hit: 2,
    suggestion: "Factor frame preservation transitivity and disjoint-interval checks through `NobleOptionBTactics.noble_framePreserved_*` and `noble_halfOpenDisjoint_*`.",
  },
  {
    pattern_id: "ct-leakage-trace-induction",
    regex: /\b(CtLeakEvent|instLeakEvents|execRALinkedCtLogged|stepRALinkedCtLogged)\b/g,
    existing_combinator: "NobleOptionBTactics.noble_ct_multi_step_secret_indep",
    est_loc_per_hit: 3,
    suggestion: "Reuse `noble_ct_multi_step_secret_indep` and `noble_ct_multi_step_branch_free` for straight-line constant-time trace proofs.",
  },
  {
    pattern_id: "chunked-byte-cursor-boilerplate",
    regex: /\b(popByte|consumeExpected|dropChunks|popFromRest|consumeBytes)\b/g,
    existing_combinator: "NobleOptionBTactics.noble_chunkConsumeExpected_sound",
    est_loc_per_hit: 4,
    suggestion: "Replace local chunked byte cursor definitions/proofs with shared `nobleChunkPopByte` / `nobleChunkConsumeExpected` / `nobleChunkDrop` combinators.",
  },
  {
    pattern_id: "simp-omega-leaf-closers",
    regex: /simp\s+only\s*\[[^\]]+\];\s*omega/g,
    existing_combinator: "NobleOptionBTactics.noble_ladder",
    est_loc_per_hit: 1,
    suggestion: "Discharge repeated `simp only [...]; omega` leaves via heartbeat-isolated `noble_ladder [...]`.",
  },
];

/** Mine recurring proof patterns and compute theorem/LOC metrics for a Lean file. */
export function distillLeanSource(displayPath, text, catalog = []) {
  const cleanText = stripLeanComments(text);
  const metrics = computeLeanMetrics(text);
  const catalogNames = new Set(catalog.map((c) => c.name));

  const candidateCombinators = [];
  for (const pat of DISTILL_PATTERNS) {
    pat.regex.lastIndex = 0;
    const matches = cleanText.match(pat.regex);
    const occurrences = matches ? matches.length : 0;
    if (occurrences >= 2) {
      candidateCombinators.push({
        pattern_id: pat.pattern_id,
        occurrences,
        estimated_loc_savings: occurrences * pat.est_loc_per_hit,
        existing_combinator: pat.existing_combinator,
        available_in_library: catalogNames.size === 0 || catalogNames.has(pat.existing_combinator),
        sublemma_classification: "simpler",
        suggestion: pat.suggestion,
      });
    }
  }

  candidateCombinators.sort(
    (a, b) => b.estimated_loc_savings - a.estimated_loc_savings || b.occurrences - a.occurrences,
  );

  return {
    file: displayPath,
    ...metrics,
    candidate_combinators: candidateCombinators,
  };
}

// ============================================================================
// SECTION 6: Functional Core — Critique Packets & Terrane Proof-Review Loop
// ============================================================================

/** Render a Terrane-style focused critique packet for a ranked proof-review candidate. */
export function renderCritiquePacket(candidate, policy = DEFAULT_POLICY) {
  const maxFindings = policy.max_packet_findings ?? 8;
  const shown = candidate.findings.slice(0, maxFindings);
  const contract = policy.critique_contract ?? DEFAULT_POLICY.critique_contract;

  const lines = [
    `# Noble Proof-Review Critique Packet: \`${candidate.path}\``,
    "",
    `- **Domain:** \`${candidate.domain}\``,
    `- **Rank Score:** \`${candidate.score}\``,
    `- **Findings Included:** ${shown.length} / ${candidate.findings.length}`,
    `- **Allowed Progress Classification:** \`${contract.progress_classifications.join("`, `")}\``,
    `- **Blocked Classifications (NOT progress):** \`${contract.blocked_classifications.join("`, `")}\``,
    `- **Trust-Boundary Expansion:** FORBIDDEN (\`forbid_trust_boundary_expansion: ${contract.forbid_trust_boundary_expansion}\`)`,
    `- **Spec Weakening:** FORBIDDEN (\`forbid_spec_weakening: ${contract.forbid_spec_weakening}\`)`,
    "",
    "## Scanner Findings",
    "",
  ];

  for (const f of shown) {
    lines.push(`- **${f.rule_id}** (score ${f.score}, line ${f.line ?? 1}): ${f.title}`);
    lines.push(`  - ${f.detail}`);
  }

  lines.push(
    "",
    "## Mandatory Critique Output Contract (Terrane FCIS Discipline)",
    "",
    ...contract.rules.map((r, idx) => `${idx + 1}. ${r}`),
    "",
    "## Proposed Sub-Lemma Classification Table",
    "",
    "| Proposal | Classification (`simpler \\| equivalent \\| stronger \\| unknown`) | Actionable? | Counterexample / Proof Obligation |",
    "| --- | --- | --- | --- |",
    "| _(fill during review)_ | `unknown` | `no` | _(must prove strictly simpler without weakening spec or expanding TCB)_ |",
    "",
  );

  return lines.join("\n");
}

/**
 * Pure Terrane-style bounded proof-review loop planner.
 * Enforces all fail-closed stop conditions in deterministic order:
 *   1. push-disabled
 *   2. max-iterations-exceeded
 *   3. dirty-tree
 *   4. no-native-axioms
 *   5. no-weakened-spec
 *   6. trust-boundary-only
 *   7. unsupported-apply-pattern (in `apply` mode)
 */
export function planReviewLoop(inputs, policy = DEFAULT_POLICY) {
  const {
    mode = policy.loop.default_mode,
    maxIterations = policy.loop.default_max_iterations,
    pushRequested = false,
    dirtyFiles = [],
    scanResult,
  } = inputs;

  const validModes = new Set((policy.loop.modes || []).map((m) => m.name));
  const evaluated = [];

  const stop = (reason, detail) => ({
    schema: "noble-proof-review-loop-receipt/v1",
    status: "stopped",
    mode,
    max_iterations: maxIterations,
    stop_reason: reason,
    stop_detail: detail,
    evaluated_stop_conditions: evaluated,
    selected_candidate: null,
    change_slug: null,
    apply_recipe: null,
    validation_plan: [],
    critique_contract: policy.critique_contract,
  });

  if (!validModes.has(mode)) {
    evaluated.push({ id: "invalid-mode", triggered: true, detail: `unknown mode \`${mode}\`` });
    return stop("invalid-mode", `Mode \`${mode}\` is not one of: ${[...validModes].join(", ")}`);
  }

  // 1. push-disabled
  const pushBlocked = pushRequested && Boolean(policy.loop.no_push_default);
  evaluated.push({
    id: "push-disabled",
    triggered: pushBlocked,
    detail: pushBlocked
      ? "Remote push requested while `no_push_default = true`."
      : "Push not requested (no-push default respected).",
  });
  if (pushBlocked) {
    return stop("push-disabled", "Pushing is forbidden by policy (`no_push_default = true`).");
  }

  // 2. max-iterations-exceeded
  const maxLimit = policy.loop.max_iterations_limit ?? 3;
  const badBudget = !Number.isInteger(maxIterations) || maxIterations < 1 || maxIterations > maxLimit;
  evaluated.push({
    id: "max-iterations-exceeded",
    triggered: badBudget,
    detail: badBudget
      ? `Requested max_iterations=${maxIterations} outside 1..=${maxLimit}.`
      : `Iteration budget ${maxIterations} <= ${maxLimit}.`,
  });
  if (badBudget) {
    return stop(
      "max-iterations-exceeded",
      `Iteration budget \`${maxIterations}\` must be between 1 and ${maxLimit}.`,
    );
  }

  // 3. dirty-tree
  const isDirty = dirtyFiles.length > 0;
  evaluated.push({
    id: "dirty-tree",
    triggered: isDirty,
    detail: isDirty
      ? `Worktree has ${dirtyFiles.length} uncommitted/untracked path(s): ${dirtyFiles.slice(0, 5).join(", ")}`
      : "Git worktree is clean.",
  });
  if (isDirty) {
    return stop(
      "dirty-tree",
      `Refusing to run proof-review loop on dirty worktree (${dirtyFiles.length} dirty paths).`,
    );
  }

  // 4. no-native-axioms
  const leanForbidden = (scanResult?.candidates || []).filter((c) =>
    c.findings.some((f) => f.rule_id === "lean-forbidden-token"),
  );
  evaluated.push({
    id: "no-native-axioms",
    triggered: leanForbidden.length > 0,
    detail:
      leanForbidden.length > 0
        ? `Forbidden Lean tokens found in: ${leanForbidden.map((c) => c.path).join(", ")}`
        : "Zero forbidden Lean tokens (`sorry`/`admit`/`native_decide`/`bv_decide`).",
  });
  if (leanForbidden.length > 0) {
    return stop(
      "no-native-axioms",
      `Forbidden Lean token(s) detected in ${leanForbidden[0].path}; Option B loop halted fail-closed.`,
    );
  }

  // 5. no-weakened-spec (missing ensures on verified pub fn is a hard spec regression blocker)
  const missingEnsures = (scanResult?.candidates || []).filter((c) =>
    c.findings.some((f) => f.rule_id === "verus-missing-ensures"),
  );
  evaluated.push({
    id: "no-weakened-spec",
    triggered: missingEnsures.length > 0,
    detail:
      missingEnsures.length > 0
        ? `Missing Verus \`ensures\` clauses in: ${missingEnsures.map((c) => c.path).join(", ")}`
        : "All verified Verus `pub fn` items carry explicit `ensures` clauses.",
  });
  if (missingEnsures.length > 0) {
    return stop(
      "no-weakened-spec",
      `Verified Verus \`pub fn\` missing \`ensures\` in ${missingEnsures[0].path}; add explicit postcondition before running loop.`,
    );
  }

  // 6. trust-boundary-only
  const skipTrust = new Set(policy.loop.skip_trust_boundary_rules || []);
  const allCandidates = scanResult?.candidates || [];
  const actionable = allCandidates.filter((c) =>
    c.findings.some((f) => !skipTrust.has(f.rule_id)),
  );
  const onlyTrustBoundaries = allCandidates.length > 0 && actionable.length === 0;
  evaluated.push({
    id: "trust-boundary-only",
    triggered: onlyTrustBoundaries,
    detail: onlyTrustBoundaries
      ? "All remaining scanner findings are trust-boundary review markers only."
      : `${actionable.length} actionable candidate(s) available.`,
  });
  if (onlyTrustBoundaries) {
    return stop(
      "trust-boundary-only",
      "Only trust-boundary findings remain; automatic proof-review loop refuses to touch trust boundaries.",
    );
  }

  if (actionable.length === 0) {
    return stop("no-candidate", "No actionable proof-review candidates found.");
  }

  // Deterministic preference ranking (mirrors Terrane's preferred_candidate_rules order)
  const prefOrder = policy.loop.preferred_candidate_rules || [];
  const prefRank = (cand) => {
    let best = Number.MAX_SAFE_INTEGER;
    for (const f of cand.findings) {
      const idx = prefOrder.indexOf(f.rule_id);
      if (idx !== -1 && idx < best) best = idx;
    }
    return best;
  };

  const sortedActionable = [...actionable].sort(
    (a, b) => prefRank(a) - prefRank(b) || b.score - a.score || a.path.localeCompare(b.path),
  );
  const selected = sortedActionable[0];

  // 7. unsupported-apply-pattern (only checked in `apply` mode)
  let applyRecipe = null;
  if (mode === "apply") {
    const selectedRules = new Set(selected.findings.map((f) => f.rule_id));
    const hasTrustMarker = selected.findings.some((f) => skipTrust.has(f.rule_id));
    applyRecipe =
      (policy.loop.apply_recipes || []).find(
        (r) => selectedRules.has(r.rule_id) && (!r.requires_no_trust_markers || !hasTrustMarker),
      ) || null;
    const unsupported = applyRecipe === null;
    evaluated.push({
      id: "unsupported-apply-pattern",
      triggered: unsupported,
      detail: unsupported
        ? `Candidate \`${selected.path}\` has no registered deterministic apply recipe.`
        : `Matched apply recipe \`${applyRecipe.id}\`.`,
    });
    if (unsupported) {
      return stop(
        "unsupported-apply-pattern",
        `Apply mode refuses \`${selected.path}\`: no safe deterministic recipe matched.`,
      );
    }
  }

  const slugBase = path
    .basename(selected.path)
    .replace(/\.(rs|lean)$/, "")
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, "-")
    .replace(/^-|-$/g, "");
  const changeSlug = `${policy.loop.slug_prefix}-${slugBase}`;
  const validationPlan = (policy.loop.validation_commands || []).filter((cmd) =>
    cmd.modes.includes(mode),
  );

  return {
    schema: "noble-proof-review-loop-receipt/v1",
    status: "ready",
    mode,
    max_iterations: maxIterations,
    stop_reason: null,
    stop_detail: null,
    evaluated_stop_conditions: evaluated,
    selected_candidate: {
      path: selected.path,
      domain: selected.domain,
      score: selected.score,
      rule_ids: [...new Set(selected.findings.map((f) => f.rule_id))].sort(),
    },
    change_slug: changeSlug,
    apply_recipe: applyRecipe,
    validation_plan: validationPlan,
    critique_contract: policy.critique_contract,
  };
}

// ============================================================================
// SECTION 7: Imperative Shell — Policy Loader, Subcommands & CLI
// ============================================================================

export function loadPolicy(root, nickelBin = PINNED_NICKEL_BIN) {
  const policyPath = path.join(root, "proof-review", "policy.ncl");
  if (fs.existsSync(policyPath) && fs.existsSync(nickelBin)) {
    const res = spawnSync(nickelBin, ["export", "--format", "json", policyPath], {
      encoding: "utf8",
      timeout: 10000,
    });
    if (res.status === 0 && res.stdout) {
      return { policy: JSON.parse(res.stdout), source: "nickel-export", policy_path: policyPath };
    }
  }
  return { policy: DEFAULT_POLICY, source: "builtin-default", policy_path: policyPath };
}

function listFilesWithExt(dir, ext) {
  if (!fs.existsSync(dir)) return [];
  return fs
    .readdirSync(dir)
    .filter((f) => f.endsWith(ext))
    .sort()
    .map((f) => path.join(dir, f));
}

export function runScan(opts = {}) {
  const root = path.resolve(opts.root || process.cwd());
  const { policy, source: policySource } = loadPolicy(root, opts.nickelBin);
  const maxCandidates = opts.max ?? policy.max_candidates ?? 12;

  const verusDirs = [
    path.join(root, policy.verus_core.src_dir),
    ...(Array.isArray(policy.verus_core.extra_src_dirs)
      ? policy.verus_core.extra_src_dirs.map((d) => path.join(root, d))
      : [path.join(root, "crates/noble-pcc-elf-core/src")]),
  ];
  const leanDir = path.join(root, policy.lean_option_b.proof_dir);

  const verusFiles = [...new Set(verusDirs.flatMap((d) => listFilesWithExt(d, ".rs")))].sort();
  const leanFiles = listFilesWithExt(leanDir, ".lean");

  const verusReports = verusFiles.map((abs) => {
    const rel = path.relative(root, abs).replaceAll("\\", "/");
    return scanVerusFile(rel, fs.readFileSync(abs, "utf8"), policy);
  });

  const leanReports = leanFiles.map((abs) => {
    const rel = path.relative(root, abs).replaceAll("\\", "/");
    return scanLeanFile(rel, fs.readFileSync(abs, "utf8"), policy);
  });

  const allCandidates = [...verusReports, ...leanReports]
    .filter((r) => r.findings.length > 0)
    .sort((a, b) => b.score - a.score || a.path.localeCompare(b.path));

  const topCandidates = allCandidates.slice(0, maxCandidates);
  const packets = topCandidates.map((c) => ({
    path: c.path,
    packet_markdown: renderCritiquePacket(c, policy),
  }));

  if (opts.writeReport) {
    const outPath = path.resolve(root, opts.writeReport);
    fs.mkdirSync(path.dirname(outPath), { recursive: true });
    fs.writeFileSync(outPath, formatScanMarkdown(topCandidates, verusReports, leanReports), "utf8");
  }

  if (opts.writePackets) {
    const pktDir = path.resolve(root, opts.writePackets);
    fs.mkdirSync(pktDir, { recursive: true });
    for (const p of packets) {
      const safeName = p.path.replace(/[^A-Za-z0-9_.-]+/g, "_") + ".md";
      fs.writeFileSync(path.join(pktDir, safeName), p.packet_markdown, "utf8");
    }
  }

  const verusSummary = {
    files_scanned: verusReports.length,
    checked_pub_fns: verusReports.reduce((s, r) => s + r.checked_pub_fns, 0),
    exempt_pub_fns: verusReports.reduce((s, r) => s + r.exempt_pub_fns, 0),
    missing_ensures: verusReports.reduce((s, r) => s + r.missing_ensures, 0),
    vacuous_ensures: verusReports.reduce((s, r) => s + r.vacuous_ensures, 0),
    trust_markers: verusReports.reduce((s, r) => s + r.trust_markers, 0),
  };

  const leanSummary = {
    files_scanned: leanReports.length,
    canonical_files_scanned: leanReports.filter((r) => r.canonical).length,
    total_theorems: leanReports.reduce((s, r) => s + r.metrics.theorem_count, 0),
    total_proof_loc: leanReports.reduce((s, r) => s + r.metrics.proof_loc, 0),
    forbidden_tokens: leanReports.reduce((s, r) => s + r.forbidden_tokens, 0),
    legacy_forbidden_tokens: leanReports.reduce((s, r) => s + r.legacy_forbidden_tokens, 0),
    trust_markers: leanReports.reduce((s, r) => s + r.trust_markers, 0),
  };

  const ok =
    verusSummary.missing_ensures === 0 &&
    verusSummary.vacuous_ensures === 0 &&
    leanSummary.forbidden_tokens === 0;

  return {
    schema: "noble-proof-oracle-scan/v1",
    ok,
    policy_source: policySource,
    verus_summary: verusSummary,
    lean_summary: leanSummary,
    total_candidates: allCandidates.length,
    candidates: topCandidates,
    critique_packets: packets,
  };
}

function formatScanMarkdown(topCandidates, verusReports, leanReports) {
  const lines = [
    "# Noble Proof-Review Candidates",
    "",
    `- Verus files scanned: ${verusReports.length}`,
    `- Lean Option B files scanned: ${leanReports.length}`,
    `- Top candidates listed: ${topCandidates.length}`,
    "",
  ];
  for (const c of topCandidates) {
    lines.push(`### \`${c.path}\` (domain ${c.domain}, score ${c.score})`);
    for (const f of c.findings) {
      lines.push(`- **${f.rule_id}** (line ${f.line ?? 1}): ${f.title}`);
    }
    lines.push("");
  }
  return lines.join("\n");
}

/** Imperative wrapper: scan `verification/gpu-lower/proofs/*.lean` and build the corpus lemma index. */
export function mineCorpusLemmas(proofDir) {
  const dir = path.resolve(proofDir);
  const files = listFilesWithExt(dir, ".lean");
  const entries = files.map((abs) => ({
    module: path.basename(abs, ".lean"),
    path: path.basename(abs),
    text: fs.readFileSync(abs, "utf8"),
  }));
  return mineCorpusLemmasFromFiles(entries);
}

/** Load and combine all reflective & tactic combinator catalogs from `proofDir`. */
export function loadCombinedCombinatorCatalog(proofDir, primaryCombinatorsPath = null) {
  const catalog = [];
  const primary = primaryCombinatorsPath || path.join(proofDir, "NobleOptionBTactics.lean");
  if (fs.existsSync(primary)) {
    catalog.push(...indexCombinatorCatalog(fs.readFileSync(primary, "utf8"), "NobleOptionBTactics"));
  }
  for (const mod of ["NobleReflectiveExecCertSem", "NobleReflectiveRingSem"]) {
    const p = path.join(proofDir, `${mod}.lean`);
    if (fs.existsSync(p)) {
      catalog.push(...indexCombinatorCatalog(fs.readFileSync(p, "utf8"), mod));
    }
  }
  return catalog;
}

export function runDiagnose(opts = {}) {
  const leanFile = opts.lean ? path.resolve(opts.lean) : null;
  if (!leanFile || !fs.existsSync(leanFile)) {
    throw new Error(`diagnose: Lean file not found: ${opts.lean}`);
  }
  const leanBin = opts.leanBin || PINNED_LEAN_BIN;
  const timeoutMs = Number(opts.timeoutMs ?? 15000);
  const root = path.resolve(opts.root || process.cwd());
  const proofDir = path.resolve(opts.proofDir || path.join(root, "verification/gpu-lower/proofs"));
  const combinatorsPath = opts.combinators ? path.resolve(opts.combinators) : null;

  const catalog = loadCombinedCombinatorCatalog(proofDir, combinatorsPath);
  const corpusIndex = fs.existsSync(proofDir) ? mineCorpusLemmas(proofDir) : null;
  const leanSource = fs.readFileSync(leanFile, "utf8");

  const env = { ...process.env };
  const leanDir = path.dirname(leanBin);
  env.PATH = `${leanDir}:${env.PATH || ""}`;
  if (opts.leanPath) {
    env.LEAN_PATH = opts.leanPath;
  }

  const start = performance.now();
  const proc = spawnSync(leanBin, [leanFile], {
    encoding: "utf8",
    timeout: timeoutMs,
    env,
    maxBuffer: 16 * 1024 * 1024,
  });
  const elapsedMs = Math.round(performance.now() - start);
  const timedOut = proc.error?.code === "ETIMEDOUT" || proc.signal === "SIGTERM";
  const combinedOut = `${proc.stdout || ""}\n${proc.stderr || ""}`.trim();

  const diagnostics = extractStructuredDiagnosis(combinedOut, leanSource, catalog, corpusIndex);

  if (timedOut) {
    const td = {
      file: leanFile,
      line: 1,
      col: 1,
      severity: "error",
      kind: "heartbeat_timeout",
      message: `Lean timed out after ${timeoutMs}ms`,
      goal: null,
      hypotheses: [],
      source_line: null,
      expected_type: null,
      actual_type: null,
      instruction_offsets: [],
      counterexample_witness: null,
      suggested_corpus_lemmas: [],
    };
    diagnostics.push({
      ...td,
      suggested_combinators: suggestCombinatorsForDiagnostic(td, catalog),
    });
  }

  return {
    schema: "noble-proof-oracle-diagnose/v2",
    ok: !timedOut && proc.status === 0,
    elapsed_ms: elapsedMs,
    lean_file: leanFile,
    exit_code: proc.status,
    timed_out: timedOut,
    combinator_catalog_size: catalog.length,
    corpus_lemmas_indexed: corpusIndex ? corpusIndex.total_lemmas : 0,
    diagnostics,
  };
}

export function runDistill(opts = {}) {
  const leanFile = opts.lean ? path.resolve(opts.lean) : null;
  if (!leanFile || !fs.existsSync(leanFile)) {
    throw new Error(`distill: Lean file not found: ${opts.lean}`);
  }
  const root = path.resolve(opts.root || process.cwd());
  const combinatorsPath = path.resolve(
    opts.combinators || path.join(root, "verification/gpu-lower/proofs/NobleOptionBTactics.lean"),
  );
  const catalog = fs.existsSync(combinatorsPath)
    ? indexCombinatorCatalog(fs.readFileSync(combinatorsPath, "utf8"))
    : [];

  const rel = path.relative(root, leanFile).replaceAll("\\", "/");
  const text = fs.readFileSync(leanFile, "utf8");
  return {
    schema: "noble-proof-oracle-distill/v1",
    ...distillLeanSource(rel, text, catalog),
  };
}

function getDirtyGitFiles(root) {
  const res = spawnSync("git", ["status", "--short", "--untracked-files=all"], {
    cwd: root,
    encoding: "utf8",
    timeout: 5000,
  });
  if (res.status !== 0) return [];
  return (res.stdout || "")
    .split(/\r?\n/)
    .map((l) => l.trimEnd())
    .filter((l) => l.length > 3)
    .map((l) => l.slice(3).trim());
}

export function runReviewLoop(opts = {}) {
  const root = path.resolve(opts.root || process.cwd());
  const { policy, source: policySource } = loadPolicy(root, opts.nickelBin);
  const mode = opts.mode || policy.loop.default_mode;
  const maxIterations = Number(opts.maxIterations ?? policy.loop.default_max_iterations);
  const pushRequested = Boolean(opts.push);
  const dirtyFiles = opts.overrideDirtyFiles ?? getDirtyGitFiles(root);
  const scanResult = opts.overrideScanResult ?? runScan({ root, nickelBin: opts.nickelBin });

  const plan = planReviewLoop(
    { mode, maxIterations, pushRequested, dirtyFiles, scanResult },
    policy,
  );

  const receiptBody = {
    ...plan,
    policy_source: policySource,
    verus_summary: scanResult.verus_summary,
    lean_summary: scanResult.lean_summary,
  };
  const canonicalJson = JSON.stringify(receiptBody, null, 2);
  const receiptSha256 = crypto.createHash("sha256").update(canonicalJson).digest("hex");
  const fullReceipt = { ...receiptBody, receipt_sha256: receiptSha256 };

  if (opts.receiptDir !== false) {
    const receiptDir = path.resolve(root, opts.receiptDir || policy.loop.receipt_dir);
    fs.mkdirSync(receiptDir, { recursive: true });
    const receiptPath = path.join(receiptDir, "proof-review-loop.json");
    fs.writeFileSync(receiptPath, JSON.stringify(fullReceipt, null, 2) + "\n", "utf8");
    fullReceipt.receipt_path = receiptPath;
  }

  return fullReceipt;
}

// ============================================================================
// SECTION 8: CLI Argument Parser & Entrypoint
// ============================================================================

function parseCliArgs(argv) {
  const [subcmd, ...rest] = argv;
  const opts = {};
  for (let i = 0; i < rest.length; i++) {
    const arg = rest[i];
    if (arg === "--root") opts.root = rest[++i];
    else if (arg === "--max") opts.max = Number(rest[++i]);
    else if (arg === "--format") opts.format = rest[++i];
    else if (arg === "--write-report") opts.writeReport = rest[++i];
    else if (arg === "--write-packets") opts.writePackets = rest[++i];
    else if (arg === "--lean") opts.lean = rest[++i];
    else if (arg === "--timeout-ms") opts.timeoutMs = Number(rest[++i]);
    else if (arg === "--lean-bin") opts.leanBin = rest[++i];
    else if (arg === "--lean-path") opts.leanPath = rest[++i];
    else if (arg === "--proof-dir") opts.proofDir = rest[++i];
    else if (arg === "--query") opts.query = rest[++i];
    else if (arg === "--combinators") opts.combinators = rest[++i];
    else if (arg === "--mode") opts.mode = rest[++i];
    else if (arg === "--max-iterations") opts.maxIterations = Number(rest[++i]);
    else if (arg === "--receipt-dir") opts.receiptDir = rest[++i];
    else if (arg === "--no-write-receipt") opts.receiptDir = false;
    else if (arg === "--push") opts.push = true;
    else if (arg === "--help" || arg === "-h") opts.help = true;
    else throw new Error(`Unknown flag: ${arg}`);
  }
  return { subcmd, opts };
}

function usage() {
  return [
    "noble-proof-oracle.mjs — Sub-Second Structured Proof Oracle & Proof-Review Loop",
    "",
    "Subcommands:",
    "  scan        [--root DIR] [--max N] [--format json|md] [--write-report PATH] [--write-packets DIR]",
    "  diagnose    --lean FILE [--timeout-ms 15000] [--proof-dir DIR] [--lean-bin PATH] [--lean-path DIR] [--combinators FILE]",
    "  distill     --lean FILE [--combinators FILE]",
    "  mine        [--root DIR] [--proof-dir DIR] [--query TEXT]",
    "  review-loop --mode dry-run|assisted|apply [--root DIR] [--max-iterations 1] [--push] [--receipt-dir DIR]",
  ].join("\n");
}

if (import.meta.main) {
  try {
    const { subcmd, opts } = parseCliArgs(process.argv.slice(2));
    if (!subcmd || subcmd === "--help" || subcmd === "-h" || opts.help) {
      console.log(usage());
      process.exit(0);
    }

    if (subcmd === "scan") {
      const result = runScan(opts);
      if (opts.format === "md") {
        console.log(
          result.critique_packets.map((p) => p.packet_markdown).join("\n---\n\n") ||
            "no focused concerns",
        );
      } else {
        console.log(JSON.stringify(result, null, 2));
      }
      process.exit(result.ok ? 0 : 1);
    } else if (subcmd === "diagnose") {
      const result = runDiagnose(opts);
      console.log(JSON.stringify(result, null, 2));
      process.exit(result.ok ? 0 : 1);
    } else if (subcmd === "distill") {
      const result = runDistill(opts);
      console.log(JSON.stringify(result, null, 2));
      process.exit(0);
    } else if (subcmd === "mine") {
      const root = path.resolve(opts.root || process.cwd());
      const proofDir = path.resolve(opts.proofDir || path.join(root, "verification/gpu-lower/proofs"));
      const index = mineCorpusLemmas(proofDir);
      const out = {
        schema: index.schema,
        files_indexed: index.files_indexed,
        total_lemmas: index.total_lemmas,
        reflective_combinator_count: index.reflective_combinator_count,
        ...(opts.query
          ? { query: opts.query, matches: suggestCorpusLemmasForGoal(opts.query, index, 10) }
          : { by_module: index.by_module }),
      };
      console.log(JSON.stringify(out, null, 2));
      process.exit(0);
    } else if (subcmd === "review-loop") {
      const result = runReviewLoop(opts);
      console.log(JSON.stringify(result, null, 2));
      process.exit(result.status === "ready" ? 0 : 2);
    } else {
      console.error(`Unknown subcommand: ${subcmd}\n\n${usage()}`);
      process.exit(2);
    }
  } catch (err) {
    console.error(JSON.stringify({ ok: false, error: String(err?.message || err) }, null, 2));
    process.exit(2);
  }
}
