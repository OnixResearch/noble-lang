import { describe, test, expect } from "bun:test";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import {
  PINNED_NICKEL_BIN,
  DEFAULT_POLICY,
  stripLeanComments,
  scanVerusFile,
  scanLeanFile,
  indexCombinatorCatalog,
  loadCombinedCombinatorCatalog,
  parseLeanDiagnostics,
  extractInstructionOffsets,
  extractCounterexampleWitness,
  extractStructuredDiagnosis,
  mineCorpusLemmas,
  mineCorpusLemmasFromFiles,
  suggestCorpusLemmasForGoal,
  suggestCombinatorsForDiagnostic,
  distillLeanSource,
  renderCritiquePacket,
  planReviewLoop,
  loadPolicy,
  runScan,
  runDiagnose,
  runDistill,
  runReviewLoop,
} from "./noble-proof-oracle.mjs";

const REPO_ROOT = path.resolve(import.meta.dir, "../..");
const TACTICS_PATH = path.join(REPO_ROOT, "verification/gpu-lower/proofs/NobleOptionBTactics.lean");

function withTempDir(fn) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "noble-proof-oracle-test-"));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

describe("Nickel Proof-Review Policy (`proof-review/policy.ncl`)", () => {
  test("exports cleanly via pinned Nickel and satisfies Noble Option B + Verus invariants", () => {
    const loaded = loadPolicy(REPO_ROOT, PINNED_NICKEL_BIN);
    expect(loaded.source).toBe("nickel-export");
    const p = loaded.policy;
    expect(p.schema).toBe("noble-proof-review-policy/v1");
    expect(p.lean_option_b.nanoda_stack_size_bytes).toBe(8388608);
    expect(p.lean_option_b.require_triple_kernel).toBe(true);
    expect(p.verus_core.require_ensures_on_pub_fn).toBe(true);
    expect(p.verus_core.forbid_vacuous_ensures_true).toBe(true);
    expect(p.loop.no_push_default).toBe(true);
    expect(p.loop.modes.map((m) => m.name)).toEqual(["dry-run", "assisted", "apply"]);
    const stopIds = p.loop.stop_conditions.map((s) => s.id);
    for (const req of [
      "dirty-tree",
      "trust-boundary-only",
      "push-disabled",
      "no-weakened-spec",
      "no-native-axioms",
    ]) {
      expect(stopIds).toContain(req);
    }
    expect(p.critique_contract.sublemma_classifications).toEqual([
      "simpler",
      "equivalent",
      "stronger",
      "unknown",
    ]);
    expect(p.critique_contract.forbid_trust_boundary_expansion).toBe(true);
    expect(p.critique_contract.forbid_spec_weakening).toBe(true);
  });
});

describe("DreamCoder Combinator Catalog (`NobleOptionBTactics.lean`)", () => {
  test("indexes all five combinator families from NobleOptionBTactics.lean", () => {
    const src = fs.readFileSync(TACTICS_PATH, "utf8");
    const catalog = indexCombinatorCatalog(src);
    expect(catalog.length).toBeGreaterThanOrEqual(40);
    const categories = new Set(catalog.map((c) => c.category));
    expect(categories.has("arith.carry")).toBe(true);
    expect(categories.has("arith.mul")).toBe(true);
    expect(categories.has("arith.radix")).toBe(true);
    expect(categories.has("bv64.arith")).toBe(true);
    expect(categories.has("bv64.rotate")).toBe(true);
    expect(categories.has("mem.frame")).toBe(true);
    expect(categories.has("abi.callee_saved")).toBe(true);
    expect(categories.has("ct.indep")).toBe(true);
    expect(categories.has("decode.chunk")).toBe(true);
  });
});

describe("Verus `check-ensures` & Vacuity Scanner (`scan`)", () => {
  test("flags synthetic missing `ensures`, vacuous `ensures true`, and untrusted boundaries while respecting exemptions", () => {
    const syntheticRs = `
verus! {
  pub open spec fn ok_spec(x: u64) -> u64 { x }
  proof fn helper_lemma(x: u64) ensures x == x {}
  fn private_helper(x: u64) -> u64 { x }

  pub fn good_fn(x: u64) -> (r: u64)
    ensures r == ok_spec(x)
  {
    x
  }

  // @verified-logic:no-ensures intentional pass-through constructor
  pub fn exempted_fn(x: u64) -> u64 {
    x
  }

  pub fn missing_ensures_fn(x: u64) -> u64 {
    x
  }

  pub fn vacuous_fn(x: u64) -> u64
    ensures true
  {
    x
  }

  #[verifier::external_body]
  pub fn bad_external_fn(x: u64) -> (r: u64)
    ensures r == x
  {
    x
  }
} // verus!

#[cfg(test)]
mod tests {
  pub fn test_helper_ignored() {}
}
`;
    const report = scanVerusFile("crates/noble-pcc-core/src/synthetic.rs", syntheticRs, DEFAULT_POLICY);
    expect(report.checked_pub_fns).toBe(5);
    expect(report.exempt_pub_fns).toBe(1);
    expect(report.missing_ensures).toBe(1);
    expect(report.vacuous_ensures).toBe(1);
    expect(report.trust_markers).toBe(1);
    const ruleIds = report.findings.map((f) => f.rule_id);
    expect(ruleIds).toContain("verus-missing-ensures");
    expect(ruleIds).toContain("verus-vacuous-ensures-true");
    expect(ruleIds).toContain("verus-untrusted-boundary");
  });

  test("scans real Noble repo cleanly (0 missing ensures, 0 canonical forbidden Lean tokens) and generates critique packets", () => {
    const result = runScan({ root: REPO_ROOT, max: 6 });
    expect(result.ok).toBe(true);
    expect(result.policy_source).toBe("nickel-export");
    expect(result.verus_summary.files_scanned).toBeGreaterThanOrEqual(10);
    expect(result.verus_summary.checked_pub_fns).toBeGreaterThanOrEqual(40);
    expect(result.verus_summary.missing_ensures).toBe(0);
    expect(result.verus_summary.vacuous_ensures).toBe(0);
    expect(result.lean_summary.canonical_files_scanned).toBeGreaterThanOrEqual(70);
    expect(result.lean_summary.forbidden_tokens).toBe(0);
    expect(result.candidates.length).toBeGreaterThan(0);
    expect(result.critique_packets.length).toBe(result.candidates.length);
    const pkt = result.critique_packets[0].packet_markdown;
    expect(pkt).toContain("simpler");
    expect(pkt).toContain("equivalent");
    expect(pkt).toContain("stronger");
    expect(pkt).toContain("unknown");
    expect(pkt).toContain("forbid_trust_boundary_expansion: true");
  });

  test("Lean scanner rejects non-comment `sorry`/`bv_decide` while ignoring commented occurrences", () => {
    const cleanWithComments = `
/- block comment mentioning sorry and bv_decide -/
-- line comment mentioning admit and native_decide
theorem ok_thm : 1 + 1 = 2 := rfl
`;
    const cleanRep = scanLeanFile("verification/gpu-lower/proofs/Clean.lean", cleanWithComments, DEFAULT_POLICY);
    expect(cleanRep.forbidden_tokens).toBe(0);

    const badLean = `
theorem bad_1 : 1 = 2 := by sorry
theorem bad_2 (x : BitVec 64) : x = x := by bv_decide
`;
    const badRep = scanLeanFile("verification/gpu-lower/proofs/Bad.lean", badLean, DEFAULT_POLICY);
    expect(badRep.forbidden_tokens).toBe(2);
    expect(badRep.findings.filter((f) => f.rule_id === "lean-forbidden-token").length).toBe(2);
  });
});

describe("Sub-Second Structured Proof Oracle (`diagnose` against live Lean 4.35)", () => {
  test("passing Lean file returns ok: true and zero diagnostics", () => {
    withTempDir((dir) => {
      const f = path.join(dir, "Pass.lean");
      fs.writeFileSync(f, "theorem pass_demo (a : Nat) : a + 0 = a := Nat.add_zero a\n", "utf8");
      const diag = runDiagnose({ lean: f, root: REPO_ROOT, timeoutMs: 15000 });
      expect(diag.ok).toBe(true);
      expect(diag.timed_out).toBe(false);
      expect(diag.diagnostics.length).toBe(0);
      expect(diag.combinator_catalog_size).toBeGreaterThanOrEqual(40);
      expect(diag.elapsed_ms).toBeLessThan(15000);
    });
  });

  test("synthetic failing BitVec64 radix/carry goal extracts goal + hypotheses and suggests carry/radix combinators", () => {
    withTempDir((dir) => {
      const f = path.join(dir, "FailRadix.lean");
      fs.writeFileSync(
        f,
        `
theorem fail_radix (lo hi : Nat) (h : lo < 2 ^ 130) :
    (lo + 2 ^ 130 * hi) % (2 ^ 130 - 5) = (lo + 5 * hi) % (2 ^ 130 - 5) := by
  exact Eq.refl _
`,
        "utf8",
      );
      const diag = runDiagnose({ lean: f, root: REPO_ROOT, timeoutMs: 15000 });
      expect(diag.ok).toBe(false);
      expect(diag.diagnostics.length).toBeGreaterThan(0);
      const first = diag.diagnostics[0];
      expect(first.line).toBeGreaterThanOrEqual(2);
      const suggested = first.suggested_combinators.map((s) => s.short_name);
      expect(suggested).toContain("noble_pseudo_mersenne_fold");
    });
  });

  test("synthetic failing BitVec64 rotate goal suggests rotate combinators", () => {
    withTempDir((dir) => {
      const f = path.join(dir, "FailRotate.lean");
      fs.writeFileSync(
        f,
        `
theorem fail_rot (x : BitVec 64) (k : Nat) :
    BitVec.rotateRight (BitVec.rotateLeft x k) k = x := by
  skip
`,
        "utf8",
      );
      const diag = runDiagnose({ lean: f, root: REPO_ROOT, timeoutMs: 15000 });
      expect(diag.ok).toBe(false);
      expect(diag.diagnostics.length).toBeGreaterThan(0);
      const d = diag.diagnostics[0];
      expect(d.kind).toBe("unsolved_goals");
      expect(d.goal).toContain("rotateRight");
      expect(d.hypotheses.length).toBeGreaterThan(0);
      const suggested = d.suggested_combinators.map((s) => s.short_name);
      expect(suggested).toContain("noble_bv64_rotl_rotr_inv");
    });
  });

  test("synthetic failing CT trace & frame preservation goals suggest exact NobleOptionBTactics combinators", () => {
    withTempDir((dir) => {
      const f = path.join(dir, "FailFrameCt.lean");
      fs.writeFileSync(
        f,
        `
def memFramePreserved (m0 m1 : Nat → Nat) : Prop := ∀ a, m1 a = m0 a

theorem fail_frame (m0 m1 m2 : Nat → Nat)
    (h1 : memFramePreserved m0 m1) (h2 : memFramePreserved m1 m2) :
    memFramePreserved m0 m2 := by
  skip

theorem fail_chunk (code expected cur cur' : List UInt8) (rest rest' : List (List UInt8)) (pc : Nat)
    (hcur : code.drop pc = cur ++ rest.flatten) :
    code.drop (pc + expected.length) = cur' ++ rest'.flatten := by
  skip
`,
        "utf8",
      );
      const diag = runDiagnose({ lean: f, root: REPO_ROOT, timeoutMs: 15000 });
      expect(diag.ok).toBe(false);
      expect(diag.diagnostics.length).toBeGreaterThanOrEqual(2);
      const frameNames = diag.diagnostics[0].suggested_combinators.map((s) => s.short_name);
      expect(frameNames).toContain("noble_framePreserved_trans");
      const chunkNames = diag.diagnostics[1].suggested_combinators.map((s) => s.short_name);
      expect(chunkNames).toContain("noble_chunkCursor_step_sound");
    });
  });
});

describe("DreamCoder Pattern Distiller (`distill`)", () => {
  test("mines real metrics & combinator suggestions from NoblePoly1305FastByteProof.lean", () => {
    const polyPath = path.join(REPO_ROOT, "verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean");
    const res = runDistill({ lean: polyPath, root: REPO_ROOT });
    expect(res.schema).toBe("noble-proof-oracle-distill/v1");
    expect(res.theorem_count).toBeGreaterThan(150);
    expect(res.proof_loc).toBeGreaterThan(2000);
    expect(res.avg_lines_per_theorem).toBeGreaterThan(0);
    expect(res.machine_bytes).toBe(454);
    const ids = res.candidate_combinators.map((c) => c.pattern_id);
    expect(ids).toContain("per-pc-decode-lemmas");
    expect(ids).toContain("carry-mul-adc-decomposition");
    expect(ids).toContain("frame-preservation-chains");
  });

  test("mines CT & chunked cursor patterns from NobleCtLeakageByteSem.lean", () => {
    const ctPath = path.join(REPO_ROOT, "verification/gpu-lower/proofs/NobleCtLeakageByteSem.lean");
    const res = runDistill({ lean: ctPath, root: REPO_ROOT });
    expect(res.theorem_count).toBeGreaterThan(40);
    const ids = res.candidate_combinators.map((c) => c.pattern_id);
    expect(ids).toContain("ct-leakage-trace-induction");
    expect(ids).toContain("chunked-byte-cursor-boilerplate");
  });

  test("mines SIMD XMM lane-rotate & per-PC decode combinators from NobleBlake3FastByteProof.lean", () => {
    const b3Path = path.join(REPO_ROOT, "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean");
    const res = runDistill({ lean: b3Path, root: REPO_ROOT });
    expect(res.schema).toBe("noble-proof-oracle-distill/v1");
    expect(res.theorem_count).toBeGreaterThan(180);
    const ids = res.candidate_combinators.map((c) => c.pattern_id);
    expect(ids).toContain("per-pc-decode-lemmas");
    expect(ids).toContain("simd-xmm-lane-rotate-algebra");
    expect(ids).toContain("frame-preservation-chains");
  });
});

describe("Terrane-Style Bounded Proof-Review Loop (`review-loop`)", () => {
  const sampleActionableScan = {
    ok: true,
    verus_summary: { files_scanned: 1, checked_pub_fns: 1, exempt_pub_fns: 0, missing_ensures: 0, vacuous_ensures: 0, trust_markers: 0 },
    lean_summary: { files_scanned: 1, canonical_files_scanned: 1, total_theorems: 10, total_proof_loc: 500, forbidden_tokens: 0, legacy_forbidden_tokens: 0, trust_markers: 0 },
    candidates: [
      {
        path: "verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean",
        domain: "lean-option-b",
        score: 70,
        findings: [
          { rule_id: "lean-high-proof-loc-ratio", score: 40, line: 1, title: "High ratio", detail: "8.56 LOC/B" },
          { rule_id: "lean-stack-depth-risk", score: 30, line: 2002, title: "Large theorem", detail: "363 LOC" },
        ],
      },
    ],
  };

  test("enforces `dirty-tree` fail-closed stop condition", () => {
    const plan = planReviewLoop(
      {
        mode: "dry-run",
        maxIterations: 1,
        pushRequested: false,
        dirtyFiles: ["tools/noble-proof-oracle/noble-proof-oracle.mjs"],
        scanResult: sampleActionableScan,
      },
      DEFAULT_POLICY,
    );
    expect(plan.status).toBe("stopped");
    expect(plan.stop_reason).toBe("dirty-tree");
  });

  test("enforces `push-disabled` fail-closed stop condition", () => {
    const plan = planReviewLoop(
      {
        mode: "dry-run",
        maxIterations: 1,
        pushRequested: true,
        dirtyFiles: [],
        scanResult: sampleActionableScan,
      },
      DEFAULT_POLICY,
    );
    expect(plan.status).toBe("stopped");
    expect(plan.stop_reason).toBe("push-disabled");
  });

  test("enforces `max-iterations-exceeded` fail-closed stop condition", () => {
    const plan = planReviewLoop(
      {
        mode: "dry-run",
        maxIterations: 5,
        pushRequested: false,
        dirtyFiles: [],
        scanResult: sampleActionableScan,
      },
      DEFAULT_POLICY,
    );
    expect(plan.status).toBe("stopped");
    expect(plan.stop_reason).toBe("max-iterations-exceeded");
  });

  test("enforces `no-native-axioms` fail-closed stop condition", () => {
    const badScan = {
      ...sampleActionableScan,
      ok: false,
      candidates: [
        {
          path: "verification/gpu-lower/proofs/Bad.lean",
          domain: "lean-option-b",
          score: 200,
          findings: [{ rule_id: "lean-forbidden-token", score: 200, line: 5, title: "bv_decide", detail: "bv_decide" }],
        },
      ],
    };
    const plan = planReviewLoop(
      { mode: "dry-run", maxIterations: 1, pushRequested: false, dirtyFiles: [], scanResult: badScan },
      DEFAULT_POLICY,
    );
    expect(plan.status).toBe("stopped");
    expect(plan.stop_reason).toBe("no-native-axioms");
  });

  test("enforces `no-weakened-spec` fail-closed stop condition when Verus `ensures` is missing", () => {
    const weakScan = {
      ...sampleActionableScan,
      ok: false,
      candidates: [
        {
          path: "crates/noble-pcc-core/src/bad.rs",
          domain: "verus",
          score: 150,
          findings: [{ rule_id: "verus-missing-ensures", score: 150, line: 10, title: "Missing ensures", detail: "pub fn foo" }],
        },
      ],
    };
    const plan = planReviewLoop(
      { mode: "dry-run", maxIterations: 1, pushRequested: false, dirtyFiles: [], scanResult: weakScan },
      DEFAULT_POLICY,
    );
    expect(plan.status).toBe("stopped");
    expect(plan.stop_reason).toBe("no-weakened-spec");
  });

  test("enforces `trust-boundary-only` fail-closed stop condition", () => {
    const trustOnlyScan = {
      ...sampleActionableScan,
      candidates: [
        {
          path: "crates/noble-pcc-core/src/boundary.rs",
          domain: "verus",
          score: 100,
          findings: [
            { rule_id: "verus-untrusted-boundary", score: 100, line: 12, title: "external_body", detail: "#[verifier::external_body]" },
          ],
        },
      ],
    };
    const plan = planReviewLoop(
      { mode: "dry-run", maxIterations: 1, pushRequested: false, dirtyFiles: [], scanResult: trustOnlyScan },
      DEFAULT_POLICY,
    );
    expect(plan.status).toBe("stopped");
    expect(plan.stop_reason).toBe("trust-boundary-only");
  });

  test("produces deterministic JSON receipt on clean `review-loop --mode dry-run`", () => {
    withTempDir((dir) => {
      const r1 = runReviewLoop({
        root: REPO_ROOT,
        mode: "dry-run",
        maxIterations: 1,
        overrideDirtyFiles: [],
        overrideScanResult: sampleActionableScan,
        receiptDir: path.join(dir, "r1"),
      });
      const r2 = runReviewLoop({
        root: REPO_ROOT,
        mode: "dry-run",
        maxIterations: 1,
        overrideDirtyFiles: [],
        overrideScanResult: sampleActionableScan,
        receiptDir: path.join(dir, "r2"),
      });
      expect(r1.status).toBe("ready");
      expect(r1.mode).toBe("dry-run");
      expect(r1.selected_candidate.path).toBe("verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean");
      expect(r1.receipt_sha256).toMatch(/^[0-9a-f]{64}$/);
      expect(r1.receipt_sha256).toBe(r2.receipt_sha256);
      expect(fs.existsSync(r1.receipt_path)).toBe(true);
    });
  });

  test("CLI `review-loop --mode dry-run` runs end-to-end and enforces stop conditions", () => {
    withTempDir((dir) => {
      const cli = path.join(REPO_ROOT, "tools/noble-proof-oracle/noble-proof-oracle.mjs");
      const res = spawnSync(process.execPath, [cli, "review-loop", "--mode", "dry-run", "--push", "--receipt-dir", dir], {
        cwd: REPO_ROOT,
        encoding: "utf8",
      });
      expect(res.status).toBe(2);
      const parsed = JSON.parse(res.stdout);
      expect(parsed.status).toBe("stopped");
      expect(parsed.stop_reason).toBe("push-disabled");
      expect(fs.existsSync(path.join(dir, "proof-review-loop.json"))).toBe(true);
    });
  });
});

describe("Proof Oracle v2: Structured Diagnosis & Corpus Lemma Miner", () => {
  test("extractInstructionOffsets parses hex decode lemmas, PC assignments, CT trace fetchPc, and step indices", () => {
    const sample = "theorem dec_arx_0x1a failed at pc = 0x34 with fetchPc 60 and step #12";
    const offsets = extractInstructionOffsets(sample);
    expect(offsets.map((o) => o.offset)).toEqual([12, 26, 52, 60]);
    expect(offsets.map((o) => o.hex)).toEqual(["0xc", "0x1a", "0x34", "0x3c"]);
  });

  test("extractCounterexampleWitness extracts reflective checker rejection & decide refutations", () => {
    const reflMsg =
      "type mismatch\n  rfl\nhas type\n  checkExecCert badCert = checkExecCert badCert\nbut is expected to have type\n  checkExecCert badCert = true";
    const w1 = extractCounterexampleWitness(reflMsg, "checkExecCert badCert = true", "checkExecCert badCert = true", "checkExecCert badCert = checkExecCert badCert");
    expect(w1).not.toBeNull();
    expect(w1.kind).toBe("reflective_checker_rejected");
    expect(w1.checker).toBe("checkExecCert");
    expect(w1.certificate).toBe("badCert");
    expect(w1.expected).toBe("true");
    expect(w1.observed).toBe("false");

    const decideMsg = "tactic 'decide' proved that the proposition\n  8 + 64 ≤ 32\nis false";
    const w2 = extractCounterexampleWitness(decideMsg, null, null, null);
    expect(w2).not.toBeNull();
    expect(w2.kind).toBe("decide_refuted_proposition");
    expect(w2.observed).toBe("false");
  });

  test("mineCorpusLemmas indexes verification/gpu-lower/proofs/*.lean including reflective combinators", () => {
    const proofDir = path.join(REPO_ROOT, "verification/gpu-lower/proofs");
    const index = mineCorpusLemmas(proofDir);
    expect(index.schema).toBe("noble-proof-oracle-corpus-index/v1");
    expect(index.files_indexed).toBeGreaterThanOrEqual(70);
    expect(index.total_lemmas).toBeGreaterThanOrEqual(500);
    expect(index.reflective_combinator_count).toBeGreaterThanOrEqual(50);

    const names = new Set(index.lemmas.map((l) => l.name));
    expect(names.has("NobleReflectiveExecCertSem.checkExecCert_sound")).toBe(true);
    expect(names.has("NobleReflectiveRingSem.checkModPolyEq_sound")).toBe(true);
    expect(names.has("NobleOptionBTactics.noble_bv64_rotl_rotr_inv")).toBe(true);

    const execMatches = suggestCorpusLemmasForGoal("checkExecCert ExecCert ValidEntryState CtSecretIndependent", index, 5);
    expect(execMatches.length).toBeGreaterThan(0);
    expect(execMatches.map((m) => m.name)).toContain("NobleReflectiveExecCertSem.checkExecCert_sound");

    const ringMatches = suggestCorpusLemmasForGoal("checkModPolyEq ModPoly canonMod", index, 5);
    expect(ringMatches.map((m) => m.name)).toContain("NobleReflectiveRingSem.checkModPolyEq_sound");
  });

  test("extractStructuredDiagnosis extracts goal, offsets, counterexample witness & reflective combinators on live Lean 4.35", () => {
    withTempDir((dir) => {
      const f = path.join(dir, "FailExecCert.lean");
      fs.writeFileSync(
        f,
        `
def checkExecCert (n : Nat) : Bool := n == 1
def badCert : Nat := 0

-- failing at pc = 0x1a (fetchPc 26)
theorem dec_demo_0x1a : checkExecCert badCert = true := rfl
`,
        "utf8",
      );
      const diag = runDiagnose({ lean: f, root: REPO_ROOT, timeoutMs: 15000 });
      expect(diag.schema).toBe("noble-proof-oracle-diagnose/v2");
      expect(diag.ok).toBe(false);
      expect(diag.corpus_lemmas_indexed).toBeGreaterThanOrEqual(500);
      expect(diag.diagnostics.length).toBeGreaterThan(0);
      const first = diag.diagnostics[0];
      expect(first.line).toBe(6);
      expect(first.source_line).toContain("dec_demo_0x1a");
      expect(first.instruction_offsets.map((o) => o.offset)).toContain(0x1a);
      expect(first.counterexample_witness).not.toBeNull();
      expect(first.counterexample_witness.kind).toBe("reflective_checker_rejected");
      expect(first.counterexample_witness.checker).toBe("checkExecCert");
      expect(first.suggested_combinators.map((c) => c.name)).toContain("NobleReflectiveExecCertSem.checkExecCert_sound");
      expect(first.suggested_corpus_lemmas.map((l) => l.name)).toContain("NobleReflectiveExecCertSem.checkExecCert_sound");
    });
  });

  test("CLI `mine --query checkExecCert` returns structured corpus index matches", () => {
    const cli = path.join(REPO_ROOT, "tools/noble-proof-oracle/noble-proof-oracle.mjs");
    const res = spawnSync(process.execPath, [cli, "mine", "--root", REPO_ROOT, "--query", "checkExecCert ExecCert"], {
      cwd: REPO_ROOT,
      encoding: "utf8",
    });
    expect(res.status).toBe(0);
    const parsed = JSON.parse(res.stdout);
    expect(parsed.schema).toBe("noble-proof-oracle-corpus-index/v1");
    expect(parsed.matches.map((m) => m.name)).toContain("NobleReflectiveExecCertSem.checkExecCert_sound");
  });
});
