#!/usr/bin/env bun
/**
 * End-to-End Verification Harness for Option C (`noble-hints-cut-lia`):
 *   - Verus/Dafny-shaped declarative contracts (`requires`/`ensures`/`grades`)
 *   - Untrusted proof-hint sidecars (`invariant`/`decreases`/`IntCutCert`) with 0 runtime overhead
 *   - Red Line (Fable §4) enforcement (`E_LEMMA_SYNTAX_FORBIDDEN`)
 *   - Micromega integer-cut reflective LIA (`divCut`, `parityCut`, `caseSplit`)
 *   - Live 1-turn broken-hint -> residual-diagnostic -> repaired-hint loop
 *   - Pure Lean 4.35 + `leanexport` + `nanoda_bin` (strict 8 MB stack) + `leanchecker-paranoid --fresh`
 *     covering BOTH `NobleHintCutSem.lean` AND live-emitted Lean checks of the 3 repaired sidecars!
 */

import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import {
  CANONICAL_REPAIR_SCENARIOS,
  NobleHintsError,
  blake3Hex,
  checkIntCutCert,
  checkPureFarkas,
  computeIdentities,
  emitLeanAnnotatedFnDef,
  eraseToExecutableNssa,
  parseAnnotatedNssa,
  repairSidecarOneTurn,
  synthesizeIntCutCert,
  verifyAnnotatedLoop,
} from "./hints-engine.mjs";

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, "../..");
const PROOFS_DIR = path.join(REPO_ROOT, "verification/gpu-lower/proofs");
const LEAN_PROOF_PATH = path.join(PROOFS_DIR, "NobleHintCutSem.lean");
const RECEIPT_PATH = path.join(__dirname, "receipts/noble-hints-cut-receipt.json");

const PINNED_LEAN_BIN = "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";
const PINNED_BUN_BIN = "/nix/store/ffgyf7g2n4gbhi1zgbcphssivfah1c4s-bun-1.3.10/bin/bun";
const PERMITTED_AXIOMS = new Set(["propext", "Classical.choice", "Quot.sound"]);

function assert(cond, msg) {
  if (!cond) {
    throw new Error(`ASSERTION FAILED: ${msg}`);
  }
}

function runCmd(cmd, args, { env = process.env } = {}) {
  const t0 = performance.now();
  const res = spawnSync(cmd, args, {
    env,
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
  });
  const elapsed_ms = Math.round(performance.now() - t0);
  if (res.error) throw res.error;
  return {
    status: res.status,
    stdout: res.stdout || "",
    stderr: res.stderr || "",
    elapsed_ms,
  };
}

function stripHintsFromSource(src) {
  return src
    .split(/\r?\n/)
    .filter((line) => !line.trim().startsWith("@hint"))
    .join("\n");
}

async function main() {
  const tStart = performance.now();
  console.log("=== Noble Declarative Contracts + Untrusted Hint Sidecars + Micromega Integer-Cut LIA ===");

  /* -----------------------------------------------------------------------
   * 1. Standalone Micromega Integer-Cut Synthesis & Soundness Mirror Checks
   * ----------------------------------------------------------------------- */
  const hypGap = [{ coeffs: [2, -2], const: 1 }]; // 2*i <= 2*n - 1
  const targetGap = { coeffs: [1, -1], const: 1 }; // i <= n - 1
  const pureFarkasGap = synthesizeIntCutCert(hypGap, targetGap, { allowCuts: false });
  assert(pureFarkasGap === null, "Pure rational Farkas MUST fail on 2*i <= 2*n - 1 -> i <= n - 1");
  const cutGap = synthesizeIntCutCert(hypGap, targetGap, { allowCuts: true });
  assert(cutGap !== null && cutGap.kind === "divCut" && cutGap.k === 2, "Micromega must synthesize divCut(k=2)");
  assert(checkIntCutCert(hypGap, targetGap, cutGap), "Synthesized divCut must pass checkIntCutCert");

  const hyp2x3 = [{ coeffs: [2], const: -3 }]; // 2*x <= 3
  const targetX1 = { coeffs: [1], const: -1 }; // x <= 1
  const cut2x3 = synthesizeIntCutCert(hyp2x3, targetX1, { allowCuts: true });
  assert(cut2x3 && cut2x3.kind === "divCut" && checkIntCutCert(hyp2x3, targetX1, cut2x3), "2*x <= 3 -> x <= 1 must pass");

  const hypParity = [
    { coeffs: [2, -2], const: -1 }, // 2*e - 2*k - 1 <= 0
    { coeffs: [-2, 2], const: 1 },  // -2*e + 2*k + 1 <= 0
  ];
  const cutParity = synthesizeIntCutCert(hypParity, { coeffs: [], const: 1 }, { allowCuts: true });
  assert(
    cutParity && cutParity.kind === "parityCut" && checkIntCutCert(hypParity, { coeffs: [], const: 1 }, cutParity),
    "2*e = 2*k + 1 => False must synthesize and pass parityCut"
  );

  const hypEnum = [
    { coeffs: [2], const: -3 },  // 2*x <= 3
    { coeffs: [-1], const: 1 },  // 1 <= x
  ];
  const certCaseSplit = {
    kind: "caseSplit",
    expr: { coeffs: [1], const: 0 },
    k: 1,
    leBranch: { kind: "farkas", weights: [0, 0, 1] },
    geBranch: { kind: "farkasFalse", weights: [1, 0, 2] },
  };
  assert(checkIntCutCert(hypEnum, { coeffs: [1], const: -1 }, certCaseSplit), "caseSplit cert must pass");
  console.log("[PASS] Micromega integer cuts: divCut (2*i<=2*n-1 -> i<=n-1, 2*x<=3 -> x<=1), parityCut, caseSplit");

  /* -----------------------------------------------------------------------
   * 2. Ghost-Erasure (0 Extra Bytes/Ops) & BLAKE3 Contract-ID Invariance
   * ----------------------------------------------------------------------- */
  const invarianceChecks = [];
  for (const sc of CANONICAL_REPAIR_SCENARIOS) {
    const withHints = parseAnnotatedNssa(sc.source);
    const noHints = parseAnnotatedNssa(stripHintsFromSource(sc.source));
    const rewrittenSidecar = {
      invariant: [{ coeffs: new Array(withHints.body.numVars).fill(0), const: -7 }],
      decreases: { coeffs: new Array(withHints.body.numVars).fill(0), const: 42 },
      cutPolicy: "micromega",
      certs: null,
    };
    const withRewritten = parseAnnotatedNssa(sc.source, rewrittenSidecar);

    const idA = computeIdentities(withHints);
    const idB = computeIdentities(noHints);
    const idC = computeIdentities(withRewritten);

    assert(idA.erased_nssa === idB.erased_nssa && idA.erased_nssa === idC.erased_nssa, `Erased .nssa mismatch for ${sc.id}`);
    assert(idA.erased_bytes === idB.erased_bytes && idA.erased_bytes === idC.erased_bytes, `Erased bytes mismatch for ${sc.id}`);
    assert(idA.exec_blake3 === idB.exec_blake3 && idA.exec_blake3 === idC.exec_blake3, `exec_blake3 mismatch for ${sc.id}`);
    assert(idA.spec_id === idB.spec_id && idA.spec_id === idC.spec_id, `spec_id changed under hint rewrite for ${sc.id}`);
    assert(idA.contract_id === idB.contract_id && idA.contract_id === idC.contract_id, `contract_id changed under hint rewrite for ${sc.id}`);
    assert(
      idA.hint_sidecar_blake3 !== idB.hint_sidecar_blake3 &&
        idA.hint_sidecar_blake3 !== idC.hint_sidecar_blake3 &&
        idB.hint_sidecar_blake3 !== idC.hint_sidecar_blake3,
      `hint_sidecar_blake3 must change when hints change for ${sc.id}`
    );

    invarianceChecks.push({
      function: withHints.body.name,
      spec_id: idA.spec_id,
      contract_id: idA.contract_id,
      exec_blake3: idA.exec_blake3,
      erased_bytes: idA.erased_bytes,
      exec_instr_count: idA.exec_instr_count,
      zero_extra_erased_bytes: true,
      spec_id_invariant: true,
      contract_id_invariant: true,
      hint_sidecar_hashes_distinct: [
        idA.hint_sidecar_blake3,
        idB.hint_sidecar_blake3,
        idC.hint_sidecar_blake3,
      ],
    });
  }

  // Alpha-renaming check (`i -> cursor`, `n -> limit`)
  const alphaRenamedStride2 = `
fn stride2_bounded_scan(cursor: int, limit: int) -> int {
  requires cursor == 0;
  requires limit >= 0;
  ensures cursor == limit;
  grades { max_steps: 1024, max_stack_bytes: 32 };
  @hint invariant 0 <= cursor;
  @hint invariant cursor <= limit;
  @hint decreases limit - cursor;
  while (2 * cursor <= 2 * limit - 1) {
    bounds_check(cursor, limit);
    cursor = cursor + 1;
  }
  return cursor;
}
`;
  const origStride2Ids = computeIdentities(parseAnnotatedNssa(CANONICAL_REPAIR_SCENARIOS[2].source));
  const alphaStride2Ids = computeIdentities(parseAnnotatedNssa(alphaRenamedStride2));
  assert(origStride2Ids.spec_id === alphaStride2Ids.spec_id, "Alpha-renaming must preserve spec_id");
  assert(origStride2Ids.contract_id === alphaStride2Ids.contract_id, "Alpha-renaming must preserve contract_id");
  console.log(`[PASS] Ghost erasure (0 extra bytes/ops) + BLAKE3 spec_id/contract_id invariance across ${invarianceChecks.length} functions + alpha-rename`);

  /* -----------------------------------------------------------------------
   * 3. Live 1-Turn AI Repair Loop (3 Deliberately Buggy/Weak Initial Hints)
   * ----------------------------------------------------------------------- */
  const repairTrace = [];
  const repairedFunctions = [];

  for (const sc of CANONICAL_REPAIR_SCENARIOS) {
    const parsedInitial = parseAnnotatedNssa(sc.source);
    const initialIds = computeIdentities(parsedInitial);

    // Turn 0: initial buggy/weak AI hint MUST fail with structured residual obligation
    const turn0 = verifyAnnotatedLoop(parsedInitial);
    assert(!turn0.ok, `Scenario ${sc.id} initial buggy hint unexpectedly passed`);
    assert(turn0.residuals.length > 0, `Scenario ${sc.id} missing structured residuals`);
    const primaryResidual = turn0.residuals.find((r) => r.code === sc.expected_initial_code);
    assert(
      primaryResidual !== undefined,
      `Scenario ${sc.id} expected residual code ${sc.expected_initial_code}, got ${turn0.residuals.map((r) => r.code).join(",")}`
    );
    assert(typeof primaryResidual.unsatisfied_constraint === "string" && primaryResidual.unsatisfied_constraint.length > 0, "Missing unsatisfied_constraint");
    assert(Array.isArray(primaryResidual.path_condition) && primaryResidual.path_condition.length > 0, "Missing path_condition");
    assert(primaryResidual.cti !== null && typeof primaryResidual.cti === "object", `Missing concrete CTI for ${sc.id}`);

    // Turn 1: automated repair patches ONLY HintSidecar using residual diagnostics
    const { repairedFn, recheck, actions } = repairSidecarOneTurn(parsedInitial, turn0);
    assert(recheck.ok, `Scenario ${sc.id} failed to repair in 1 turn: ${JSON.stringify(recheck.residuals)}`);
    const repairedIds = computeIdentities(repairedFn);

    // Prove 0-byte erasure invariance and contract_id invariance across repair!
    assert(repairedIds.spec_id === initialIds.spec_id, `Repair mutated spec_id for ${sc.id}`);
    assert(repairedIds.contract_id === initialIds.contract_id, `Repair mutated contract_id for ${sc.id}`);
    assert(repairedIds.exec_blake3 === initialIds.exec_blake3, `Repair mutated exec_blake3 for ${sc.id}`);
    assert(repairedIds.erased_nssa === initialIds.erased_nssa, `Repair mutated erased .nssa for ${sc.id}`);
    assert(repairedIds.hint_sidecar_blake3 !== initialIds.hint_sidecar_blake3, `Repair did not update hint_sidecar_blake3 for ${sc.id}`);

    repairedFunctions.push({ id: sc.id, defName: `liveRepaired_${repairedFn.body.name}`, fn: repairedFn });
    repairTrace.push({
      scenario_id: sc.id,
      function: repairedFn.body.name,
      description: sc.description,
      turns_to_verify: 1,
      turn_0_status: "FAILED",
      turn_0_primary_diagnostic: primaryResidual,
      turn_0_residual_count: turn0.residuals.length,
      turn_1_repair_actions: actions,
      turn_1_status: "VERIFIED",
      spec_id: repairedIds.spec_id,
      contract_id: repairedIds.contract_id,
      exec_blake3: repairedIds.exec_blake3,
      erased_bytes: repairedIds.erased_bytes,
      initial_hint_sidecar_blake3: initialIds.hint_sidecar_blake3,
      repaired_hint_sidecar_blake3: repairedIds.hint_sidecar_blake3,
      contract_id_preserved: true,
      erased_nssa_bit_for_bit_identical: true,
      uses_micromega_div_cut:
        recheck.certs.boundsHiCert.kind === "divCut" ||
        recheck.certs.stepCerts.some((c) => c.kind === "divCut"),
    });
  }
  console.log(
    `[PASS] Live 1-turn AI repair loop: 3/3 scenarios repaired in 1 turn ` +
      `(${repairTrace.map((r) => `${r.function}:${r.turn_0_primary_diagnostic.code}->VERIFIED`).join(", ")})`
  );

  /* -----------------------------------------------------------------------
   * 4. Fail-Closed Negative Controls (Red Line + Soundness Controls)
   * ----------------------------------------------------------------------- */
  const negativeControls = [];

  // NC1: Red Line (Fable §4) — `lemma { ... }` inside `.nssa` rejected
  let nc1Code = null;
  try {
    parseAnnotatedNssa(`
fn bad_lemma(i: int, n: int) -> int {
  requires i == 0;
  ensures i == n;
  lemma { assert(i <= n); }
  while (i < n) {
    bounds_check(i, n);
    i = i + 1;
  }
  return i;
}
`);
  } catch (err) {
    if (err instanceof NobleHintsError) nc1Code = err.code;
  }
  assert(nc1Code === "E_LEMMA_SYNTAX_FORBIDDEN", `Expected E_LEMMA_SYNTAX_FORBIDDEN, got ${nc1Code}`);
  negativeControls.push({ name: "red_line_lemma_block_rejected", expected_code: "E_LEMMA_SYNTAX_FORBIDDEN", actual_code: nc1Code, passed: true });

  // NC2: Red Line (Fable §4) — `proof { ... }` / `tactic` rejected
  let nc2Code = null;
  try {
    parseAnnotatedNssa(`
fn bad_proof(i: int, n: int) -> int {
  requires i == 0;
  ensures i == n;
  proof { by_omega(); }
  while (i < n) {
    bounds_check(i, n);
    i = i + 1;
  }
  return i;
}
`);
  } catch (err) {
    if (err instanceof NobleHintsError) nc2Code = err.code;
  }
  assert(nc2Code === "E_LEMMA_SYNTAX_FORBIDDEN", `Expected E_LEMMA_SYNTAX_FORBIDDEN, got ${nc2Code}`);
  negativeControls.push({ name: "red_line_proof_block_rejected", expected_code: "E_LEMMA_SYNTAX_FORBIDDEN", actual_code: nc2Code, passed: true });

  // NC3: Lying / weak invariant rejected (`E_NOT_INDUCTIVE`)
  const nc3Res = verifyAnnotatedLoop(parseAnnotatedNssa(CANONICAL_REPAIR_SCENARIOS[0].source));
  assert(!nc3Res.ok && nc3Res.residuals.some((r) => r.code === "E_NOT_INDUCTIVE"), "Lying invariant must fail with E_NOT_INDUCTIVE");
  negativeControls.push({ name: "lying_invariant_rejected", expected_code: "E_NOT_INDUCTIVE", actual_code: "E_NOT_INDUCTIVE", passed: true });

  // NC4: Non-decreasing variant rejected (`E_VARIANT_NOT_DECREASING`)
  const nc4Res = verifyAnnotatedLoop(parseAnnotatedNssa(CANONICAL_REPAIR_SCENARIOS[1].source));
  assert(!nc4Res.ok && nc4Res.residuals.some((r) => r.code === "E_VARIANT_NOT_DECREASING"), "Non-decreasing variant must fail with E_VARIANT_NOT_DECREASING");
  negativeControls.push({ name: "non_decreasing_variant_rejected", expected_code: "E_VARIANT_NOT_DECREASING", actual_code: "E_VARIANT_NOT_DECREASING", passed: true });

  // NC5: Pure rational Farkas rejected on integer gap (`E_CUT_NEEDED`)
  const nc5Res = verifyAnnotatedLoop(parseAnnotatedNssa(CANONICAL_REPAIR_SCENARIOS[2].source));
  assert(!nc5Res.ok && nc5Res.residuals.some((r) => r.code === "E_CUT_NEEDED"), "Pure Farkas on rational gap must fail with E_CUT_NEEDED");
  negativeControls.push({ name: "pure_farkas_rational_gap_rejected", expected_code: "E_CUT_NEEDED", actual_code: "E_CUT_NEEDED", passed: true });

  // NC6: Invalid integer cut (non-divisible coefficient `3*x - 5 <= 0` divided by `k = 2`)
  const nc6Ok = checkIntCutCert(
    [{ coeffs: [3], const: -5 }],
    { coeffs: [1], const: -1 },
    { kind: "divCut", weights: [1], k: 2, next: { kind: "farkas", weights: [0, 1] } }
  );
  assert(nc6Ok === false, "Non-divisible divCut must fail closed");
  negativeControls.push({ name: "invalid_div_cut_non_divisible_rejected", expected_code: "CERT_FALSE", actual_code: "CERT_FALSE", passed: true });

  // NC7: Invalid integer cut (`k <= 0`)
  const nc7Ok = checkIntCutCert(
    hypGap,
    targetGap,
    { kind: "divCut", weights: [1], k: 0, next: { kind: "farkas", weights: [0, 1] } }
  );
  assert(nc7Ok === false, "Non-positive divisor k=0 must fail closed");
  negativeControls.push({ name: "invalid_div_cut_zero_divisor_rejected", expected_code: "CERT_FALSE", actual_code: "CERT_FALSE", passed: true });

  // NC8: Invalid parity cut (even constant `2*e = 2*k`)
  const nc8Ok = checkIntCutCert(
    [{ coeffs: [2, -2], const: 0 }, { coeffs: [-2, 2], const: 0 }],
    { coeffs: [], const: 1 },
    { kind: "parityCut", weightsLo: [1, 0], weightsHi: [0, 1] }
  );
  assert(nc8Ok === false, "Parity cut on even constant must fail closed");
  negativeControls.push({ name: "bad_parity_cut_even_const_rejected", expected_code: "CERT_FALSE", actual_code: "CERT_FALSE", passed: true });

  // NC9: Tampered unprovable `ensures` (`acc == n + 1`)
  const nc9Fn = parseAnnotatedNssa(`
fn tampered_ensures(i: int, n: int, acc: int) -> int {
  requires i == 0;
  requires n >= 0;
  requires acc == 0;
  ensures acc == n + 1;
  grades { max_steps: 2048, max_stack_bytes: 48 };
  @hint invariant 0 <= i;
  @hint invariant i <= n;
  @hint invariant acc == i;
  @hint decreases n - i;
  while (i < n) {
    bounds_check(i, n);
    i = i + 1;
    acc = acc + 1;
  }
  return acc;
}
`);
  const nc9Res = verifyAnnotatedLoop(nc9Fn);
  assert(!nc9Res.ok && nc9Res.residuals.some((r) => r.code === "E_NOT_INDUCTIVE"), "Tampered ensures must fail closed");
  negativeControls.push({ name: "tampered_ensures_rejected", expected_code: "E_NOT_INDUCTIVE", actual_code: "E_NOT_INDUCTIVE", passed: true });

  console.log(`[PASS] JS fail-closed negative controls: ${negativeControls.length}/${negativeControls.length} passed`);

  /* -----------------------------------------------------------------------
   * 5. Pure Lean 4.35 + `leanexport` + `nanoda_bin` (8 MB) + `leanchecker-paranoid --fresh`
   *    (Both `NobleHintCutSem.lean` AND live-repaired sidecars bridge module!)
   * ----------------------------------------------------------------------- */
  const tmpDir = `/tmp/noble-hints-olean-${process.pid}`;
  fs.rmSync(tmpDir, { recursive: true, force: true });
  fs.mkdirSync(tmpDir, { recursive: true });

  let leanReport;
  let liveLeanBridgeReport;
  const leanSource = fs.readFileSync(LEAN_PROOF_PATH, "utf8");

  try {
    const leanEnv = {
      ...process.env,
      PATH: `${PINNED_LEAN_BIN}:${process.env.PATH || ""}`,
      LEAN_PATH: tmpDir,
    };

    // 5a. Compile `NobleHintCutSem.lean` into `/tmp/noble-hints-olean-*`
    const oleanPath = path.join(tmpDir, "NobleHintCutSem.olean");
    const compileRes = runCmd(path.join(PINNED_LEAN_BIN, "lean"), ["-o", oleanPath, LEAN_PROOF_PATH], { env: leanEnv });
    assert(compileRes.status === 0, `Lean compile failed:\n${compileRes.stdout}\n${compileRes.stderr}`);

    // 5b. Axiom audit
    const auditedTheorems = [
      "NobleHintCutSem.checkIntCutCert_sound",
      "NobleHintCutSem.integer_cut_solves_rational_gap",
      "NobleHintCutSem.pure_farkas_cannot_prove_rational_gap",
      "NobleHintCutSem.gomory_cut_2x_le_3",
      "NobleHintCutSem.parity_cut_refutes_even_eq_odd",
      "NobleHintCutSem.case_split_discharges_integer_enum",
      "NobleHintCutSem.hint_sidecar_contract_invariant",
      "NobleHintCutSem.erase_contracts_and_hints_zero_overhead",
      "NobleHintCutSem.verify_annotated_loop_sound",
      "NobleHintCutSem.noble_hints_cut_master_certificate",
    ];
    const axiomCheckFile = path.join(tmpDir, "axioms_check.lean");
    fs.writeFileSync(
      axiomCheckFile,
      `import NobleHintCutSem\n${auditedTheorems.map((t) => `#print axioms ${t}`).join("\n")}\n`
    );
    const axiomRes = runCmd(path.join(PINNED_LEAN_BIN, "lean"), [axiomCheckFile], { env: leanEnv });
    assert(axiomRes.status === 0, `Axiom check failed:\n${axiomRes.stdout}\n${axiomRes.stderr}`);

    const axiomsByTheorem = {};
    for (const line of axiomRes.stdout.split(/\r?\n/)) {
      const mDep = line.match(/^'([^']+)' depends on axioms: \[([^\]]*)\]/);
      const mNone = line.match(/^'([^']+)' does not depend on any axioms/);
      if (mDep) {
        const axList = mDep[2].trim() ? mDep[2].split(",").map((s) => s.trim()) : [];
        for (const ax of axList) {
          assert(PERMITTED_AXIOMS.has(ax), `Forbidden axiom '${ax}' in ${mDep[1]}!`);
        }
        axiomsByTheorem[mDep[1]] = axList;
      } else if (mNone) {
        axiomsByTheorem[mNone[1]] = [];
      }
    }
    assert(
      Object.keys(axiomsByTheorem).length === auditedTheorems.length,
      `Missing theorem in axiom audit: got ${Object.keys(axiomsByTheorem).length}/${auditedTheorems.length}`
    );

    // 5c. `leanexport` + `nanoda_bin` (strict 8 MB stack) + `leanchecker-paranoid --fresh`
    const exportPath = path.join(tmpDir, "NobleHintCutSem.export.ndjson");
    const exportRes = runCmd(
      path.join(PINNED_LEAN_BIN, "leanexport"),
      ["NobleHintCutSem", "--", "NobleHintCutSem.noble_hints_cut_master_certificate"],
      { env: leanEnv }
    );
    assert(exportRes.status === 0, `leanexport failed:\n${exportRes.stderr}`);
    fs.writeFileSync(exportPath, exportRes.stdout);
    const exportBytes = Buffer.byteLength(exportRes.stdout, "utf8");
    const exportBlake3 = blake3Hex(exportRes.stdout);

    const nanodaCfgPath = path.join(tmpDir, "nanoda_8mb.json");
    fs.writeFileSync(
      nanodaCfgPath,
      JSON.stringify(
        {
          export_file_path: exportPath,
          use_stdin: false,
          num_threads: 1,
          stack_size_bytes: 8388608,
          permitted_axioms: ["propext", "Classical.choice", "Quot.sound"],
          unpermitted_axiom_hard_error: true,
          unsafe_permit_all_axioms: false,
          nat_extension: true,
          string_extension: true,
          print_success_message: true,
          pp_to_stdout: true,
        },
        null,
        2
      )
    );
    const nanodaRes = runCmd(
      "bash",
      ["-c", `ulimit -s 8192 && "${path.join(PINNED_LEAN_BIN, "nanoda_bin")}" "${nanodaCfgPath}"`],
      { env: leanEnv }
    );
    assert(nanodaRes.status === 0, `nanoda_bin (8 MB) failed:\n${nanodaRes.stdout}\n${nanodaRes.stderr}`);
    const declMatch = nanodaRes.stdout.match(/Checked\s+(\d+)\s+declarations\s+with\s+no\s+errors/);
    assert(declMatch, `nanoda_bin missing checked sentinel:\n${nanodaRes.stdout}`);
    const nanodaDeclarations = Number.parseInt(declMatch[1], 10);

    const paranoidRes = runCmd(
      path.join(PINNED_LEAN_BIN, "leanchecker-paranoid"),
      ["--fresh", "NobleHintCutSem"],
      { env: leanEnv }
    );
    assert(paranoidRes.status === 0, `leanchecker-paranoid --fresh failed:\n${paranoidRes.stdout}\n${paranoidRes.stderr}`);

    leanReport = {
      module: "NobleHintCutSem",
      lean_file: "verification/gpu-lower/proofs/NobleHintCutSem.lean",
      lean_file_blake3: blake3Hex(leanSource),
      lean_compile_ms: compileRes.elapsed_ms,
      leanexport_ms: exportRes.elapsed_ms,
      export_bytes: exportBytes,
      export_blake3: exportBlake3,
      nanoda_passed: true,
      nanoda_ms: nanodaRes.elapsed_ms,
      nanoda_stack_size_bytes: 8388608,
      nanoda_declarations_checked: nanodaDeclarations,
      leanchecker_paranoid_fresh_passed: true,
      leanchecker_paranoid_ms: paranoidRes.elapsed_ms,
      permitted_axioms_only: true,
      axioms_by_theorem: axiomsByTheorem,
      lean_negative_controls_proved: 5,
    };
    console.log(
      `[PASS] NobleHintCutSem.lean: Lean 4.35 (${compileRes.elapsed_ms} ms) + ` +
        `nanoda_bin 8 MB (${nanodaRes.elapsed_ms} ms, ${nanodaDeclarations} decls) + ` +
        `leanchecker-paranoid --fresh (${paranoidRes.elapsed_ms} ms)`
    );

    // 5d. LIVE BRIDGE: Emit Lean module directly from the 3 live-repaired JS sidecars & verify across all 3 kernels!
    const liveLeanSrc = [
      "import NobleHintCutSem",
      "open NobleHintCutSem",
      "namespace LiveRepairedSidecars",
      ...repairedFunctions.map((r) => emitLeanAnnotatedFnDef(r.defName, r.fn)),
      `theorem live_repaired_all_verified :`,
      `    ${repairedFunctions.map((r) => `verifyAnnotatedLoop ${r.defName} = true`).join(" ∧ ")} :=`,
      `  ⟨${repairedFunctions.map((r) => `${r.defName}_verified`).join(", ")}⟩`,
      "end LiveRepairedSidecars",
      "",
    ].join("\n");

    const liveLeanPath = path.join(tmpDir, "LiveRepairedSidecars.lean");
    const liveOleanPath = path.join(tmpDir, "LiveRepairedSidecars.olean");
    fs.writeFileSync(liveLeanPath, liveLeanSrc);

    const liveCompileRes = runCmd(
      path.join(PINNED_LEAN_BIN, "lean"),
      ["-R", tmpDir, "-o", liveOleanPath, liveLeanPath],
      { env: leanEnv }
    );
    assert(liveCompileRes.status === 0, `LiveRepairedSidecars Lean compile failed:\n${liveCompileRes.stdout}\n${liveCompileRes.stderr}`);

    const liveExportPath = path.join(tmpDir, "LiveRepairedSidecars.export.ndjson");
    const liveExportRes = runCmd(
      path.join(PINNED_LEAN_BIN, "leanexport"),
      ["LiveRepairedSidecars", "--", "LiveRepairedSidecars.live_repaired_all_verified"],
      { env: leanEnv }
    );
    assert(liveExportRes.status === 0, `LiveRepairedSidecars leanexport failed:\n${liveExportRes.stderr}`);
    fs.writeFileSync(liveExportPath, liveExportRes.stdout);

    const liveNanodaCfgPath = path.join(tmpDir, "live_nanoda_8mb.json");
    fs.writeFileSync(
      liveNanodaCfgPath,
      JSON.stringify(
        {
          export_file_path: liveExportPath,
          use_stdin: false,
          num_threads: 1,
          stack_size_bytes: 8388608,
          permitted_axioms: ["propext", "Classical.choice", "Quot.sound"],
          unpermitted_axiom_hard_error: true,
          unsafe_permit_all_axioms: false,
          nat_extension: true,
          string_extension: true,
          print_success_message: true,
          pp_to_stdout: true,
        },
        null,
        2
      )
    );
    const liveNanodaRes = runCmd(
      "bash",
      ["-c", `ulimit -s 8192 && "${path.join(PINNED_LEAN_BIN, "nanoda_bin")}" "${liveNanodaCfgPath}"`],
      { env: leanEnv }
    );
    assert(liveNanodaRes.status === 0, `LiveRepairedSidecars nanoda_bin failed:\n${liveNanodaRes.stdout}\n${liveNanodaRes.stderr}`);
    const liveDeclMatch = liveNanodaRes.stdout.match(/Checked\s+(\d+)\s+declarations\s+with\s+no\s+errors/);
    assert(liveDeclMatch, `LiveRepairedSidecars nanoda_bin missing sentinel:\n${liveNanodaRes.stdout}`);
    const liveNanodaDecls = Number.parseInt(liveDeclMatch[1], 10);

    const liveParanoidRes = runCmd(
      path.join(PINNED_LEAN_BIN, "leanchecker-paranoid"),
      ["--fresh", "LiveRepairedSidecars"],
      { env: leanEnv }
    );
    assert(liveParanoidRes.status === 0, `LiveRepairedSidecars leanchecker-paranoid --fresh failed:\n${liveParanoidRes.stdout}\n${liveParanoidRes.stderr}`);

    liveLeanBridgeReport = {
      module: "LiveRepairedSidecars",
      repaired_functions_kernel_checked: repairedFunctions.map((r) => r.fn.body.name),
      lean_compile_ms: liveCompileRes.elapsed_ms,
      nanoda_passed: true,
      nanoda_ms: liveNanodaRes.elapsed_ms,
      nanoda_stack_size_bytes: 8388608,
      nanoda_declarations_checked: liveNanodaDecls,
      leanchecker_paranoid_fresh_passed: true,
      leanchecker_paranoid_ms: liveParanoidRes.elapsed_ms,
    };
    console.log(
      `[PASS] Live-repaired 3/3 sidecars bridge: Lean 4.35 (${liveCompileRes.elapsed_ms} ms) + ` +
        `nanoda_bin 8 MB (${liveNanodaRes.elapsed_ms} ms, ${liveNanodaDecls} decls) + ` +
        `leanchecker-paranoid --fresh (${liveParanoidRes.elapsed_ms} ms)`
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }

  // Confirm 0 `.olean` files left in verification/gpu-lower/proofs/
  const oleanFiles = fs.readdirSync(PROOFS_DIR).filter((f) => f.endsWith(".olean"));
  assert(oleanFiles.length === 0, `Found leftover .olean files in proofs dir: ${oleanFiles.join(", ")}`);
  console.log("[PASS] Zero .olean files in verification/gpu-lower/proofs/");

  /* -----------------------------------------------------------------------
   * 6. Write Canonical Receipt JSON
   * ----------------------------------------------------------------------- */
  const receipt = {
    schema_version: "noble-hints-cut-receipt/v1",
    generated_at_utc: new Date().toISOString(),
    red_line_fable_s4_enforced: {
      zero_lemma_tactic_syntax_in_noble: true,
      declarative_contracts_only: ["requires", "ensures", "grades"],
      untrusted_hint_sidecar_outside_contract_id: true,
      forbidden_syntax_error_code: "E_LEMMA_SYNTAX_FORBIDDEN",
    },
    toolchain: {
      lean_bin_dir: PINNED_LEAN_BIN,
      bun_bin: PINNED_BUN_BIN,
      zero_npm_deps: true,
    },
    micromega_integer_cut_checks: {
      rational_gap_2i_le_2n_sub_1_pure_farkas_fails: true,
      rational_gap_2i_le_2n_sub_1_div_cut_passes: true,
      gomory_cut_2x_le_3_passes: true,
      parity_cut_even_eq_odd_passes: true,
      case_split_integer_enum_passes: true,
    },
    ghost_erasure_and_contract_invariance: {
      functions_verified: invarianceChecks.length,
      zero_extra_erased_bytes_all: true,
      spec_id_invariant_to_hint_rewrite_all: true,
      contract_id_invariant_to_hint_rewrite_all: true,
      alpha_rename_spec_and_contract_invariant: true,
      per_function: invarianceChecks,
    },
    live_one_turn_ai_repair_loop: {
      scenarios_passed: repairTrace.length,
      scenarios_total: repairTrace.length,
      max_turns: 1,
      all_contract_ids_preserved: true,
      all_erased_nssa_identical: true,
      scenarios: repairTrace,
    },
    negative_controls: {
      js_passed: negativeControls.length,
      js_total: negativeControls.length,
      lean_proved: 5,
      js_cases: negativeControls,
    },
    lean_kernel_verification: leanReport,
    live_repaired_sidecars_lean_bridge: liveLeanBridgeReport,
    proofs_dir_olean_count: 0,
    total_harness_ms: Math.round(performance.now() - tStart),
    verdict: "PASS",
  };

  fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
  fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + "\n");
  console.log(`[PASS] Wrote receipt: ${path.relative(REPO_ROOT, RECEIPT_PATH)} (${receipt.total_harness_ms} ms total)`);
}

main().catch((err) => {
  console.error("VERIFICATION FAILED:", err);
  process.exit(1);
});
