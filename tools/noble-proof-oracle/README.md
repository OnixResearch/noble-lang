# `noble-proof-oracle` — DreamCoder Proof Combinator Oracle & Terrane-Inspired Proof-Review Loop

Zero-dependency Bun CLI implementing an FCIS (Functional Core, Imperative Shell) proof-review scanner, sub-second Lean 4.35 structured goal oracle, DreamCoder pattern distiller, and bounded proof-review loop driver for `OnixResearch/noble-lang`.

## Components

1. **DreamCoder Proof Combinator Library** (`verification/gpu-lower/proofs/NobleOptionBTactics.lean`):
   - Triple-kernel verified (`Lean 4.35.0`, `nanoda_bin` strict 8 MiB stack, `con-ron --verified --jobs=1`, `leanchecker-paranoid --fresh --from-export`), `#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`, zero `sorry`/`admit`/`native_decide`/`bv_decide`.
   - 5 reusable combinator families distilled from Noble's flagship byte proofs:
     - **64-bit `mul`/`add`/`adc` carry decomposition & radix-2^64 modular reduction** (`noble_bvAddC_nat`, `noble_bvAdcC_nat`, `noble_mul64_nat`, `noble_mulHi64_lt_bound`, `noble_radix64_chain3_add`, `noble_pseudo_mersenne_fold`, `noble_poly1305_split130_fold`).
     - **`BitVec 64` arithmetic / shift / rotate / mask normalization** (`noble_bv64_sub_ofNat_sub_ofNat`, `noble_bv64_sub_ofNat_add_ofNat`, `noble_bv64_and_mask_toNat_le`, `noble_bv64_and_pow2_sub_one_toNat`, `noble_bv64_ushr_toNat`, `noble_bv64_shl_toNat`, `noble_bv64_rotl_rotr_inv`, `noble_bv64_rotr_rotl_inv`, `noble_bv64_zeroExtend_truncate_eq`, `noble_bv64_signExtend8_ofNat_lt128`).
     - **Memory frame preservation, half-open disjointness & callee-saved GPR preservation** (`NobleFramePreserved`, `noble_framePreserved_*`, `NobleHalfOpenDisjoint`, `noble_halfOpenDisjoint_*`, `NobleCalleeSavedPreserved`, `noble_calleeSaved_*`).
     - **Straight-line branchless leakage trace composition & secret-independence induction** (`NobleTraceBranchFree`, `nobleExecLoggedN`, `noble_execLoggedN_append`, `noble_ct_multi_step_secret_indep`, `noble_ct_multi_step_branch_free`).
     - **O(1) stack-safe chunked machine-byte decode cursor** (`nobleChunkPopByte`, `nobleChunkConsumeExpected`, `nobleChunkDrop`, `noble_chunkCursor_step_sound`).

2. **Typed Nickel Proof-Review Policy** (`proof-review/contracts.ncl` & `proof-review/policy.ncl`):
   - Explicit modes (`dry-run`, `assisted`, `apply`), fail-closed stop conditions (`dirty-tree`, `trust-boundary-only`, `push-disabled`, `no-weakened-spec`, `no-native-axioms`, `unsupported-apply-pattern`, `validation-failed`, `missing-evidence`, `max-iterations-exceeded`), and sub-lemma classification contract (`simpler | equivalent | stronger | unknown`).

3. **Structured Oracle v2 & Proof-Review CLI** (`tools/noble-proof-oracle/noble-proof-oracle.mjs`):
   - `scan`: Verus `check-ensures` + vacuous `ensures true` detection across `crates/noble-pcc-core/src/*.rs` AND Option B Lean scanner across `verification/gpu-lower/proofs/*.lean` (proof-LOC/machine-byte ratios, forbidden tokens, ranked candidates + focused critique packets).
   - `diagnose --lean <FILE> [--timeout-ms 15000] [--proof-dir DIR]`: Runs pinned Lean 4.35 and runs `extractStructuredDiagnosis` to return `{ schema: "noble-proof-oracle-diagnose/v2", ok, elapsed_ms, corpus_lemmas_indexed, diagnostics: [{ file, line, col, kind, source_line, goal, hypotheses, expected_type, actual_type, instruction_offsets, counterexample_witness, suggested_combinators, suggested_corpus_lemmas }] }` matched against `NobleOptionBTactics`, `NobleReflectiveExecCertSem`, `NobleReflectiveRingSem`, and the full proof corpus.
   - `mine [--root DIR] [--proof-dir DIR] [--query TEXT]`: Runs `mineCorpusLemmas` across `verification/gpu-lower/proofs/*.lean` to index reusable theorem signatures and rank reflective combinators (`NobleReflectiveExecCertSem`, `NobleReflectiveRingSem`, `NobleOptionBTactics`).
   - `distill --lean <FILE>`: Mines recurring proof patterns, exact `proof_loc`, `theorem_count`, `avg_lines_per_theorem`, and candidate combinator extraction suggestions.
   - `review-loop --mode dry-run`: Bounded Terrane-style loop driver enforcing all stop conditions and emitting a deterministic SHA-256-digested JSON receipt.

## Usage

```bash
# Run full unit & integration test suite
bun test tools/noble-proof-oracle/oracle.test.mjs

# Scan Verus + Lean Option B corpus
bun tools/noble-proof-oracle/noble-proof-oracle.mjs scan --max 10

# Diagnose a Lean proof file with structured goal/offset/counterexample & reflective combinator suggestions
bun tools/noble-proof-oracle/noble-proof-oracle.mjs diagnose --lean path/to/Proof.lean --timeout-ms 15000

# Mine reusable corpus lemmas & reflective combinators
bun tools/noble-proof-oracle/noble-proof-oracle.mjs mine --query "checkExecCert ExecCert"

# Mine recurring proof patterns & LOC metrics
bun tools/noble-proof-oracle/noble-proof-oracle.mjs distill --lean verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean

# Run bounded proof-review loop in dry-run mode
bun tools/noble-proof-oracle/noble-proof-oracle.mjs review-loop --mode dry-run
```
