## Phase 1: Nested-Loop & Bitwise/Slice VCGen Semantics

- [ ] [serial] Extend `verification/gpu-lower/proofs/NobleNssaVcGen.lean` with lexicographic nested-loop soundness (`Prod.Lex`), inner-frame subset composition, and bitwise/slice predicates; pass triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`, `0` native axioms). r[VCGN2-NESTED-01]
- [ ] [serial] Extend `crates/noble-verify-core/src/vcgen_refine_pipeline/loop_vcgen.rs` (`#![no_std]`) to generate and check nested-loop 4-obligation VC bundles with negative tests for frame escape and non-decreasing measures. r[VCGN2-NESTED-01]

## Phase 2: Untrusted Invariant-Hint Synthesizer

- [ ] [parallel] Implement untrusted invariant-hint synthesis in `crates/noble-lower/src/vcgen_synth.rs` emitting candidate `@inv`/`@decreases` data hints, plus adversarial poisoned-hint rejection tests in `noble-witness-check`. r[VCGN2-SYNTH-01]

## Phase 3: Multi-Loop Corpus Proof Closure

- [ ] [serial] Certify `>= 3` multi-loop / bitwise corpus kernels end-to-end at `spec_verified` with zero bespoke per-kernel Lean proofs and verify `check-tcb-hygiene`, `check-tcb-rule-ledger`, and `check-zero-posix`. r[VCGN2-CORPUS-01]
