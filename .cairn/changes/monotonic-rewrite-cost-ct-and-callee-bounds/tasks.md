## Phase 1: Rewrite-Pass Cost, Size, Stack & CT-Leakage Monotonicity

- [ ] [parallel] Author `verification/gpu-lower/proofs/NobleRewriteMonotone.lean` proving step-count, encoded-byte-length, peak-stack, and CT-leakage monotonicity across all 29 rewrite rules and arbitrary multi-rule `applyExtRewritePass` traces (plus unsafe-rule refutations), verified under triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`). r[MONOOPT-REWRITE-01]
- [ ] [serial] Enforce the proved cost/size/CT monotonicity guard in `crates/noble-isa-lap/src/rewrite_opt.rs` with negative tests rejecting any candidate rewrite that expands bytes, grows stack, or introduces secret-dependent control/memory ops. r[MONOOPT-REWRITE-01]

## Phase 2: Input-Measure & Callee-Tightening Composition Monotonicity

- [ ] [parallel] Author `verification/gpu-lower/proofs/NobleCalleeBoundMonotone.lean` proving input-measure monotonicity of `LinearInsnBound`/`fragmentBound` and `caller_admitted_under_tighter_callee` (composing `X86_64StoreWorldSem`, `NobleNativeRefineExt2`, and `StoreLinkedBaseSem`), verified under triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`). r[MONOOPT-CALLEE-01]
- [ ] [serial] Register both new Lean modules in `flake.nix`, `ACTIVE_CORE_PROOF_FILES`, and `xtask/src/hygiene.rs`, and verify `lean-core-uniqueness` (`0` violations) and `cargo test --offline -p noble-isa-lap`. r[MONOOPT-REWRITE-01] r[MONOOPT-CALLEE-01]
