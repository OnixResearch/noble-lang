## Phase 1: Formal Lean 4.35 CIC Export Specification

- [x] [serial] Author `verification/gpu-lower/proofs/LeanExportCicSpec.lean` formalizing the Lean 4.35 export CIC typing judgment, universe level semantics, definitional equality, inductive positivity/recursor rules, `Quot`, pinned literals, and `NLD1` delta extension; pass triple-kernel replay (`nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid`, `0` native axioms). r[NKERN-SOUND-01]
- [x] [serial] Prove abstract soundness of the fuel-bounded bidirectional checking algorithm and `BaseEnvCheckpoint` delta overlay against `LeanExportCicSpec` in pure Lean 4.35. r[NKERN-SOUND-01]

## Phase 2: Verus Verification of `#![no_std]` Kernel Subsystems

- [x] [parallel] Verify `level_core.rs` in Verus proving universe level normalization, `level_eq`, `level_leq`, and `IMax` soundness with respect to `spec_eval_level`. r[NKERN-SUBSYS-01]
- [ ] [parallel] Verify `expr_arena_core.rs` in Verus proving `KExprArena` hash-consing injectivity, de Bruijn shift/substitution laws, and closed-term cache soundness. r[NKERN-SUBSYS-01]
- [ ] [serial] Verify `whnf_defeq_core.rs` in Verus proving β/ζ/δ/ι/K/η/`Quot`/`Proj`/`Nat` WHNF steps and `is_def_eq` (including `Sort 0`-guarded proof irrelevance) preserve `spec_def_eq` and fail closed on fuel exhaustion. r[NKERN-SUBSYS-01]
- [ ] [serial] Verify `infer_ind_core.rs` and `delta_overlay_core.rs` in Verus proving `infer_type`, mutual-SCC strict positivity, recursor rule typing, `PINNED_LEAN435_NESTED_INDUCTIVE_DECLS`, permitted-axiom subset, and `NLD1` non-shadowing/acyclicity. r[NKERN-SUBSYS-01] r[NKERN-SOUND-01]

## Phase 3: Production Wiring, Defense-in-Depth & Benchmarks

- [x] [serial] Wire `crates/noble-verify-core/src/lean_kernel_nostd.rs` and `delta_verify.rs` onto the Verus-verified kernel cores; add explicit `KernelProofAuthority` typing distinguishing mechanized `#![no_std]` kernel acceptance from hosted 4-kernel replay. r[NKERN-DEFENSE-01]
- [x] [serial] Pin all new Verus obligations in `cargo xtask verify-verus` + `verus-ast-audit --strict-pin-tokens`, pass all CIC negative exploit suites, confirm `cargo xtask check-zero-posix` (`7/7`), and verify `< 5 ms` `NLD1` replay on `binary_delta_bench`. r[NKERN-SOUND-01] r[NKERN-DEFENSE-01]
