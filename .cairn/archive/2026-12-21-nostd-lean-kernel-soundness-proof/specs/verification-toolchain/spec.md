# Verus-verified CIC kernel subsystems

## ADDED Requirements

### Requirement: NKERN-SUBSYS-01
r[NKERN-SUBSYS-01]

Every core algorithm of `NoStdLeanKernel` (`level_core`, `expr_arena_core`, `whnf_defeq_core`, `infer_ind_core`, `delta_overlay_core`) MUST be verified in Verus as `#![no_std]`, `#![forbid(unsafe_code)]`, zero-`#[allow]` Rust with `0` `assume`/`admit`/`external_body` and pinned in `verus-reviewed-properties.json`.

- **Universe & conversion laws:** `level_eq`/`level_leq`, `whnf` (β/ζ/δ/ι/K/η/`Quot`/`Proj`/`Nat`), and `is_def_eq` MUST carry machine-checked Verus postconditions establishing preservation of `spec_eval_level` and `spec_def_eq`.
- **Inductive & delta integrity:** Mutual-SCC strict positivity, constructor/recursor telescope matching, `PINNED_LEAN435_NESTED_INDUCTIVE_DECLS`, and `NLD1` non-shadowing MUST be proved in Verus rather than enforced only by unit tests.

#### Scenario: NKERN-CASE-03 zero-POSIX compilation and sub-5ms NLD1 replay preserved

- GIVEN the Verus-verified `NoStdLeanKernel` subsystems wired into `noble-verify-core`
- WHEN `cargo xtask verify-verus`, `cargo xtask check-zero-posix`, and `binary_delta_bench` run offline
- THEN Verus passes with `0` errors, all 3 bare-metal Rust targets (`x86_64`, `aarch64`, `riscv64gc`) compile cleanly, and `NLD1` delta replay completes in `< 5 ms`
