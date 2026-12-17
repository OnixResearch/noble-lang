## Phase 1: General-Purpose AAPCS64 Regalloc & `locations/v2`

- [ ] [serial] Implement `crates/noble-lower/src/aarch64_regalloc.rs` (`#![forbid(unsafe_code)]`, 0 raw byte sites, typed `A64Inst` only) supporting bounded loops, stack spills, `call_sw`, and `locations/v2` reports. r[A64GEN-REGALLOC-01]
- [ ] [parallel] Extend `noble-ci-gates lap-constructor-audit` and `llvm-mc 21.1.8` AArch64 differential tests to cover all regalloc-emitted instructions. r[A64GEN-REGALLOC-01]

## Phase 2: Lean 4.35 `Aarch64NativeRefine` Validator

- [ ] [serial] Author `verification/gpu-lower/proofs/Aarch64NativeRefine.lean` proving AAPCS64 prologue/epilogue, callee-saved registers, read-only regions, concrete `peakStackFn`, and closed-form instruction bounds under triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`, `0` native axioms). r[A64GEN-REFINE-01]
- [ ] [parallel] Wire `Aarch64NativeRefine.lean` into `flake.nix`, `ACTIVE_CORE_PROOF_FILES`, and `REQUIRED_LEAN_FILES`. r[A64GEN-REFINE-01]

## Phase 3: Live ARM64 `PROT_NONE` Parity Gate

- [ ] [serial] Build a Lattice DAG (`workflows/noble-aarch64-parity.ncl`) executing `>= 5,000` `PROT_NONE` + poisoned-stack differential runs on compiled AArch64 slices (typing `aarch64_native_silicon` vs `qemu_aarch64_emulated` honestly) and verify `check-tcb-hygiene` + `lean-core-uniqueness`. r[A64GEN-SILICON-01]
