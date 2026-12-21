## Phase 1: Verus-Verified `#![no_std]` Proof Checker Core

- [x] [serial] Author and Verus-verify `crates/noble-pcc-elf-core/src/vc_cert_checker_core.rs` (Farkas LIA + congruence closure + bitmask interval proof checker) with full soundness proofs and forged-cert negative tests; mirror into `noble-pcc-core` and pin in `cargo xtask verify-verus`. r[FASTVC-CHECKER-01]

## Phase 2: Untrusted `< 10 ms` Certifying Solver

- [x] [serial] Implement untrusted `crates/noble-lower/src/vc_cert_solver.rs` emitting `VcProofCert` objects for `.nssa` refinement and bounded-loop VCs with `< 10 ms` benchmark verification and counterexample diagnostics on failed VCs. r[FASTVC-SOLVER-01]

## Phase 3: Pure-Kernel Lean 4.35 / `NLD1` Lifting & Evidence Gating

- [x] [serial] Implement deterministic `VcProofCert -> Lean 4.35 / NLD1` lifting (`0` native axioms), enforce non-promotion of unlifted local checks in `receipt_admit_core`, and verify `check-zero-posix` (`7/7`), `check-tcb-hygiene` (`14/14`), and `verify-verus` (`0` errors). r[FASTVC-LIFT-01]
