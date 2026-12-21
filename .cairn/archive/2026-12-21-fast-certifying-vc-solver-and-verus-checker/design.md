## Architecture & Trust Boundaries

1. **Zero Solver Code in the TCB:** `crates/noble-lower/src/vc_cert_solver.rs` is completely untrusted and lives in `noble-lower`. Even a buggy or adversarial solver can only produce a rejected `VcProofCert` — never a false positive.
2. **Tiny Verus-Verified Kernel (`vc_cert_checker_core.rs`):** Checks explicit Farkas-lemma LIA linear combinations, congruence chains, and bitmask interval rules in `#![no_std]` Rust with a Verus soundness proof (`0` panics, `0` integer overflow, `0` `unsafe`).
3. **Explicit Evidence Separation:** Local `< 10 ms` `vc_cert_checker_core` acceptance is typed distinctly from hosted 4-kernel Lean 4.35 / `NLD1` `spec_verified` release admission (`receipt_admit_core` forbids promoting local VC checks directly to `spec_verified` without Lean/`NLD1` replay).
