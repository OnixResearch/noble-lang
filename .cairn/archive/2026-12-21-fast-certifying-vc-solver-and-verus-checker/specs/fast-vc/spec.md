# Fast untrusted certifying VC solver (`< 10 ms`) with Verus-verified `#![no_std]` checker and Lean `NLD1` lifting

## ADDED Requirements

### Requirement: FASTVC-SOLVER-01
r[FASTVC-SOLVER-01]

The untrusted solver (`crates/noble-lower/src/vc_cert_solver.rs`) MUST discharge first-order `.nssa` refinement and bounded-loop VCs (LIA, congruence closure, bitmask/range rules) and emit compact `VcProofCert` witnesses in `< 10 ms` median latency.

#### Scenario: FASTVC-CASE-01 refinement and bounded-loop VCs discharge in under 10 ms

- GIVEN a suite of `.nssa` kernels carrying refinement aliases, bounds checks, and bounded loops (including `noble_mem_zero` and `resp_reply_format`)
- WHEN solved by `vc_cert_solver` and checked by `vc_cert_checker_core`
- THEN valid VCs emit accepted `VcProofCert` witnesses in `< 10 ms` median time while invalid VCs return a counterexample witness

### Requirement: FASTVC-CHECKER-01
r[FASTVC-CHECKER-01]

`crates/noble-pcc-elf-core/src/vc_cert_checker_core.rs` MUST be Verus-verified (`0` errors, `0` `assume`/`admit`/`external_body`) proving that acceptance of any `VcProofCert` implies validity of the VC over all inputs, and MUST reject forged/mutated certificates fail-closed.

#### Scenario: FASTVC-CASE-02 forged Farkas coefficient or mutated congruence step rejected fail-closed

- GIVEN a `VcProofCert` with a 1-bit flipped Farkas multiplier, negative weight, or broken congruence edge
- WHEN checked by Verus-verified `vc_cert_checker_core`
- THEN the checker rejects every forged certificate fail-closed with zero panics

### Requirement: FASTVC-LIFT-01
r[FASTVC-LIFT-01]

Accepted `VcProofCert` objects MUST lift deterministically to pure-kernel Lean 4.35 / `NLD1` proof terms (`0` native axioms) for release `spec_verified` admission, and unlifted local checks MUST NEVER be promoted to `spec_verified`.

#### Scenario: FASTVC-CASE-03 lifted Lean proof passes triple-kernel replay while unlifted check cannot claim spec_verified

- GIVEN an accepted `VcProofCert` lifted to Lean 4.35 / `NLD1` vs an unlifted local check
- WHEN replayed through `nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid` and `receipt_admit_core`
- THEN the lifted proof achieves `spec_verified` cleanly with `0` native axioms, while an unlifted check fails closed on release admission
