## Why

Discharging `.nssa` refinement and bounded-loop VCs currently requires spawning a full Lean 4.35 process (seconds per edit), which slows down AI coding loops and human iteration. An **untrusted** fast certifying solver (linear integer arithmetic, congruence closure, and bounded bitvector/mask reasoning) emitting compact proof objects checked in `< 10 ms` by a tiny **Verus-verified `#![no_std]` proof checker** — and mechanically liftable to `NLD1` Lean 4.35 terms for release `spec_verified` certification — delivers instant local verification feedback without adding any solver code to the TCB.

## What Changes

- Implement an **untrusted** pure-Rust certifying VC solver (`crates/noble-lower/src/vc_cert_solver.rs`, outside TCB) combining linear integer arithmetic (LIA), congruence closure (CC), and interval/bitmask propagation to emit compact, checkable proof certificates (`VcProofCert`) for `.nssa` refinement and bounded-loop VCs in `< 10 ms`. r[FASTVC-SOLVER-01]
- Author and Verus-verify a tiny `#![no_std]` proof-object checker (`crates/noble-pcc-elf-core/src/vc_cert_checker_core.rs`, `0` errors, `0` `assume`/`admit`/`external_body`) that checks `VcProofCert` in `< 2 ms` and proves soundness: if the checker accepts a `VcProofCert`, the corresponding arithmetic/congruence VC holds universally over all 64-bit inputs. r[FASTVC-CHECKER-01]
- Add deterministic `VcProofCert -> Lean 4.35 / NLD1` proof-term lifting so fast local checks seamlessly upgrade to full 4-kernel `spec_verified` release receipts (`Lean 4.35` + `nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid`, `0` native axioms), while explicitly enforcing that local solver-only checks never mint `spec_verified` (`local_vc_checked_unreplayed`, `admitted: false` for release). r[FASTVC-LIFT-01]

## Impact

Cuts the AI/human `.nssa` verification feedback loop from seconds to `< 10 ms` while keeping the solver 100% untrusted and preserving Noble's 4-kernel release certification bar.
