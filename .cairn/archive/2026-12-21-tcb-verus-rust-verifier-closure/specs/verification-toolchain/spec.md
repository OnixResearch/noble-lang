# Verus-verified pure cores for the Rust TCB

## ADDED Requirements

### Requirement: TCBVER-CORE-01
r[TCBVER-CORE-01]

All pure deterministic decision, parsing, cryptographic hashing/signature, statement-construction, DAG-closure, and receipt-admission logic in Noble's live Option B / `.npkg` Rust TCB MUST live in `#![no_std]`, `#![forbid(unsafe_code)]`, zero-external-dependency Verus-verified modules with `0` `assume`, `0` `admit`, `0` `external_body`, and `0` `#[allow(...)]` safety-lint suppressions.

- **Cryptographic primitives:** BLAKE3-256 (`blake3_core`), FIPS 202 Keccak-f[1600]/SHAKE256, and NIST SP 800-208 LMS/HSS (`pqc_lms_core`) MUST be Verus-verified for absence of arithmetic/index panics, exact domain framing, and spec correspondence matching `NobleBlake3FastByteProof.lean` and `NoblePqcLmsSem.lean`.
- **Parser & Merkle canonicalizer:** `.nssa` trusted-subset parsing (`nssa_merkle_core`) MUST be Verus-verified for whole-input exhaustion, nesting depth bounds, definite-assignment preservation, and injective canonical serialization.
- **Statement binding & admission:** Option B statement building, transitive DAG closure/axiom auditing (`optb_stmt_core`, `optb_dag_closure_core`), and receipt/claim admission state transitions (`receipt_admit_core`) MUST be Verus-verified so invalid states (linked companion bypass, unproved bound forgery, promotion of `authenticated_unreplayed` or `statement_checked_unadmitted` to `admitted = true` or `spec_verified`) are refuted by proof.

#### Scenario: TCBVER-CASE-01 single-source Verus verification of TCB cores

- GIVEN the Verus-verified `#![no_std]` TCB modules (`blake3_core`, `pqc_lms_core`, `nssa_merkle_core`, `optb_stmt_core`, `optb_dag_closure_core`, `receipt_admit_core`)
- WHEN `cargo xtask verify-verus` and `noble-ci-gates verus-ast-audit --strict-pin-tokens` run offline
- THEN Verus verifies the entire crate with `0` errors, `0` `assume`/`admit`/`external_body`, `0` `not(verus_keep_ghost)` production divergences, and `100%` of production `pub fn`, `spec fn`, and `pub const` declarations match their pinned reviewed-property token hashes

### Requirement: TCBVER-WIRE-01
r[TCBVER-WIRE-01]

Hosted TCB crates (`noble-ssa-ast`, `noble-verify-core`, `noble-pcc`, `noble-witness-check`) MUST execute the Verus-verified core functions directly in production without duplicating validation logic, without exceeding the `noble-pcc` production LOC ratchet (`<= 16,463`), and without regressing bare-metal Zero-POSIX compilation.

- **Zero duplicated logic:** Replacing a verified core call with a weaker local Rust check MUST be rejected by `vein --find-semantic-drift` and `check-tcb-rule-ledger`.
- **Zero-POSIX preservation:** All Verus-verified cores MUST compile cleanly under `cargo xtask check-zero-posix` across `x86_64-unknown-none`, `aarch64-unknown-none`, and `riscv64gc-unknown-none-elf`.

#### Scenario: TCBVER-CASE-02 admission non-promotion enforced by Verus core

- GIVEN a validly signed `.npkg` with valid LMS signature (`authenticated_unreplayed`) or a generic self-equality theorem replay (`statement_checked_unadmitted`)
- WHEN passed into `noble-pcc` and `noble-witness-check` admission entrypoints backed by `receipt_admit_core`
- THEN admission rejects promotion to `admitted = true` and `spec_verified` deterministically, backed by the Verus postcondition of `receipt_admit_core`
