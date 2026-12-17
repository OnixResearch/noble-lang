## Phase 1: Cryptographic TCB Cores (`blake3_core` & `pqc_lms_core`)

- [x] [parallel] Author Verus-verified `#![no_std]` `blake3_core.rs` (zero external deps, zero `unsafe`, zero `#[allow]`) proving compression, CV chaining, and slice bounds; verify bit-for-bit parity against `NobleBlake3FastByteProof.lean` and official BLAKE3 vectors. r[TCBVER-CORE-01]
- [x] [parallel] Author Verus-verified `#![no_std]` `pqc_lms_core.rs` proving FIPS 202 Keccak-f[1600]/SHAKE256, SP 800-208 `LMOTS_SHAKE_N32_W8`, `LMS_SHAKE_M32_H5`/`H10`, 2-level HSS verification, and constant-time root comparison; wire into `crates/noble-verify-core/src/pqc_lms.rs` and `crates/noble-pcc/src/pqc_lms.rs`. r[TCBVER-CORE-01] r[TCBVER-WIRE-01]

## Phase 2: Parser, Merkle & Statement-Binding Cores

- [x] [parallel] Author Verus-verified `#![no_std]` `nssa_merkle_core.rs` proving whole-input exhaustion, nesting cap `<= 64`, definite-assignment soundness, and injective canonical Merkle framing; wire into `crates/noble-ssa-ast/src/{parser,merkle,roles}.rs` and update `docs/tcb.lock` (`verus_verified: true` for verified cores). r[TCBVER-CORE-01] r[TCBVER-WIRE-01]
- [x] [parallel] Author Verus-verified `#![no_std]` `optb_stmt_core.rs` and `optb_dag_closure_core.rs` proving consumer-owned statement construction, linked-companion refusal, transitive DAG closure, cycle absence, permitted-axiom subset, and pinned prelude digest checks; wire into `noble-verify-core` and `noble-pcc/src/release/option_b_{stmt_builder,sandbox}.rs`. r[TCBVER-CORE-01] r[TCBVER-WIRE-01]
- [x] [serial] Author Verus-verified `#![no_std]` `receipt_admit_core.rs` proving strict non-promotion from `authenticated_unreplayed`/`statement_checked_unadmitted`, required `(translation + entry non-vacuity + spec equality)` join for `spec_verified`, and `ProvenBound`/`BoundaryAuditLedger` integrity; wire into `noble-pcc` and `noble-witness-check`. r[TCBVER-CORE-01] r[TCBVER-WIRE-01]

## Phase 3: Gate Ratchets, Vermilion Expansion & Clean Verification

- [x] [serial] Update `verus-reviewed-properties.json`, `cargo xtask verify-verus` (`VERIFIED_COUNT` ratchet `> 949`), `noble-ci-gates verus-ast-audit --strict-pin-tokens`, and `docs/tcb.lock` / `docs/tcb-rule-ledger.json` with zero `assume`/`admit`/`external_body`. r[TCBVER-GATE-01]
- [ ] [serial] Expand `cargo xtask verify-vermilion-core` to cover all new userland Verus TCB modules with exact per-module membership and measured solver provenance. r[TCBVER-GATE-01]
- [ ] [serial] Verify `cargo xtask check-tcb-hygiene` (`14/14` PASS, `noble-pcc` `prod_loc <= 16,463`), `cargo xtask check-zero-posix` (`7/7` PASS), `cargo xtask verify-verus` (0 errors), `vein --find-semantic-drift` (`0` high-confidence findings), and full offline workspace tests. r[TCBVER-WIRE-01] r[TCBVER-GATE-01]
