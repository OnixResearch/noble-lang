## Phase 1: Native Nonce, Anti-Replay & Key-Epoch Monotonicity

- [ ] [parallel] Author `verification/gpu-lower/proofs/NobleNativeNonceEpochMonotone.lean` bridging `NoblePddbAeadSpec` and QUIC/AEAD anti-replay/key-phase transitions directly to native x86-64 memory-word transitions across crash/recovery, verified under triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`). r[MONOLIFE-NONCE-01]

## Phase 2: Verus Migration Ledger & Continuation-Token Anti-Rollback

- [ ] [parallel] Author Verus-verified `#![no_std]` `crates/noble-pcc-core/src/migration_ledger_core.rs` and Lean `verification/gpu-lower/proofs/NobleMigrationMonotone.lean` proving `Running < Frozen < Transferred` ordinal monotonicity, irreversible single-use continuation-token consumption, and crash/replay anti-rollback; wire into `crates/noble-lower/src/bin/noble-multi-isa.rs`. r[MONOLIFE-MIGR-01]

## Phase 3: Multi-Core W^X + TLB Shootdown + EBR Lifecycle Monotonicity

- [ ] [parallel] Author `verification/gpu-lower/proofs/NobleWxTlbLifecycleMonotone.lean` and extend Verus `crates/noble-pcc-elf-core/src/wx_hotswap_core.rs` proving 6-state `(vaddr, gen)` lifecycle monotonicity, cross-core `invlpg`/CR3 shootdown safety before physical frame reclamation under x86-TSO/ARMv8, and missing-shootdown stale-execution counterexample. r[MONOLIFE-WXTLB-01]
- [ ] [serial] Pin all new Verus obligations in `cargo xtask verify-verus` + `verus-ast-audit --strict-pin-tokens`, wire new Lean modules into `flake.nix` & `ACTIVE_CORE_PROOF_FILES`, and verify `check-zero-posix` (`7/7`), `lean-core-uniqueness` (`0` violations), and `check-tcb-hygiene` (`14/14`). r[MONOLIFE-NONCE-01] r[MONOLIFE-MIGR-01] r[MONOLIFE-WXTLB-01]
