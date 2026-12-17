## Why

Three security-critical runtime and hardware lifecycle monotonicity invariants are currently enforced only by abstract spec models or unverified Rust runtime checks rather than end-to-end machine-checked proofs:

1. **Native-byte nonce, anti-replay & key-phase monotonicity (`os_pddb_aead.nssa`, `os_aead_chacha.nssa`, `os_quic_tls13.nssa`, `os_blake3_auth.nssa`):** `NoblePddbAeadSpec.lean` proves crash-safe nonce monotonicity only at the **abstract specification level**—not down to the lowered x86-64/AArch64 machine bytes or across durable NVMe journal recovery and `0 -> 1` QUIC/TLS 1.3 key-update epoch transitions.
2. **Cross-ISA SIP migration & linear continuation-token anti-rollback (`TransferLedger`, `os_cont_suspend.nssa`, `noble-multi-isa.rs`):** State progression (`RUNNING -> FROZEN -> TRANSFERRED`), single-use 64-byte linear continuation tokens, and `AuthenticatedMigrationEnvelope` replay rejection are checked in unverified Rust rather than proved monotone across crash/restart and network-replay traces.
3. **Full multi-core W^X + TLB shootdown lifecycle monotonicity (`X86_64PageTableTsoSem.lean`, `NobleRoPtImmutabilitySem.lean`, `wx_hotswap_core.rs`):** While single-slot generation monotonicity and RO-PT immutability are proved, we have not proved full multi-core lifecycle monotonicity across `RW_LOAD -> SEAL_RX -> HOTSWAP -> RETIRE -> TLB_SHOOTDOWN -> RECLAIM`—specifically that a retired `(vaddr, generation)` can never be re-executed on *any* core before an `invlpg`/CR3 shootdown barrier completes, and that epoch-based reclamation (EBR) counters advance strictly monotonically under x86-TSO / ARMv8 weak memory.

## What Changes

- Prove **native-byte nonce, anti-replay & key-epoch monotonicity** in pure Lean 4.35 (`NobleNativeNonceEpochMonotone.lean`, triple-kernel verified) connecting `NoblePddbAeadSpec` and QUIC/AEAD anti-replay/key-update transitions directly to lowered `.nssa` / x86-64 machine-byte state transitions across simulated power-loss/journal recovery. r[MONOLIFE-NONCE-01]
- Extract and Verus-verify `#![no_std]` `migration_ledger_core.rs` in `crates/noble-pcc-core/src/` (and companion Lean theorem `NobleMigrationMonotone.lean`) proving strict monotone progression (`RUNNING < FROZEN < TRANSFERRED`), single-use continuation-token consumption (`consumed(t)` is monotone irreversible), and crash/network-replay anti-rollback for `TransferLedger` and `os_cont_suspend.nssa`. r[MONOLIFE-MIGR-01]
- Prove **full multi-core W^X + TLB shootdown + EBR lifecycle monotonicity** in pure Lean 4.35 (`NobleWxTlbLifecycleMonotone.lean`, extending `X86_64PageTableTsoSem` and `NobleRoPtImmutabilitySem`) and Verus (`wx_hotswap_core.rs`), proving that no core can execute a retired `(vaddr, generation)` prior to cross-core `invlpg`/CR3 shootdown completion and that EBR epoch reclamation advances monotonically under x86-TSO / ARMv8 weak memory. r[MONOLIFE-WXTLB-01]

## Impact

Closes the remaining runtime-lifecycle monotonicity gaps across persistent cryptography, cross-ISA mobile execution, and multi-core W^X memory reclamation.
