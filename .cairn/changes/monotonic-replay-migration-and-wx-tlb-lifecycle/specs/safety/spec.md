# Multi-core W^X + TLB shootdown lifecycle and SIP migration monotonicity

## ADDED Requirements

### Requirement: MONOLIFE-MIGR-01
r[MONOLIFE-MIGR-01]

Cross-ISA SIP migration ledgers (`TransferLedger`) and 64-byte linear continuation tokens (`os_cont_suspend.nssa`) MUST execute Verus-verified `migration_ledger_core` proving strict ordinal state progression (`Running < Frozen < Transferred`), irreversible single-use token consumption, and anti-rollback across crash/restart and duplicate network delivery.

#### Scenario: MONOLIFE-CASE-01 duplicate continuation resume and post-transfer rollback rejected

- GIVEN a transferred SIP or an already-resumed 64-byte linear continuation token replayed after a simulated crash/restart
- WHEN evaluated by `migration_ledger_core` and `NobleMigrationMonotone.lean`
- THEN replay and rollback are rejected fail-closed (`ERR_SIP_TRANSFERRED` / `-64`) with zero split-brain execution

### Requirement: MONOLIFE-WXTLB-01
r[MONOLIFE-WXTLB-01]

Multi-core W^X page-slot transitions MUST obey a proved strictly monotone 6-state lifecycle (`Unmapped -> RwLoad -> SealedRx -> Retiring -> ShootdownDone -> Reclaimed`) per `(vaddr, gen)` under Verus `wx_hotswap_core` and triple-kernel Lean 4.35 `NobleWxTlbLifecycleMonotone.lean`, prohibiting physical frame reclamation or generation reuse before cross-core `invlpg`/CR3 shootdown completion under x86-TSO / ARMv8 weak memory.

#### Scenario: MONOLIFE-CASE-02 premature reclamation without shootdown refuted

- GIVEN a retired W^X page slot at `(vaddr, gen)` where core 1 has not yet observed the `invlpg`/CR3 barrier
- WHEN a transition attempts `Retiring -> Reclaimed` directly
- THEN `wx_hotswap_core` rejects reclamation fail-closed and `NobleWxTlbLifecycleMonotone.lean` exhibits the concrete stale-TLB execution counterexample
