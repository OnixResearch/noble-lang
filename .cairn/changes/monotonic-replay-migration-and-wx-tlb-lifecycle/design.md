# Design: Native Nonce/Epoch Monotonicity, SIP Migration Anti-Rollback & Multi-Core W^X/TLB Lifecycle Monotonicity

## 1. Grounded Baseline (`f25efe39`, 2026-12-17)

- `verification/gpu-lower/proofs/NoblePddbAeadSpec.lean`: 9 abstract spec theorems on reserve-before-seal uniqueness and post-crash nonce monotonicity; not yet bridged to native `os_pddb_aead.nssa` / `os_aead_chacha.nssa` / `os_quic_tls13.nssa` bytes.
- `crates/noble-lower/src/bin/noble-multi-isa.rs` & `kernels/os/os_cont_suspend.nssa`: runtime `TransferLedger` and single-use continuation checks (`-64` on 2nd resume), unverified in Verus.
- `verification/gpu-lower/proofs/X86_64PageTableTsoSem.lean`, `NobleRoPtImmutabilitySem.lean`, `crates/noble-pcc-elf-core/src/wx_hotswap_core.rs`: single-slot generation monotonicity + RO-PT immutability + single-core `invlpg` bridge; no full multi-core `RETIRE -> TLB_SHOOTDOWN -> RECLAIM` EBR monotonicity proof under TSO/ARMv8.

## 2. Formal Models & Proofs

### 2.1 `NobleNativeNonceEpochMonotone.lean` (Triple-Kernel Lean 4.35)
- Connect `NoblePddbAeadSpec` durable nonce reservation and `os_quic_tls13` / `os_aead_chacha` anti-replay windows directly to concrete `StoreWorld` / native x86-64 memory-word transitions:
  - **Theorem (`native_seal_advances_durable_nonce_strictly`):** Every successful native seal updates durable journal word `nonce_hi` strictly (`nonce' > nonce`) before emitting ciphertext and fails closed (`-34` / exhaustion) on wrap or replay.
  - **Theorem (`native_key_phase_monotone`):** Key-update epoch transitions strictly advance (`epoch' = epoch + 1`) and reject frames authenticated under retired epochs once grace window closes.
  - **Theorem (`crash_recovery_preserves_nonce_lower_bound`):** Across any crash/restart interleaving after durable journal commit, recovered `nonce_rec >= last_emitted_nonce + 1`.

### 2.2 `migration_ledger_core.rs` (Verus `#![no_std]`) + `NobleMigrationMonotone.lean`
- Model SIP migration states as an ordinal lattice `Running (0) < Frozen (1) < Transferred (2)` and continuation token consumption as a monotone bitset `consumed : Seq<bool>`:
  - **Theorem (`lemma_sip_state_strictly_monotone`):** Every valid transition satisfies `ord(next) >= ord(prev)`, and once `Transferred`, no transition can return to `Running` or `Frozen` (zero split-brain across crash/restart or duplicate network delivery).
  - **Theorem (`lemma_continuation_token_single_use_irreversible`):** Once `resume(tok)` succeeds, `consumed'[tok] = true`, and every subsequent `resume(tok)` fails closed (`-64`) monotonically across all future states.
  - Wire directly into `noble-multi-isa.rs` / SIP migration admission.

### 2.3 `NobleWxTlbLifecycleMonotone.lean` (Triple-Kernel Lean 4.35) + `wx_hotswap_core.rs` (Verus)
- Formalize the 6-state multi-core page slot lifecycle:
  `Unmapped(0) -> RwLoad(1) -> SealedRx(2) -> Retiring(3) -> ShootdownDone(4) -> Reclaimed(5)` parameterized by `(vaddr, gen)` and per-core TLB views `tlb_c` + global EBR epoch `E`:
  - **Theorem (`wx_lifecycle_strictly_monotone_per_gen`):** Within a fixed generation `gen`, state ordinal advances strictly monotonically; a slot can never revert from `SealedRx` to `RwLoad` or from `Retiring` back to `SealedRx`.
  - **Theorem (`no_core_executes_retired_slot_after_shootdown`):** Under x86-TSO / ARMv8 release-acquire visibility, once every core `c` observes `invlpg`/CR3 barrier at epoch `e_c >= retire_epoch`, `tlb_c` contains zero stale executable PTEs for `(vaddr, gen)`, making physical page reclamation (`Reclaimed`) safe for a strictly higher generation `gen' > gen`.
  - **Negative control:** Constructively prove that skipping cross-core shootdown (`Retiring -> Reclaimed` directly) allows a lagging core to execute a stale mapping while a new generation writes to the same physical frame.
