## Phase 1: RISC-V Sail & ARM ASL Reference Semantics Extraction

- [ ] [parallel] Pin upstream RISC-V Sail Lean 4 output and prove 100% `Rv64Inst` step correspondence against `Riscv64InOrderSem.lean` under triple-kernel Lean 4.35 (`0` native axioms). r[ISACORR-SAIL-01]
- [ ] [parallel] Pin extracted ARM ASL / x86-64 formal reference semantics subsets and prove step correspondence against `Aarch64PureSem.lean` and `X86_64RegAllocSem.lean` under triple-kernel Lean 4.35 (`0` native axioms). r[ISACORR-SAIL-01]

## Phase 2: Microarchitectural Observer CT Upgrade

- [ ] [serial] Extend `NobleLeakageContract.lean` and `NobleCtCompositionClosed.lean` with `MicroArchObserver` (64 B cache lines, PC/branch trace, DIT opcode allowlist) + negative controls rejecting secret-indexed loads and variable-latency ops. r[ISACORR-CT-01]

## Phase 3: Flake & Receipt Wiring

- [ ] [serial] Bind `sail_asl_correspondence_blake3` into `ReleaseReceipt`, register all new Lean modules in `flake.nix` + `ACTIVE_CORE_PROOF_FILES` + `REQUIRED_LEAN_FILES`, and verify `lean-core-uniqueness` (`0` violations) + `check-tcb-hygiene` (`14/14`). r[ISACORR-RECEIPT-01]
