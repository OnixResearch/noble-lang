# Mechanized Sail/ASL ISA correspondence and microarchitectural observer CT model

## ADDED Requirements

### Requirement: ISACORR-SAIL-01
r[ISACORR-SAIL-01]

Pure Lean 4.35 modules (`IsaSailAslCorrespondence.lean`) MUST prove step-level correspondence between Noble's ISA semantics (`Riscv64InOrderSem`, `Aarch64PureSem`, `X86_64RegAllocSem`) and pinned extracted authoritative reference semantics (RISC-V Sail, ARM ASL, x86-64 reference semantics) for 100% of emitted instruction constructors, passing triple-kernel Lean 4.35 (`0` native axioms).

#### Scenario: ISACORR-CASE-01 Sail RISC-V and ASL AArch64 step correspondence passes triple-kernel replay

- GIVEN every `Rv64Inst` and `A64Inst` constructor emitted by `noble-lower`
- WHEN proved bisimilar to the pinned Sail/ASL extracted semantics in `IsaSailAslCorrespondence.lean`
- THEN all step-correspondence theorems pass `nanoda_bin` 8 MiB, `con-ron`, and `leanchecker-paranoid` with `0` native axioms

### Requirement: ISACORR-CT-01
r[ISACORR-CT-01]

`NobleLeakageContract.lean` MUST prove secret-independence under an explicit `MicroArchObserver` model (64 B cache-line access trace, PC/branch-predictor trace, and data-independent-timing instruction allowlist) across all secret-handling crypto kernels, rejecting any secret-indexed load/store or variable-latency opcode fail-closed.

#### Scenario: ISACORR-CASE-02 secret-dependent cache-line access or variable-latency div rejected by proof

- GIVEN a crypto kernel executing a secret-indexed table lookup or variable-latency `div` on secret registers
- WHEN audited under the `MicroArchObserver` CT contract
- THEN the CT checker rejects the kernel fail-closed while all shipped CNSA 2.0 / AEAD / BLAKE3 kernels pass

### Requirement: ISACORR-RECEIPT-01
r[ISACORR-RECEIPT-01]

`ReleaseReceipt` MUST record ISA correspondence provenance (`sail_asl_correspondence_blake3`) while explicitly retaining `ResidualAssumption::CpuMicroarchitecture` for speculative/physical hardware errata outside the formal ISA spec.

#### Scenario: ISACORR-CASE-03 receipt binds Sail/ASL correspondence while preserving honest residual hardware disclosure

- GIVEN a `T1_NATIVE_BYTES` release receipt issued after ISA correspondence verification
- WHEN validated by `noble-pcc` / `noble-witness-check`
- THEN receipt binds the pinned correspondence digest and fails closed if `CpuMicroarchitecture` is stripped
