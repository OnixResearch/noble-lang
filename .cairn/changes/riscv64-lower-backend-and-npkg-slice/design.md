## Architecture & Trust Boundaries

1. **Typed RV64 Encoder + LAP Audit:** `crates/noble-lower/src/rv64_typed.rs` defines an exhaustive `Rv64Inst` enum matching `Riscv64InOrderSem.lean` constructor-for-constructor, enforced by `noble-ci-gates lap-constructor-audit` and `llvm-mc --triple=riscv64` differential tests.
2. **Verus-Verified `EM_RISCV` Loader Core:** `crates/noble-pcc-elf-core/src/elf64_loader.rs` and `npkg_header_core.rs` add explicit `TargetIsa::Riscv64` (`EM_RISCV = 243`, 4-byte aligned instruction slices) with Verus proofs of alignment, W^X separation, and non-overlap.
3. **Triple-Kernel Refinement & Honest Cycle Model:** `Riscv64LowerRefinement.lean` proves byte-level lowering refinement against `Riscv64InOrderSem` while preserving explicit disclosure of in-order vs out-of-order timing assumptions (`ResidualAssumption::CpuMicroarchitecture`).
