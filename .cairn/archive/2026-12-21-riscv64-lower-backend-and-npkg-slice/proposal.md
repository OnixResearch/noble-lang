## Why

Noble already has a triple-kernel Lean 4.35 in-order RISC-V model (`Riscv64InOrderSem.lean`) and an open-source softcore instruction-retirement prototype, but **no Rust `noble-lower` RISC-V 64 codegen backend** and no `.npkg` v2 RISC-V slice support. Without a real Rust emitter and ELF64/`EM_RISCV` loader path, RISC-V remains a Lean-only paper target.

## What Changes

- Implement a typed `rv64im` / `rv64gc` instruction encoder (`crates/noble-lower/src/rv64_typed.rs`, `#![forbid(unsafe_code)]`, 100% constructor-audited) and initial `.nssa -> RV64` lowering backend in `crates/noble-lower/`. r[RV64-EMIT-01]
- Extend `noble-pcc-elf-core` (`elf64_loader.rs`, Verus-verified `EM_RISCV = 243`) and `noble-verify-core` (`npkg_core.rs`) to admit `riscv64` `.npkg` v2 fat slices with zero POSIX dependencies (`check-zero-posix` already compiles all 6 `#![no_std]` crates on `riscv64gc-unknown-none-elf`). r[RV64-NPKG-01]
- Prove symbolic encode/decode roundtrip and native lowering refinement connecting `rv64_typed.rs` to `Riscv64InOrderSem.lean` (`Riscv64EncodingDiff.lean` + `Riscv64LowerRefinement.lean`, triple-kernel Lean 4.35, `0` native axioms), verified differentially against `llvm-mc 21.1.8` (`--triple=riscv64`) and QEMU-riscv64 / Verilator open softcore execution. r[RV64-PROOF-01]

## Impact

Promotes RISC-V 64 from a standalone Lean semantics file to an end-to-end compiled, `.npkg`-packaged, triple-kernel-verified target matching Noble's open-silicon roadmap.
