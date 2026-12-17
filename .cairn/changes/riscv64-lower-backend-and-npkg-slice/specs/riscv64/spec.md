# Rust `noble-lower` RISC-V 64 backend, `.npkg` slice admission, and Lean refinement

## ADDED Requirements

### Requirement: RV64-EMIT-01
r[RV64-EMIT-01]

`crates/noble-lower` MUST provide a `#![forbid(unsafe_code)]` typed `Rv64Inst` encoder and `.nssa -> RV64` lowering backend with 100% constructor audit parity and `llvm-mc 21.1.8 --triple=riscv64` bit-exact agreement.

#### Scenario: RV64-CASE-01 typed RV64 encoder matches llvm-mc across all constructors

- GIVEN all `Rv64Inst` variants emitted by `rv64_typed.rs`
- WHEN encoded to 32-bit LE instructions and disassembled by `llvm-mc 21.1.8 --triple=riscv64`
- THEN 100% of instructions match `llvm-mc` bit-for-bit with zero unencoded or raw-byte escape sites

### Requirement: RV64-NPKG-01
r[RV64-NPKG-01]

Verus-verified `noble-pcc-elf-core` and `#![no_std]` `noble-verify-core` MUST support `riscv64` (`EM_RISCV = 243`) `.npkg` v2 fat slices while preserving fail-closed rejection of misaligned code, cross-ISA substitution, and W+X segments.

#### Scenario: RV64-CASE-02 cross-ISA x86_64 bytes inside riscv64 slice rejected fail-closed

- GIVEN an `.npkg` v2 fat container declaring a `riscv64` slice whose ELF header carries `EM_X86_64` or non-4-byte-aligned code
- WHEN verified by `noble-verify-core` / `noble-witness-check`
- THEN admission fails closed with an explicit ISA/alignment error

### Requirement: RV64-PROOF-01
r[RV64-PROOF-01]

`Riscv64EncodingDiff.lean` and `Riscv64LowerRefinement.lean` MUST prove universal symbolic encode/decode roundtrip and byte-level lowering refinement for core `.nssa` kernels under triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`, `0` native axioms).

#### Scenario: RV64-CASE-03 RV64 crypto/hash kernel passes triple-kernel refinement and QEMU-riscv64 parity

- GIVEN compiled RV64 bytes for `fnv1a_hash_u8` and `blake3_g`
- WHEN checked by `Riscv64LowerRefinement.lean` and executed under QEMU-riscv64 across 5,000 test vectors
- THEN triple-kernel replay passes with `0` native axioms and 5,000/5,000 execution outputs match `.nssa` semantics
