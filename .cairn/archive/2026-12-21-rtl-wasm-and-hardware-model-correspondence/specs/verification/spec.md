# Symbolic LAP instruction encoding correspondence

## ADDED Requirements

### Requirement: HWCORR-LAP-01
r[HWCORR-LAP-01]

Every active instruction constructor in `crates/noble-isa-lap` (x86-64) and `crates/noble-lower/src/aarch64_typed.rs` (AArch64) MUST map 1-to-1 to a Lean 4.35 instruction constructor with a universally quantified symbolic encode/decode roundtrip proof (`∀ inst, ValidInst inst → decode (encode inst) = some inst`) verified under triple-kernel Lean 4.35 (`X86_64EncodingDiff.lean` / `Aarch64EncodingDiff.lean`), supplemented by external `llvm-mc 21.1.8` disassembly parity.

#### Scenario: HWCORR-CASE-03 unmapped Rust LAP constructor fails CI gate

- GIVEN an added `X86Inst` or `A64Inst` variant in Rust without a corresponding symbolically proved Lean constructor in `X86_64EncodingDiff.lean` / `Aarch64EncodingDiff.lean`
- WHEN `noble-ci-gates` runs the LAP constructor inventory audit
- THEN the check fails closed identifying the exact unproved instruction variant
