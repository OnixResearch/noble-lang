## Phase 1: Typed `Rv64Inst` Emitter & Lowering Backend

- [ ] [serial] Implement `crates/noble-lower/src/rv64_typed.rs` and `crates/noble-lower/src/rv64_emit.rs` (`#![forbid(unsafe_code)]`, 0 raw byte sites) with `llvm-mc 21.1.8 --triple=riscv64` differential tests and `lap-constructor-audit` coverage. r[RV64-EMIT-01]

## Phase 2: Verus `EM_RISCV` & `.npkg` v2 Fat-Slice Support

- [x] [serial] Extend `crates/noble-pcc-elf-core/src/{elf64_loader,npkg_header_core}.rs` and `crates/noble-verify-core/src/npkg_core.rs` with Verus-verified `TargetIsa::Riscv64` (`EM_RISCV = 243`, 4-byte code alignment), pin obligations in `cargo xtask verify-verus`, and verify `check-zero-posix` (`7/7`). r[RV64-NPKG-01]

## Phase 3: Triple-Kernel Lean Refinement & Parity Gate

- [ ] [serial] Author `verification/gpu-lower/proofs/Riscv64EncodingDiff.lean` and `Riscv64LowerRefinement.lean`, pass triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`, `0` native axioms), wire into `flake.nix` + `ACTIVE_CORE_PROOF_FILES`, and verify 5,000-vector execution parity. r[RV64-PROOF-01]
