## Phase 1: Typed `Rv64Inst` Emitter & Lowering Backend

- [x] [serial] Implement `crates/noble-lower/src/shared_ra/kits/riscv64.rs` (34-constructor zero-`Raw` typed `Rv64Inst` emitter + full LP64 RV64IM lowering with bounded loops, spills, callee-saved `s0..s11`/`ra`, 16-byte `sp` alignment, linked `call_sw`, and `locations/v2`; `#![forbid(unsafe_code)]`, 0 raw byte sites, 0 `#[allow]`) with `crates/noble-lower/tests/riscv64_lower_npkg_tests.rs` (`llvm-mc 21.1.8 --triple=riscv64 -mattr=+m` differential oracle across all 34 constructors + 68 corpus kernels + `lap-constructor-audit` 0 violations). r[RV64-EMIT-01]

## Phase 2: Verus `EM_RISCV` & `.npkg` v2 Fat-Slice Support

- [x] [serial] Extend `crates/noble-pcc-elf-core/src/{elf64_loader,npkg_header_core}.rs` and `crates/noble-verify-core/src/npkg_core.rs` with Verus-verified `TargetIsa::Riscv64` (`EM_RISCV = 243`, 4-byte code alignment), pin obligations in `cargo xtask verify-verus`, and verify `check-zero-posix` (`7/7`). r[RV64-NPKG-01]

## Phase 3: Triple-Kernel Lean Refinement & Parity Gate

- [x] [serial] Author `verification/gpu-lower/proofs/Riscv64EncodingDiff.lean` and `Riscv64LowerRefinement.lean`, pass triple-kernel Lean 4.35 (`nanoda_bin` strict 8 MiB stack, `con-ron --verified --jobs=1`, `leanchecker-paranoid --fresh`, `0` native axioms, `lean-core-uniqueness` 0 violations), and verify `>= 5,000`-vector (5,700+ leaf + 500 linked `call_sw`) execution parity against `.nssa` reference interpreter (`flake.nix` + `ACTIVE_CORE_PROOF_FILES` wiring deferred to coordinator/Q13 per disjoint file fence). r[RV64-PROOF-01]
