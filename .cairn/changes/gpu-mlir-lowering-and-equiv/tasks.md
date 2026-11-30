## Phase 1: Specification & Architecture

- [x] [serial] Author `.cairn/changes/gpu-mlir-lowering-and-equiv/` (`proposal.md`, `design.md`, `tasks.md`, `specs/backend-experiments/spec.md`) defining `GPU-LOWER-01` and `GPU-EQUIV-01`. r[GPU-LOWER-01] r[GPU-EQUIV-01]

## Phase 2: Standalone Out-of-TCB Multi-Target Lowering

- [x] [serial] Implement standalone `tools/noble-gpu-lower/` (`#![forbid(unsafe_code)]`) lowering `ngraph-ir/0` to MLIR (`arith`/`scf`/`memref`), CUDA C++, HIP C++, Apple MLX (C++/Python), and UB-free C11 differential harnesses with reverse `Expr` parsers, `NGRAPH-ERR-01` FP32 certificates, and `noble-compiler-lab-case/v1` bundles. r[GPU-LOWER-01] r[GPU-EQUIV-01]

## Phase 3: End-to-End Equivalence Verification

- [x] [serial] Execute `verification/gpu-lower/run.mjs` (`GPU-LOWER-01`..`GPU-LOWER-06`) exercising live Lean 4.35 translation validation across all 4 targets, `cc -O0`/`-O2` 128-vector `compiler-lab` differential parity, `NGRAPH-ERR-01` controls, and 3-tier Gödel corpus admission. r[GPU-LOWER-01] r[GPU-EQUIV-01]
