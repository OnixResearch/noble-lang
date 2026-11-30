## Why

Noble's `ngraph-ir/0` already provides typed acyclic numeric DAGs, verified `ngraph-cert/3` algebraic rewrites, and `NGRAPH-ERR-01` numerical error bounds (`specs/BACKEND-EXPERIMENTS.md`), while `OnixResearch/compiler-lab` provides repeatable 128-vector differential compiler testing, step-folded checksum parity, replay bundles, and failure reduction across native compilers. Lowering `ngraph-ir/0` to **MLIR**, **CUDA**, **HIP**, and **Apple MLX** unlocks hardware-native execution across DGX Spark GB10 (NVIDIA), AMD GPUs, CPU/LLVM, and Apple Silicon — provided that:

1. **All lowerings remain strictly out-of-TCB** (`tools/noble-gpu-lower/`), never expanding `noble-kernel`, `noble-contracts`, or `noble-cli`.
2. **Equivalence claims preserve strict epistemic boundaries**:
   - **Tier 0 (formal)**: Exact `ngraph-i64/0` lowerings receive machine-checked translation validation by parsing the *actually emitted* MLIR/CUDA/HIP/MLX expressions back into `Expr` and proving `source == lowered` in `egglog 3.0.0` + pinned Lean 4.35 (`[propext, Quot.sound]`). Finite acyclic `ngraph-f32/0` lowerings receive `NGRAPH-ERR-01` rounding-error certificates that fail closed on omitted `input_relation` or unsupported ops (`div`, `relu`, `fold`).
   - **Tier 1 (empirical via `compiler-lab`)**: 128-boundary-vector differential campaigns (`Noble reference == C11 -O0 == C11 -O2` + target replay bundles) detect miscompiles and feed `empirical.certified.*` via the SGM ledger without overclaiming universal compiler correctness.

## What Changes

- Define `GPU-LOWER-01` (out-of-TCB `ngraph-ir/0` lowering to MLIR, CUDA, HIP, and MLX with explicit 64-bit indexing and UB-free wrapping arithmetic) and `GPU-EQUIV-01` (two-tier equivalence: Tier 0 `egglog` + Lean 4.35 translation validation + `NGRAPH-ERR-01` error certificates, and Tier 1 `compiler-lab` 128-vector differential replay bundles) under `backend-experiments`. r[GPU-LOWER-01] r[GPU-EQUIV-01]
- Add standalone out-of-workspace `tools/noble-gpu-lower/` (`#![forbid(unsafe_code)]`) implementing MLIR (`arith`/`scf`/`memref`), CUDA C++, HIP C++, Apple MLX (C++ and Python), UB-free C11 differential harness emission, independent backend-to-`Expr` parsers, `NGRAPH-ERR-01` certificate checking, and `noble-compiler-lab-case/v1` bundle export.
- Add end-to-end verification suite `verification/gpu-lower/run.mjs` (`GPU-LOWER-01`..`GPU-LOWER-06`) exercising all 4 emitters, live Lean 4.35 translation validation, real `cc -O0`/`-O2` 128-vector differential parity + hostile miscompile detection, `NGRAPH-ERR-01` negative controls, and 3-tier Gödel corpus admission.

## Impact

Adds `.cairn/changes/gpu-mlir-lowering-and-equiv/`, standalone `tools/noble-gpu-lower/`, and `verification/gpu-lower/run.mjs` with zero TCB expansion and zero modifications to `noble-kernel`, `noble-contracts`, root `Cargo.lock`, `flake.lock`, or `policy/tool-selection.json`.
