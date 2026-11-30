## Phase 1: Specification & Architecture

- [x] [serial] Author `.cairn/changes/gpu-mlir-lowering-and-equiv/` (`proposal.md`, `design.md`, `tasks.md`, `specs/backend-experiments/spec.md`) defining `GPU-LOWER-01` and `GPU-EQUIV-01`. r[GPU-LOWER-01] r[GPU-EQUIV-01]

## Phase 2: Standalone Out-of-TCB Multi-Target Lowering

- [x] [serial] Implement standalone `tools/noble-gpu-lower/` (`#![forbid(unsafe_code)]`) lowering `ngraph-ir/0` to MLIR (`arith`/`scf`/`memref`), CUDA C++, HIP C++, Apple MLX (C++/Python), and UB-free C11 differential harnesses with reverse `Expr` parsers, `NGRAPH-ERR-01` FP32 certificates, and `noble-compiler-lab-case/v1` bundles. r[GPU-LOWER-01] r[GPU-EQUIV-01]

## Phase 3: End-to-End Equivalence Verification

- [x] [serial] Execute `verification/gpu-lower/run.mjs` (`GPU-LOWER-01`..`GPU-LOWER-06`) exercising live Lean 4.35 translation validation across all 4 targets, `cc -O0`/`-O2` 128-vector `compiler-lab` differential parity, `NGRAPH-ERR-01` controls, and 3-tier Gödel corpus admission. r[GPU-LOWER-01] r[GPU-EQUIV-01]
- [x] [serial] Execute `verification/gpu-lower/hardware.mjs` (`GPU-HW-01`..`GPU-HW-05`) exercising real `mlir-opt` -> `mlir-translate` -> `llc` x86_64/NVPTX/AMDGPU lowering, live NVIDIA GB10 GPU execution on `spark-e442` via `libcuda.so`, and real `compiler-lab validate llvm-pair` + pinned Alive2 v21.0 (`alive-tv`) equivalence & refutation. r[GPU-LOWER-01] r[GPU-EQUIV-01]
- [x] [serial] Extend `tools/noble-gpu-lower/`, `tools/noble-codebase/` (`gpu_cache.rs`), and `verification/gpu-lower/hardware.mjs` (`GPU-HW-06`..`GPU-HW-09`) verifying live FP32 `NGRAPH-ERR-01` hardware bounds on NVIDIA GB10 + Apple M4 Metal (`MLX 0.32.2`) + AMDGPU `gfx90a` ISA, 6-way 512-vector `i64` parity on Apple M4 Metal, MLIR `--canonicalize --cse` + LLVM `opt -O3` loop unrolling & SLP `<2 x i64>` SIMD vectorization proved sound by pinned Alive2 v21.0, and content-addressed `redb` <-> `AspenSnapshot` <-> `sqlite` certified GPU artifact caching with byte-exact PTX replay. r[GPU-LOWER-01] r[GPU-EQUIV-01]
- [x] [serial] Extend `tools/noble-gpu-lower/src/lower_mlx.rs` and `verification/gpu-lower/hardware.mjs` (`GPU-HW-10`) verifying native `clang++ -std=c++20` + `libmlx.dylib` C++ execution, custom fused `mx.fast.metal_kernel` Metal Shading Language (MSL) kernels with Tier 0 Lean 4.35 `[propext]` proof, and `mx.compile` JIT fusion on live Apple M4 (`cproof-brittonr`) across both `i64` and `f32`. r[GPU-LOWER-01] r[GPU-EQUIV-01]
- [x] [serial] Add bounded-`Scan` RWKV-7 WKV7 recurrence lowering (`lower_wkv7_scan.rs`), single-command `certify-kernel` CLI pipeline (`certify.rs`), and 4M-element multi-host throughput & parity benchmark (`verification/gpu-lower/bench.mjs`), verified end-to-end in `GPU-HW-11`..`GPU-HW-13` across x86_64, live NVIDIA GB10, AMDGPU `gfx90a`, and live Apple M4 Metal (`MLX 0.32.2`). r[GPU-LOWER-01] r[GPU-EQUIV-01]
