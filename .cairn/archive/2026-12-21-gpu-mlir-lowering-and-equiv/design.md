# Design: Out-of-TCB MLIR / CUDA / HIP / MLX Lowering and Two-Tier Equivalence

## 1. Architecture & Trust Boundary

```
  ngraph-ir/0 (source or ngraph-cert/3 optimized)
         │
         ▼  [tools/noble-gpu-lower — OUT OF TCB, #![forbid(unsafe_code)]]
  ┌──────┴──────────────┬───────────────────┬──────────────────┐
  ▼                     ▼                   ▼                  ▼
MLIR (arith/scf)     CUDA C++ (i64)     HIP C++ (i64)     Apple MLX (C++/Py)
  │                     │                   │                  │
  └──────┬──────────────┴───────────────────┴──────────────────┘
         │  Independent reverse parsers (lift emitted text -> EggExpr)
         ▼
  Tier 0 Formal Equivalence:
    - I64: `noble-egglog-worker` (egg-p1) -> Lean 4.35 (`[propext, Quot.sound]`)
    - F32: `NGRAPH-ERR-01` error-bound cert (refuses omitted input_relation / div / relu / fold)
         │
         ▼
  Tier 1 Empirical Equivalence (`compiler-lab` bridge):
    - `noble-compiler-lab-case/v1` (128 boundary vectors + step-folded FNV-1a checksums)
    - UB-free C11 harness compiled & executed at `-O0` and `-O2`
    - Admitted into `empirical.certified.*` via SGM alpha-spending ledger
```

## 2. Backend Lowering Invariants (`GPU-LOWER-01`)

- **MLIR**: Emits pure scalar `func.func @<name>_scalar` (`arith.constant`, `arith.addi/subi/muli`, `arith.addf/subf/mulf`) plus a `memref<?xT>` + `scf.for` batch driver using `index` addressing (`mlir-arith-scf-memref/v1`), ready for `mlir-opt` lowering to LLVM, NVVM/PTX, or ROCDL.
- **CUDA & HIP**: Emit `#pragma STDC FP_CONTRACT OFF`, UB-free unsigned-wrapping 64-bit helpers (`noble_add_i64`/`noble_sub_i64`/`noble_mul_i64` matching `compiler-lab`'s C/C++ model), explicit `int64_t` global thread indexing (eliminating `u32`/`i32` state-offset truncation), and IEEE-754 non-contracted FP ops (`__fadd_rn`/`__fmul_rn` on CUDA).
- **MLX**: Emits both C++ (`mlx::core::array`, `mx::int64`/`mx::float32`) and Python (`mlx.core as mx`) lazy array-graph bindings.

## 3. Two-Tier Equivalence (`GPU-EQUIV-01`)

1. **Tier 0 Formal Translation Validation (`I64`)**: Independent parsers in `lower_mlir.rs`, `lower_cuda_hip.rs`, and `lower_mlx.rs` lift the emitted backend source back into `EggExpr` and emit `egg-p1` proof obligations checked by `noble-egglog-worker` + pinned Lean 4.35.
2. **Tier 0 `NGRAPH-ERR-01` Certificates (`F32`)**: Computes sound binary32 rounding bounds (`u = 2^-24`, `eta = 2^-150`) for finite acyclic `input`/`const`/`add`/`sub`/`mul` graphs; refuses omitted `input_relation`, `f32.div`, `f32.relu`, `f32.fold`, or potential overflow fail-closed.
3. **Tier 1 `compiler-lab` Differential Bridge**: Exports deterministic 128-boundary-vector cases with step-folded 64-bit checksums and live C11 `-O0`/`-O2` differential checking, detecting single-op injected miscompiles immediately.
