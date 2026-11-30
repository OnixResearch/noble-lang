# Out-of-TCB MLIR, CUDA, HIP, and MLX lowering with two-tier equivalence

## ADDED Requirements

### Requirement: GPU-LOWER-01
r[GPU-LOWER-01]

Out-of-TCB lowering from Noble `ngraph-ir/0` to MLIR, CUDA, HIP, and Apple MLX MUST operate strictly outside `noble-kernel`, `noble-contracts`, and `noble-cli`, preserve exact 64-bit wrapping semantics without undefined behavior, use explicit 64-bit/index batch addressing, and pin every emitted artifact with a deterministic BLAKE3 digest.

- **Canonical multi-target emission.** `tools/noble-gpu-lower` MUST emit valid canonical MLIR (`arith` + `scf` + `memref`), CUDA C++ (`int64_t` indexing + `uint64_t` wrapping helpers), HIP C++, Apple MLX (C++ and Python), and a standalone UB-free C11 differential harness from the same validated `ngraph-ir/0` SSA graph.
- **Zero TCB expansion.** Lowering code MUST NOT modify `noble-kernel`, `noble-contracts`, root `Cargo.lock`, or `policy/tool-selection.json`.

#### Scenario: GPU-LOWER-01 multi-target Wave S2 kernel emission

- GIVEN a verified `ngraph-i64/0` Wave S2 state-offset graph `(layer + b * 26) * 65536`
- WHEN `noble-gpu-lower` emits MLIR, CUDA, HIP, MLX (C++/Python), and C11 differential artifacts
- THEN all four target representations preserve explicit 64-bit indexing and produce deterministic BLAKE3 digests

### Requirement: GPU-EQUIV-01
r[GPU-EQUIV-01]

Equivalence evidence for lowered GPU/MLIR artifacts MUST preserve strict separation between Tier 0 formal proofs/error-bound certificates and Tier 1 `compiler-lab` empirical differential testing.

- **Tier 0 `I64` translation validation.** Emitted MLIR, CUDA, HIP, and MLX `I64` expressions MUST be independently parsed back into symbolic `Expr`s and proved equal to the source (or pre-optimized) `ngraph-i64/0` graph via `noble-egglog-worker` and pinned Lean 4.35 under strict axioms `[propext, Quot.sound]`.
- **Tier 0 `NGRAPH-ERR-01` `F32` error certificates.** Floating-point `ngraph-f32/0` certification MUST require an explicit `input_relation` (`exact-dyadic` or `bounded-input-error`) and MUST fail closed on omitted `input_relation`, `f32.div`, piecewise `f32.relu`, ordered affine folds, or potential overflow.
- **Tier 1 `compiler-lab` differential campaigns.** `noble-gpu-lower` MUST export deterministic 128-boundary-vector `noble-compiler-lab-case/v1` replay bundles with step-folded 64-bit checksums, verify exact parity across `Noble reference`, `C11 -O0`, and `C11 -O2`, and fail closed on injected miscompiles without claiming universal compiler correctness from finite testing.

#### Scenario: GPU-LOWER-02 through GPU-LOWER-06 formal translation validation, compiler-lab differential parity, and NGRAPH-ERR-01 controls

- GIVEN `ngraph-i64/0` (original and `ngraph-cert/3`-optimized) and `ngraph-f32/0` graphs plus hostile miscompile and unsupported-op controls
- WHEN Lean 4.35 translation validation, `cc -O0`/`-O2` 128-vector differential execution, and `NGRAPH-ERR-01` certification run
- THEN Lean 4.35 proves all 4 target `I64` lowerings under `[propext, Quot.sound]`, `cc -O0`/`-O2` match Noble's reference checksum on 128/128 vectors while catching an injected bug, and `NGRAPH-ERR-01` certifies valid acyclic add/mul graphs while refusing omitted `input_relation` and unsupported ops
