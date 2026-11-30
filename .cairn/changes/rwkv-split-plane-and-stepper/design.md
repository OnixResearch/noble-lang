# Design: Batch Stepper, 3-Tier Gödel Corpus, and Split-Plane RWKV Control Plane

## 1. Out-of-TCB Architecture & Non-Goals

Every component introduced by this change lives strictly outside `noble-kernel`, `noble-contracts`, and `noble-cli`:

- `tools/noble-stepper/`: Standalone `[workspace]` crate (`#![forbid(unsafe_code)]`) for `B = 2,048` batch stack-effect prefix masking, pooled stateless batch evaluation, and split-plane RWKV control-plane verification.
- `tools/noble-codebase/`: Standalone `[workspace]` crate extended with `recipe_bin.rs`, `tcb.rs`, and `tier_corpus.rs` persisted across both `redb` and `sqlite` via `meta_kv` + `AspenSnapshot`.
- `tools/egglog-worker/`: Standalone `[workspace]` crate extended with `babble.rs` (`mode: "babble-extract"`).
- `fixtures/rwkv7/*.noble-contract`: Real Noble contracts independently verified through `noble verify --proof-producer egglog` and pinned Lean 4.35.

None of these tools expand Noble's trusted kernel or add spans to `noble-cli`.

## 2. Batch Prefix Stepper & Stateless Evaluator (`STP-MASK-01`)

`PrefixStepper` maintains a bottom-first `Vec<StackTy>` (`I64`, `Bool`, `Pair`, `List`, `Quotation`, `LinearResource`) plus declared `CustomWord` arrows and exact `target_out`. At each autoregressive decode step:
- `can_accept` rejects stack underflow, type mismatches, depth/step overflow, undeclared effects, and `dup`/`drop` on non-`Data` `LinearResource` tokens.
- `<EOS>` is unmasked ONLY when `stack == target_out` (preventing unconsumed linear handles).
- `BatchStepper` computes packed 64-bit logit masks (`mask_batch_bits`) across `B = 2,048` agents in sub-millisecond latency.
- `StatelessEvalPool` reuses a single bounded scratch stack cleared before/after every execution (`leaked_arenas == 0`), matching `NobleContracts/Model.lean` wrapping `i64` semantics.

## 3. Binary Recipes, TCB Pinning, `#t`/`#eq` Guard & 3-Tier Gödel Corpus (`CORP-GODEL-01`)

- **`noble-recipe-bin/v1`**: Magic `NRB1`, big-endian version `1`, explicit flag bits (`REFLECT_ESCAPES`, `IS_DATA_ONLY`), length-prefixed canonical fields, trailing 32-byte BLAKE3 checksum; strict fail-closed decoder.
- **`TcbManifest`**: Deterministic Merkle hash over `crates/noble-kernel/src/*.rs`, `crates/noble-contracts/src/*.rs`, Lean version, `egglog-worker` version, and host-leaf ABI manifest, bound into every corpus receipt.
- **`L14`-safe `#t`/`#eq` upgrades**: `upgrade_eq_pointer` refuses fail-closed whenever `reflect_escapes == true` or when the equivalence proof digest is missing.
- **3-Tier Gödel Corpus + SGM Ledger**:
  - `core.proven.*` (Tier 0): requires `independent_recheck == true`, valid `proof_blake3`, zero `sorry`/`admit`, and `TcbManifest`.
  - `empirical.certified.*` (Tier 1): persisted append-only SGM ledger (`total_alpha`, `spent_alpha`, `remaining_alpha`, `frozen_eval_root`). Refuses mismatched `eval_snapshot_root` (anti-contamination) and exhausted alpha; irreversibly spends `alpha_cost` on every attempt including failures; admits only when `safety_bounds_verified && e_value >= 1.0 / alpha_cost`.
  - `rsi.quarantine.*` (Tier 2): static-stack-checked staging namespace with explicit graduation to Tier 0 once proof-mined.
- **`egglog` `babble-extract`**: Saturates pure `Data` concatenative sequences via `egglog 3.0.0`, rejects effectful/trapping/non-`Data` programs, extracts only closed typed `I64` stack-arrow sub-sequences that strictly reduce MDL `cost(L) + cost(D | L)`.

## 4. Split-Plane RWKV Control Plane (`RWKV-PLANE-01`)

- **`TensorDesc`**: Immutable descriptor `(dtype, shape, strides, byte_offset, max_bytes, align_bytes)`. `verify_bounds(IndexWidth::U32)` statically catches Wave S2's `B = 2,048, L = 26` `i32`/`u32` byte-offset overflow (`3.49 GB > 2.14 GB`), while `verify_bounds(IndexWidth::I64)` proves safety and emits a layout BLAKE3 certificate.
- **Linear `CudaHandle`**: `verify_linear_cuda_plan` enforces single-use consumption across `AcquireHandle` -> `Dispatch` -> `ReleaseHandle`, refusing `DupHandle`, `AmbientDispatch`, use-after-move, and silent handle drop.
- **Bounded total `Scan` & `24L -> 26L` surgery**: Finite iteration over `layers` guarantees totality; grafting 2 identity layers (`alpha_res_q = 0`) achieves exact `0` birth drift on quantized `I64` micro-model probes and emits `reflect`-inspectable recipes.
