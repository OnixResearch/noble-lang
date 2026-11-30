# Batch stack-effect stepper, 3-tier Gödel corpus, and split-plane RWKV control plane

## ADDED Requirements

### Requirement: STP-MASK-01
r[STP-MASK-01]

Out-of-TCB decoding and batch evaluation tooling for RSI synthesis MUST provide an incremental stack-effect prefix masker capable of masking `B = 2,048` simultaneous agents and a pooled stateless batch evaluator with zero persistent arena leaks.

- **Sound prefix masking.** `PrefixStepper` and `BatchStepper` MUST mask stack underflow, type mismatches, undeclared effects, depth/step-cap violations, and `dup`/`drop` on non-`Data` `LinearResource` tokens BEFORE token sampling, and MUST unmask `<EOS>` only when the live stack matches `target_out`.
- **Stateless zero-leak batch evaluation.** `StatelessEvalPool` MUST evaluate candidate programs using exact wrapping two's-complement `I64` semantics matching `NobleContracts/Model.lean` and clear its bounded scratch stack between evaluations (`leaked_arenas == 0`).

#### Scenario: RSI-BRIDGE-01 batch 2048 prefix masking and stateless evaluation parity

- GIVEN `B = 2,048` concurrent agents, a linear `CudaHandle` stack state, and wrapping `I64` test vectors
- WHEN `noble-stepper` computes batch masks and executes candidate programs through `StatelessEvalPool`
- THEN invalid stack/linear tokens are masked before sampling, `<EOS>` is unmasked only on exact `target_out`, and `StatelessEvalPool` completes with `leaked_arenas == 0` and exact wrapping parity

### Requirement: CORP-GODEL-01
r[CORP-GODEL-01]

Out-of-TCB codebase storage and library extraction MUST support frozen canonical binary recipes (`noble-recipe-bin/v1`), live workspace `TcbManifest` pinning, `L14`-safe `#t`/`#eq` namespace upgrades, a 3-Tier Gödel Corpus with an append-only e-value SGM ledger persisted in both `redb` and `sqlite`, and `egglog` typed anti-unification (`babble-extract`).

- **Binary recipe & TCB integrity.** `noble-recipe-bin/v1` MUST verify its trailing BLAKE3 checksum fail-closed; `TcbManifest` MUST hash `noble-kernel` and `noble-contracts` sources plus Lean, worker, and host-leaf pins.
- **`L14` `#t`/`#eq` protection.** Upgrading a `#t` syntax pointer to `#eq` MUST fail closed whenever `reflect_escapes == true`.
- **3-Tier Gödel Corpus & SGM alpha accounting.** `core.proven.*` MUST refuse unverified or `sorry`-containing proofs; `empirical.certified.*` MUST verify `eval_snapshot_root == frozen_eval_root`, irreversibly spend `alpha_cost` on every promotion attempt (including failures), refuse exhausted alpha, and admit only when `safety_bounds_verified && e_value >= 1.0 / alpha_cost`; `rsi.quarantine.*` MUST graduate to Tier 0 only with a matching Lean proof.
- **Typed MDL library extraction.** `babble-extract` MUST saturate modulo stack/algebraic laws in `egglog 3.0.0`, reject effectful/trapping/non-`Data` programs, and emit closed typed `def` words that strictly reduce MDL `cost(L) + cost(D | L)`.

#### Scenario: RSI-BRIDGE-02 through RSI-BRIDGE-05 corpus, binary codec, L14, and babble verification

- GIVEN `redb` and `sqlite` codebase stores, a workspace `TcbManifest`, `reflect`-escaping vs pure definitions, Tier 0/1/2 promotion attempts, and a multi-program Noble corpus with unsafe controls
- WHEN binary codec, `#eq` upgrade, 3-tier corpus/SGM promotions, and `babble-extract` run
- THEN tampered binaries, `ReflectEscapes` `#eq` upgrades, forged Tier 0 proofs, lockbox-contaminated or alpha-exhausted Tier 1 attempts, and unsafe `babble` programs all fail closed while valid promotions persist across `redb`/`sqlite` snapshots and `babble-extract` reduces MDL

### Requirement: RWKV-PLANE-01
r[RWKV-PLANE-01]

Self-hosted RWKV control-plane tooling MUST enforce bounded total `Scan`/`Fold` execution over finite layers, immutable typed `TensorDesc` overflow and alignment verification, move-only linear `CudaHandle` capability discipline, real `.noble-contract` verification under pinned Lean 4.35, and exact zero birth-drift `24L -> 26L` surgery with `reflect` self-inspection.

- **Static state-offset & wire-bounds proofs.** `fixtures/rwkv7/*.noble-contract` MUST verify `state-offset-safe`, `zero-drift-24l-26l`, and `telepathy-packet-bounds` under `noble verify --proof-producer egglog` with `independent_recheck: true`.
- **TensorDesc & linear `CudaHandle` enforcement.** `TensorDesc::verify_bounds` MUST catch Wave S2 `B = 2,048` `u32`/`i32` overflow while proving `I64` layout safety; `verify_linear_cuda_plan` MUST refuse `DupHandle`, `AmbientDispatch`, use-after-move, and silent drop.
- **Zero-drift `24L -> 26L` surgery.** Grafting zero-residual (`alpha_res_q = 0`) layers onto a quantized `I64` recurrent micro-model MUST produce `max_abs_birth_drift == 0` and emit a `reflect`-inspectable recipe.

#### Scenario: RSI-BRIDGE-06 through RSI-BRIDGE-08 RWKV contracts, linearity, and zero-drift surgery

- GIVEN `fixtures/rwkv7/*.noble-contract`, Wave S2 `B = 2,048, L = 26` tensor descriptors, valid vs hostile `CudaHandle` plans, and a 24-layer quantized `I64` RWKV micro-model
- WHEN `noble verify --proof-producer egglog` and `noble-stepper` verify contracts, tensor layouts, linear plans, and `24L -> 26L` surgery
- THEN all 3 contracts prove with `independent_recheck: true`, `u32` overflow and linear/ambient GPU violations are rejected, and `24L -> 26L` surgery yields exact `0` birth drift with a canonical `reflect` recipe
