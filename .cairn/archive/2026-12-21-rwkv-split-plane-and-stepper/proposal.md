## Why

Sprint 7 and Sprint 8 `rsi-lab` results demonstrated 2,048 simultaneous live RWKV-7 agents on a single DGX Spark GB10 (Wave S2), monotone stacked RSI with hard-pinned `alpha_res = 0.0` + `24L -> 26L` Egglog sleep compounding (Wave Z11), and 100% static stack-effect pre-execution rejection of broken LLM outputs on Noble (Wave N1) — while exposing four P0/P1 blockers for live Noble synthesis and self-hosted RWKV control planes:

1. **Batch stack-effect prefix masking (`B = 2,048`) and stateless batch evaluation (`STP-MASK-01`)**: Pretrained LLMs score 0% zero-shot writing concatenative Noble without an incremental stack-effect prefix masker that masks illegal tokens (stack underflow, type mismatch, linear-resource `dup`/`drop`) before sampling, paired with a pooled stateless batch evaluator with zero persistent session arena leak.
2. **Frozen Spec §12 binary recipes, `TcbManifest` pinning, `L14`-safe `#t`/`#eq` namespace upgrades, 3-tier Gödel corpus + real SGM alpha-spending ledger, and `egglog` typed anti-unification (`CORP-GODEL-01`)**: RSI needs deterministic canonical binary recipes, cryptographic pinning of `noble-kernel`/`noble-contracts`/Lean/worker/host-leaf digests, `ReflectEscapes`-gated `#t`→`#eq` upgrades, strict separation between `core.proven.*` (Tier 0), `empirical.certified.*` (Tier 1 with append-only alpha-spending e-value ledger & frozen pre-eval Merkle snapshot checks), and `rsi.quarantine.*` (Tier 2), plus `babble`-style MDL library extraction over pure `Data` slices.
3. **Split-plane self-hosted RWKV control plane (`RWKV-PLANE-01`)**: Expressing RWKV-7 orchestration in Noble requires bounded total `Scan`/`Fold` over finite layers (`L = 24..26`), immutable typed `TensorDesc` bounds/alignment checks (statically catching Wave S2's `u32`/`i32` overflow at `B >= 683` while proving `I64` safety), move-only linear `CudaHandle` capability tokens (forbidding `dup`, silent drop, and ambient GPU dispatch), real `.noble-contract` proofs under `noble verify --proof-producer egglog`, and bit-exact `0` birth-drift `24L -> 26L` surgery with `reflect` self-inspection.

## What Changes

- Define `STP-MASK-01`, `CORP-GODEL-01`, and `RWKV-PLANE-01` under `backend-experiments`. r[STP-MASK-01] r[CORP-GODEL-01] r[RWKV-PLANE-01]
- Add standalone out-of-workspace `tools/noble-stepper/` (`#![forbid(unsafe_code)]`) implementing `PrefixStepper`, `BatchStepper` (`B = 2,048`), `StatelessEvalPool`, and `rwkv_plane` (`TensorDesc`, linear `CudaHandle` verifier, bounded total `Scan`, `24L -> 26L` zero-drift surgery, `reflect` recipe emission).
- Extend standalone `tools/noble-codebase/` with Spec §12 canonical binary recipes (`noble-recipe-bin/v1`), live workspace `TcbManifest` pinning, `!ReflectEscapes`-gated `#t`/`#eq` namespace upgrades, and the 3-Tier Gödel Corpus + append-only alpha-spending e-value SGM ledger persisted in both `redb` and `sqlite` + `AspenSnapshot`.
- Extend standalone `tools/egglog-worker/` with `mode: "babble-extract"` (`egglog 3.0.0` typed anti-unification / MDL library extraction over pure `Data` Noble programs).
- Add real RWKV-7 contracts under `fixtures/rwkv7/` (`state-offset-safe`, `zero-drift-24l-26l`, `telepathy-packet-bounds`) verified by `noble verify --proof-producer egglog` + pinned Lean 4.35, and end-to-end verification suite `verification/rsi-bridge/run.mjs` (`RSI-BRIDGE-01`..`RSI-BRIDGE-08`).

## Impact

Adds `.cairn/changes/rwkv-split-plane-and-stepper/`, standalone `tools/noble-stepper/`, extensions to standalone `tools/noble-codebase/` and `tools/egglog-worker/`, `fixtures/rwkv7/`, and `verification/rsi-bridge/run.mjs` with zero TCB expansion and zero modifications to `noble-kernel`, `noble-contracts`, root `Cargo.lock`, `flake.lock`, or `policy/tool-selection.json`.
