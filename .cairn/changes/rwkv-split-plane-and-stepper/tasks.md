## Phase 1: Specification & Architecture

- [x] [serial] Author `.cairn/changes/rwkv-split-plane-and-stepper/` (`proposal.md`, `design.md`, `tasks.md`, `specs/backend-experiments/spec.md`) defining `STP-MASK-01`, `CORP-GODEL-01`, and `RWKV-PLANE-01`. r[STP-MASK-01] r[CORP-GODEL-01] r[RWKV-PLANE-01]

## Phase 2: Standalone Stepper, Gödel Corpus & RWKV Split-Plane Implementation

- [x] [serial] Implement standalone `tools/noble-stepper/` (`PrefixStepper`, `BatchStepper` `B = 2,048`, `StatelessEvalPool`, `TensorDesc`, linear `CudaHandle` verifier, bounded total `Scan`, `24L -> 26L` zero-drift surgery, `reflect` recipe emission), extend `tools/noble-codebase/` (Spec §12 `noble-recipe-bin/v1`, live `TcbManifest`, `L14`-safe `#t`/`#eq` upgrades, 3-Tier Gödel Corpus + append-only SGM ledger), extend `tools/egglog-worker/` (`babble-extract`), and author `fixtures/rwkv7/*.noble-contract`. r[STP-MASK-01] r[CORP-GODEL-01] r[RWKV-PLANE-01]

## Phase 3: End-to-End Verification & Workspace Gates

- [x] [serial] Execute `verification/rsi-bridge/run.mjs` (`RSI-BRIDGE-01`..`RSI-BRIDGE-08`) and verify all workspace Nix checks. r[STP-MASK-01] r[CORP-GODEL-01] r[RWKV-PLANE-01]
