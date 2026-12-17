## Why

Today, Noble proves internal instruction encode/decode roundtrip (`NobleLapSymbolicRoundtrip.lean`) and abstract instruction-derived constant-time trace independence (`NobleCtCompositionClosed.lean`), but **fidelity of Noble's Lean ISA models (`X86_64RegAllocSem`, `Aarch64PureSem`, `Riscv64InOrderSem`) to authoritative ISA specifications** is checked only by `llvm-mc 21.1.8` disassembly diffs and `>= 5,000` Zen 5 `PROT_NONE` fuzz runs. Similarly, physical microarchitectural side channels (cache-line alignment, branch-predictor state, variable-latency instructions) sit outside the abstract CT trace model.

## What Changes

- Import pinned, machine-extracted official ISA semantics subsets (starting with official **RISC-V Sail** Lean extraction and **ARM ASL** / formal x86-64 instruction semantics) and prove mechanized step-correspondence theorems (`SailToNobleRiscv_step_eq`, `AslToNobleA64_step_eq`, `RefToNobleX86_step_eq`) in pure Lean 4.35 (`0` native axioms, triple-kernel verified) for 100% of Noble's emitted instruction subsets. r[ISACORR-SAIL-01]
- Upgrade `NobleLeakageContract.lean` and `NobleCtCompositionClosed.lean` with a parameterized **microarchitectural observer model** (`MicroArchObserver`: cache-line address projection, branch-target predictor trace, variable-latency instruction denylist for `div`/`idiv`/`mul` where applicable) proving that secret-handling crypto kernels emit identical cache-line and control-flow observations for all secret inputs. r[ISACORR-CT-01]
- Explicitly bind ISA correspondence receipts and microarchitectural observer assumptions into `ReleaseReceipt` / `ResidualAssumption` so consumers see exactly which ISA instructions are Sail/ASL-correspondent vs hardware-tested only. r[ISACORR-RECEIPT-01]

## Impact

Replaces "hand-written Lean ISA model checked by `llvm-mc` and fuzzing" with mechanized correspondence to authoritative Sail/ASL ISA specifications and elevates constant-time proofs to explicit cache/branch microarchitectural observer models.
