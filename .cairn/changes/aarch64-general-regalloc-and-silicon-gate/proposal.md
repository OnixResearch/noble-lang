## Why

Today, x86-64 is the only backend with a general-purpose `.nssa` register allocator, `locations/v2` report emitter, automated `NobleNativeRefine` validator, and live `PROT_NONE` silicon fuzzing CI. AArch64 currently supports only hand-selected typed crypto/parser emitters, leaving arbitrary `.nssa` kernels unable to compile and certify natively to ARM64.

## What Changes

- Build a general-purpose `.nssa -> AArch64` AAPCS64 register allocator, spill-frame emitter, and `locations/v2` report generator in `crates/noble-lower/` (`#![forbid(unsafe_code)]`, 0 raw byte sites, full `X19..X28`/`FP`/`LR` callee-saved accounting). r[A64GEN-REGALLOC-01]
- Extend `NobleNativeRefine` / `Aarch64LowerRefinement.lean` so arbitrary bounded-loop and linked `call_sw` `.nssa` kernels validate against AAPCS64 machine bytes with closed-form `InclusiveNativeInstructions` bounds under triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`, `0` native axioms). r[A64GEN-REFINE-01]
- Add a live ARM64 execution & `PROT_NONE` poisoned-stack parity gate (on real ARM64 hardware or pinned deterministic QEMU-aarch64 + `llvm-mc 21.1.8` disassembly differential) enforcing `>= 5,000` calls with `0` mismatches, `0` SIGSEGV, and `0` AAPCS64 callee-saved clobbers. r[A64GEN-SILICON-01]

## Impact

Elevates AArch64 from hand-selected crypto/parser slices to a first-class general-purpose verified target on par with x86-64 across the `.nssa` corpus.
