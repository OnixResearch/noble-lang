## Architecture & Trust Boundaries

1. **Untrusted AArch64 Regalloc + Typed Emitter:** `crates/noble-lower/src/aarch64_regalloc.rs` reuses the existing typed `A64Inst` emitter (100% covered by `lap-constructor-audit`), emitting AAPCS64 prologue/epilogue (`stp x29, x30`, `x19..x28`), spill slots, and `locations/v2` metadata.
2. **Trusted Lean AAPCS64 Validator:** `verification/gpu-lower/proofs/Aarch64NativeRefine.lean` mirrors `NobleNativeRefineExt2` over `Aarch64PureSem` / `Aarch64LowerRefinement`, checking prologue/epilogue, callee-saved preservation, read-only region immutability, concrete `peakStackFn`, and closed-form instruction bounds.
3. **Hardware/Emulation Parity Disclosure:** Live ARM64 silicon `PROT_NONE` fuzzing runs when on an `aarch64` host; on `x86_64` hosts, QEMU-aarch64 user-mode + `llvm-mc 21.1.8` parity runs and is explicitly typed as `emulated_aarch64_parity` (never conflated with bare ARM64 silicon).
