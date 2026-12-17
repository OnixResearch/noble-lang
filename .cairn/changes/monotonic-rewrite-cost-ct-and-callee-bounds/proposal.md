## Why

Noble proves semantic equivalence for its 29 LAP rewrite rules (`NobleRewriteTraceSem.lean`, `NobleRewriteTraceExt.lean`) and closed-form resource bounds for `StoreWorld` / `NobleNativeRefineExt2`, but three critical optimizer and resource-composition monotonicity laws remain unproved:

1. **Rewrite-pass cost, size, stack & CT-leakage monotonicity (`crates/noble-isa-lap/src/rewrite_opt.rs`, `NobleRewriteTraceExt.lean`):** Semantic equivalence alone does not prove that applying a rewrite pass is monotone non-increasing in: (a) modeled instruction/step count, (b) encoded machine-code byte length (critical for fixed 4 KiB W^X pages), (c) peak stack frame usage, and (d) constant-time leakage class (`leakage(opt(P)) <= leakage(P)`—an optimization must never turn a constant-time sequence into a secret-dependent branch, address, or division).
2. **Input-length monotonicity of derived resource bounds:** Closed-form `LinearInsnBound` (`A * S + B`) and `fragmentBound` expressions have not been proved monotone in input measure (`S_1 <= S_2 ==> bound(S_1) <= bound(S_2)`), which is required for sound worst-case capacity sizing over input ranges `[0, S_max]`.
3. **Callee-tightening composition monotonicity:** When a verified callee `f` is replaced by a faster/smaller `f'` satisfying `peakStackFn(f') <= peakStackFn(f)` and `stepBoundFn(f') <= stepBoundFn(f)` (for example, during zero-rebuild `.nsto` hot-swap or RSI optimization), we have not yet proved in `X86_64StoreWorldSem` / `NobleNativeRefineExt2` that every verified caller of `f` remains automatically admitted with a monotonically non-increasing inclusive resource bound without re-proving the caller.

## What Changes

- Author pure Lean 4.35 `verification/gpu-lower/proofs/NobleRewriteMonotone.lean` (triple-kernel verified) proving that every rule in `NobleRewriteTraceSem` and `NobleRewriteTraceExt` is **simultaneously semantic-preserving AND monotone non-increasing** in modeled step count, encoded byte length (using `NobleLapSymbolicRoundtrip`), peak stack depth, and instruction-derived CT leakage trace class (`leakage(opt(P)) <= leakage(P)`), plus a fail-closed Verus cost/CT gate wired into `crates/noble-isa-lap/src/rewrite_opt.rs`. r[MONOOPT-REWRITE-01]
- Prove **input-measure monotonicity** (`S_1 <= S_2 ==> bound(S_1) <= bound(S_2)`) and **callee-tightening composition monotonicity** (`caller_inclusive_bound_monotone_in_callee`) in pure Lean 4.35 (`NobleCalleeBoundMonotone.lean`, importing `X86_64StoreWorldSem` and `NobleNativeRefineExt2`), proving that tightening any verified callee's `peakStackFn` or `stepBoundFn` preserves caller soundness and monotonically tightens the caller's inclusive bound with zero caller re-proof. r[MONOOPT-CALLEE-01]

## Impact

Closes the gap between semantic-only optimization equivalence and full resource/CT-preserving proof-carrying optimization, enabling zero-reproof caller preservation whenever a verified callee gets faster or smaller.
