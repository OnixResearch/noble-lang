# Design: Optimizer Cost/Size/Stack/CT Monotonicity & Callee-Tightening Composition Monotonicity

## 1. Grounded Baseline (`f25efe39`, 2026-12-17)

- `verification/gpu-lower/proofs/NobleRewriteTrace{Sem,Ext}.lean`: 29 proved rewrite rules for semantic equivalence over x86-64/AVX2/AVX-512/AArch64; no formal byte-length, stack-depth, or CT-leakage monotonicity theorems across rule application.
- `crates/noble-isa-lap/src/rewrite_opt.rs`: computes `bytes_saved()` / `insts_saved()` and runs `verify_ct_no_secret_branch_or_addr` dynamically, without a proved monotonicity law.
- `verification/gpu-lower/proofs/NobleNativeRefineExt2.lean` & `X86_64StoreWorldSem.lean`: prove closed-form `validateBound_run` and `CalleeRegionContract` (`peakStackFn`, `stepBoundFn`), without a general theorem lifting callee tightening directly to caller inclusive bounds.

## 2. Formal Proofs

### 2.1 `NobleRewriteMonotone.lean` (Triple-Kernel Lean 4.35)
For all 29 rewrite rules `r` in `NobleRewriteTraceSem` + `NobleRewriteTraceExt` (x86-64 and AArch64):
1. **Step-count monotonicity (`rule_steps_non_increasing`):** `execSteps (applyRule r P) <= execSteps P`.
2. **Encoded byte-length monotonicity (`rule_encoded_bytes_non_increasing`):** Using exact `encode` from `NobleLapSymbolicRoundtrip.lean`, `(encodeProg (applyRule r P)).length <= (encodeProg P).length` (guaranteeing a 4 KiB W^X page-fitting kernel never overflows a page after optimization).
3. **Peak-stack monotonicity (`rule_peak_stack_non_increasing`):** `peakStack (applyRule r P) <= peakStack P`.
4. **CT-leakage monotonicity (`rule_ct_leakage_monotone`):** Under a secret-taint partition `(pubRegs, secRegs)`, if `P` has public-only branch/address/divisor leakage (`CtSafe P`), then `CtSafe (applyRule r P)` holds—and by induction over any finite rewrite trace `applyExtRewritePass`, all four monotonicity inequalities hold across multi-pass optimization!
5. **Negative controls:** Constructively refute an unsafe "strength reduction" rule that introduces a secret-dependent branch or expands a 3-byte instruction to a 7-byte EVEX instruction.

### 2.2 `NobleCalleeBoundMonotone.lean` (Triple-Kernel Lean 4.35)
1. **Input-measure monotonicity (`linearInsnBound_monotone`):** For any `LinearInsnBound (A, B)` with `A >= 0`, `S1 <= S2 -> A * S1 + B <= A * S2 + B` (and generalized to polynomial/nested `fragmentBound` expressions).
2. **Callee-tightening composition monotonicity (`caller_admitted_under_tighter_callee`):**
   - Given a verified caller `C` invoking callee contract `K_old` (`peakStackFn_old`, `stepBoundFn_old`) and an upgraded verified callee `K_new` with identical functional postcondition/ABI and pointwise `peakStackFn_new <= peakStackFn_old` and `stepBoundFn_new <= stepBoundFn_old`:
   - Prove that `C` linked against `K_new` (e.g., via `StoreLinkedBaseSem` `ArtifactBaseTable` zero-rebuild hot-swap) remains sound AND satisfies `inclusivePeakStack(C, K_new) <= inclusivePeakStack(C, K_old)` and `inclusiveSteps(C, K_new) <= inclusiveSteps(C, K_old)` without re-running `validate` on `C`!
