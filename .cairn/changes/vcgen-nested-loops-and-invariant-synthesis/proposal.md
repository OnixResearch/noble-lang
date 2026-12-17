## Why

Wave 2 wired `#![no_std]` bounded-loop `@pre`/`@post`/`@inv`/`@decreases` 4-obligation VCGen (`vcgen_refine_pipeline/loop_vcgen.rs`) for single-loop StoreWorld kernels like `noble_mem_zero`. However, real-world systems kernels (cryptographic block/round loops, multi-pass parsers, 2D dynamic programming such as Levenshtein) require **nested loops, richer bitwise/slice/buffer-aliasing invariants, and untrusted invariant-hint synthesis** so authors do not have to write thousands of lines of bespoke Lean source proofs per kernel.

## What Changes

- Extend `NobleNssaVcGen.lean` and `crates/noble-verify-core/src/vcgen_refine_pipeline/loop_vcgen.rs` to support nested bounded loops (lexicographic `(outer, inner)` termination measures), bitwise/modular scalar invariants, and disjoint slice/buffer-aliasing predicates (`@disjoint`, `@slice_eq`, `@writes_only_range`). r[VCGN2-NESTED-01]
- Add an untrusted invariant-hint synthesizer in `crates/noble-lower/` (outside TCB) that proposes candidate `@inv` / `@decreases` annotations for unannotated `.nssa` loops, while consumer-owned `vcgen_refine_pipeline` + `NoStdLeanKernel` independently check and discharge every proposed obligation fail-closed (zero trust in synthesized hints). r[VCGN2-SYNTH-01]
- Demonstrate zero-bespoke-Lean `spec_verified` VCGen closure on at least 3 multi-loop / non-trivial corpus kernels (including a 2D DP or block-cipher/parser loop), preserving `< 5 ms` `NLD1` replay and strict 8 MiB `nanoda_bin` stack bounds. r[VCGN2-CORPUS-01]

## Impact

Dramatically shrinks the human proof-engineering bottleneck on complex `.nssa` kernels, moving Noble from hand-written per-algorithm Lean proofs toward automated proof-carrying systems programming.
