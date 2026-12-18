# Byte Levenshtein: benchmark and native proofs

This note covers the byte-Levenshtein development benchmark (Linux x86-64) and the Lean proofs about its algorithms and its machine-code images. None of the results below is a `noble-pcc` admission receipt. For how they relate to release evidence, see the [proof-claims audit](vault/37-proof-claims-and-release-evidence.adoc).

## Kernels and host API

Use `noble_distance` or `noble_distances` from [`levenshtein.h`](../kernels/search/levenshtein.h) with the [bit-parallel kernel](../kernels/search/levenshtein.nssa) or [rolling-row scalar kernel](../kernels/search/levenshtein_scalar.nssa). The host accepts byte spans into a shared buffer, normalizes the shorter span first, and emits all `i < j` pairs in index order. Limit: 1,073,741,823 bytes per span. These kernels are not release-certified.

## Running the benchmark

The benchmark runs as a `lattice` workflow:

```sh
# After building noble-lower. Run from the repository root with Bun and Clang on PATH.
lattice import workflows/noble-levenshtein.ncl
lattice authority inspect noble-levenshtein
lattice run noble-levenshtein --allow-local-effects --env PATH="$PATH" \
  --env NOBLE_REPO_ROOT="$PWD" --env NOBLE_LOWER_BIN="$PWD/target/release/noble-lower" \
  --env NOBLE_LEV_OUT="$PWD/target/levenshtein-$$"
```

`NOBLE_LEV_OUT` must not already exist. Open `balls.html` in that directory for the animated comparison. The default is the 64-word batch (2,016 pairs, including allocation). The selector switches between ten local workloads and a separate transcription of [@t64_bv's timings](https://x.com/t64_bv/status/2131716689989702130). Local speeds are proportional to the reciprocal of median nanoseconds per pair. The C rows translate the paste; they are not binaries from the original language toolchain. The directory also contains four native libraries, compiler reports, raw samples and `report.json`.

## Algorithm proofs

The [scalar and Myers models](../verification/gpu-lower/proofs/NobleByteLevenshtein.lean) and two packed Wagner–Fischer models attain minimum edit cost for **all finite byte strings** and preserve ordered all-pairs output with the shorter input first. [Pipeline](../verification/gpu-lower/proofs/NoblePackedLevenshtein.lean) stores distances relative to the row index modulo four. [Blocks](../verification/gpu-lower/proofs/NobleBlocksLevenshtein.lean) stores consecutive differences plus one. Both proofs cover 64-column updates, carries between words and partial final words.

Replay the algorithms with `cargo xtask verify-pqc-ci --mode byte-levenshtein` using the pinned Lean 4.35 tools. All four models must agree on the [fixture](../verification/levenshtein/corpus.lean) compiled into the [native benchmark](../verification/levenshtein/bench.c).

## Blocks image

The [Blocks benchmark entry](../verification/levenshtein/blocks.nssa) is separate from the chart and release kernels. Compile it with `noble-lower compile-store-world-superopt --ssa verification/levenshtein/blocks.nssa --out-elf blocks.so --out-bin blocks.bin`. Its `noble_levenshtein_two` symbol uses `noble_lev_pair` with a fresh context per pair: two 64-bit byte offsets followed by `8 * (shorter_length + 1)` bytes of scratch.

For the exact Blocks image, [`valid_run`](../verification/gpu-lower/proofs/NobleBlocksComplete.lean) proves that **every call meeting the [ABI preconditions](../verification/gpu-lower/proofs/NobleBlocksMachine.lean)** reaches `RET` in the scalar x86-64 model within a derived fragment bound, restores the SysV callee-saved registers and returns the minimum edit cost in `RAX`. Checker acceptance is no longer a premise: `check_complete` proves that the checker accepts such a call and returns the same state as the plain machine. The bound counts decoded fragments, not cycles. This is not a proof of the compiler, host allocator or physical CPU, or a release certificate.

`--mode blocks-native` replays the embedded image. To also rebuild the benchmark and match all 3,660 bytes against the timed ELF's executable segment, run the [binding workflow](../workflows/noble-blocks-native.ncl) with Bash, Python 3 and the pinned tools available:

```sh
lattice import workflows/noble-blocks-native.ncl
lattice authority inspect noble-blocks-native
lattice run noble-blocks-native --allow-local-effects --env PATH="$PATH" \
  --env NOBLE_REPO_ROOT="$PWD" --env NOBLE_LOWER_BIN="$PWD/target/release/noble-lower" \
  --env NOBLE_BLOCKS_OUT="$(mktemp -d)/blocks"
```

## Myers image, superoptimized build

The superoptimized build of the [chart Myers kernel](../kernels/search/levenshtein.nssa) has the same kind of result for its exact 1,917-byte image. [`valid_run`](../verification/gpu-lower/proofs/NobleMyersComplete.lean) covers every call meeting the [ABI preconditions](../verification/gpu-lower/proofs/NobleNativeMachine.lean), including `2048 + 40 * m` scratch bytes after the two offsets: the plain machine returns within `fragmentBound`, restores the callee-saved registers and returns the minimum edit cost in `RAX`. The regalloc build has a theorem with the same conclusion, proved by translation validation, and the scalar kernel has its own native proof (both below).

An untrusted [generator](../verification/superopt/Generate.lean) writes the mechanical layer from the image bytes: the decoded fragments, one step equation per fragment and per-register and per-slot projections (3,675 lines). `--mode myers-native` regenerates both modules from the image and requires byte-identical output. Lean checks every generated equation, so a generator bug can stop the build but cannot weaken the theorem. The hand-written proof is 4,172 lines over 87 fragments (entry and exit paths, table setup, and one, two, and three or more pattern words), plus 765 lines of [Myers word lemmas](../verification/gpu-lower/proofs/NobleMyersModel.lean) shared with the regalloc proof. The reusable machine and memory laws add 734 lines. Excluding its image module, the Blocks proof used 13,238 hand-written lines for 3,660 bytes: 3.6 lines per image byte, against 2.6 here (3.0 with the shared laws). The kernels and proof structures differ, so this is one data point, not a controlled comparison.

As for Blocks, `--mode myers-native` checks the embedded image. The [binding workflow](../workflows/noble-myers-native.ncl) also rebuilds the kernel and matches all 1,917 bytes against the ELF's executable segment:

```sh
lattice import workflows/noble-myers-native.ncl
lattice authority inspect noble-myers-native
lattice run noble-myers-native --allow-local-effects --env PATH="$PATH" \
  --env NOBLE_REPO_ROOT="$PWD" --env NOBLE_LOWER_BIN="$PWD/target/release/noble-lower" \
  --env NOBLE_MYERS_OUT="$(mktemp -d)/myers"
```

## Myers image, regalloc build

The regalloc build of the same kernel (2,195 bytes, 613 instructions) has a [`valid_run`](../verification/gpu-lower/proofs/NobleRegMyersComplete.lean) with the same conclusion, with two differences: the bound comes from the source program rather than from the image (any fuel at or above `fragBound layout (myersSourceBound m n)` suffices, where `myersSourceBound` is a closed-form function of the two lengths, and `insnBound` bounds the instructions executed), and `restored` no longer pins the final program counter. It is proved by translation validation rather than by reasoning about the image, and it is stated over a [machine that takes the call contract as data](../verification/gpu-lower/proofs/NobleRegionMachine.lean): the caller's memory regions (base, size, writability, initial bytes) and the prologue's saved registers and frame size. Byte-levenshtein/v1 is one such [region call](../verification/gpu-lower/proofs/NobleByteLevRegions.lean): the header read-only, scratch writable and unwritten, the input read-only.

`compile-store-world-regalloc --out-locations` writes the parsed source program (schema `noble-store-world-locations/v2`), where each SSA slot is stored, which slots are live at every loop head, loop exit and the epilogue, and the saved registers and frame size. From that report the untrusted [generator](../verification/superopt/Generate.lean) writes `NobleRegMyersSource`: the layout, the source as a `NobleBoundedBreakSem` term and the locations as hints.

[`validate`](../verification/gpu-lower/proofs/NobleNativeRefine.lean) checks the prologue and epilogue against the layout by effect, then runs the source and the image side by side with the [symbolic executor](../verification/gpu-lower/proofs/NobleNativeSym.lean) and compares them at loop heads, loop exits and the epilogue; a wrong hint makes it return `false`. `validate_run` is proved once (3,443 lines in `NobleNativeRefine*`): if `validate` accepts and the source's own loads and stores stay inside the call's regions, every valid call returns the source's result with the frame restored. `validated` runs the bounded validator, `validateBound`, on this image by `decide +kernel`.

What remains is a proof about the source program, not the binary: 2,451 lines (`NobleRegMyersSrc*`, on the kernel-independent rules of `NobleNativeSrc`) show it returns the edit distance with every access in bounds, using the shared Myers lemmas. They mention no register, frame offset or instruction, so a different allocation of the same source needs only a new `validated`.

The superoptimized build's own location report carries the same source program, and `validate` accepts that image too once sums are normalized, so [`NobleSupMyersComplete`](../verification/gpu-lower/proofs/NobleSupMyersComplete.lean) gives the superoptimized image the same conclusion from the same source proof (with the same source-derived bound, beside the fragment-by-fragment proof above).

## Scalar kernel

The regalloc build of the [scalar kernel](../kernels/search/levenshtein_scalar.nssa) (415 bytes, 116 instructions) has its own [`valid_run`](../verification/gpu-lower/proofs/NobleScalarLevComplete.lean) over the same region machine. Every valid call returns the minimum edit cost in `RAX` for any fuel at or above the closed-form `scalarFragBound m n`, executes at most `scalarInsnBound m n` instructions, restores the frame and leaves the caller's read-only regions unchanged. `reject_run` covers out-of-range lengths (`n` above 1,073,741,823, or `m > n`): the image returns `-1` within three fragments and writes nothing to the heap.

## `literal_find`

The same validator, unchanged, accepts the regalloc build of [literal_find](../kernels/search/literal_find.nssa) (1,026 bytes, a 72-byte read-only needle region and a read-only haystack whose length arrives in `rcx`, five nested loops, a 96-byte frame). Its [`find_run`](../verification/gpu-lower/proofs/NobleLitFindComplete.lean) holds for every call with a 72-byte context and the haystack length in `rcx`: the image returns the source program's result with the frame restored. The source half, [`NobleLitFindSrc`](../verification/gpu-lower/proofs/NobleLitFindSrc.lean), shows every load stays inside the two regions, on the same `NobleNativeSrc` rules. [`find_run_first_match`](../verification/gpu-lower/proofs/NobleLitFindComplete.lean) adds what the source computes: `RAX` holds the value of the first-match specification `litFindAbiSpec` (the index of the first match, or a not-found or refusal code), and the read-only context and haystack are unchanged.

## Replaying the translation-validation proofs

`--mode regmyers-native` regenerates the three images' `Bytes` and `Source` modules byte-identically. The [binding workflow](../workflows/noble-regmyers-native.ncl) also matches each rebuilt executable segment and requires each fresh location report to equal the committed one:

```sh
lattice import workflows/noble-regmyers-native.ncl
lattice authority inspect noble-regmyers-native
lattice run noble-regmyers-native --allow-local-effects --env PATH="$PATH" \
  --env NOBLE_REPO_ROOT="$PWD" --env NOBLE_LOWER_BIN="$PWD/target/release/noble-lower" \
  --env NOBLE_REGMYERS_OUT="$(mktemp -d)/regmyers"
```

## Decoder coverage

The superopt decoder also reads 32-bit and 16-bit loads and stores, 32-bit register moves, `r12`-based operands and byte stores of `al`, `cl`, `dl` or `bl` without REX; the machine model reads and writes them at their width. Of the 64 kernels the superopt backend lowers, 41 decode completely (22 before). In the rest, the first unsupported instruction is `imul` with a 32-bit immediate (9), `rol` (8), 32-bit ALU (2), AVX2 (2) or `bswap` (2). Decoding is necessary for a native proof, not sufficient: the machine still assumes the Myers prologue (`rbx`, `r12`–`r15` and `rbp` pushed) and the Levenshtein call regions.
