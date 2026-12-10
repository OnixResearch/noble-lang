# `noble-compiler-lab-bench` — Wave 14 Repeatable Multi-Compiler Benchmark Suite

> **Trust Boundary Disclosure:** This crate and C99 harness live strictly outside Noble's Trusted Computing Base (`crates/noble-pcc`, `crates/noble-pcc-core`, `crates/noble-witness-check`, `crates/noble-ssa`, and `verification/`). They never emit Lean PCC `ReleaseReceipt`s or `status: "verified"` claims.

## Architecture

Orchestrated end-to-end as a typed Lattice Nickel DAG ([`workflows/noble-compiler-lab-bench.ncl`](../../workflows/noble-compiler-lab-bench.ncl)):

1. **Arm A (`run-compiler-lab-nssa`) — `OnixResearch/compiler-lab` Differential Verification, Cranelift Cost/JIT Timing & Repeatable Compiler Benchmarks:**
   - Runs `compiler-lab noble-ssa-diff --regalloc-checker --strict-all-pass --jit-bench-samples 10` over [`nssa0_corpus.jsonl`](nssa0_corpus.jsonl) (7 scalar `noble-ssa/0` cryptographic and SPSC building-block baseline/candidate pairs exercising `const` bindings and unsigned comparisons `i64.{ult,ule,uge,ne}`) to collect 4-way Cranelift differential verification (`0` discrepancies), `I_x86` (`machine_inst_count_opt`), code size bytes, `machine_inst_ratio`, `composite_cost_reduction_ratio`, and wall-clock Cranelift JIT batch timings (`jit_timing.ns_per_iter_median`).
   - Verifies fail-closed negative control via `compiler-lab noble-ssa-score --inject-fault-control` (`NEURAL_FUZZ_DISCREPANCY` / `E_SSA_FUZZ_DISCREPANCY`).
   - Records honest StoreWorld `.nssa` compatibility probes (`kernels/crypto/chacha20_block.nssa`, `tools/noble-smp-spsc-bench/smp_tso_spsc_handoff.nssa`).
   - Runs unified multi-lane `compiler-lab benchmark --lane clif,c --clif-profile ordinary,checked --c-native` with explicit warm-cache boundaries and retained raw per-sample latency distributions across `clif-*`, `clif-checked-*`, `c-O0`, `c-O2`, and `c-O3-native`.

2. **Arm B (`run-zen5-crypto-so`) — Live AMD Zen 5 `libnoble_crypto.so` vs `clang -O2` & `clang -O3 -march=native`:**
   - Compiles apples-to-apples C99 reference implementations ([`ref_crypto_kernels.c`](ref_crypto_kernels.c)) into two standalone shared objects (`libref_crypto_o2.so` and `libref_crypto_o3_native.so` with `NIX_ENFORCE_NO_NATIVE=0`) under `-std=c99 -Wall -Wextra -Werror`.
   - Benchmarks 9 rows across the 7 verbatim Lean-proved kernels from `libnoble_crypto.so`: `noble_chacha20_block`, `noble_poly1305_mac`, `noble_keccak_f1600`, `noble_mlkem1024_ntt` (self-contained `op=1`), `noble_mlkem1024_ntt_cached` (`op=10` once + `op=11` timed), `noble_mldsa87_ntt` (self-contained `op=1`), `noble_mldsa87_ntt_cached` (`op=10` once + `op=11` timed), `noble_sha3_sponge_absorb_pad`, and `noble_rfc8439_ct_verify` via identical System V AMD64 `dlopen` function pointers.
   - Enforces **bit-for-bit output equivalence** across 8 vectors per row (72 total) **before timing** (`0` mismatches; fails closed otherwise).
   - Pins execution to a single physical CPU core (`sched_setaffinity`), warms caches explicitly, and interleaves `>= 30` (default `40`) timed batches round-robin across all 3 implementations (`CLOCK_MONOTONIC_RAW`) to eliminate boost/thermal drift bias.
   - Retains every raw sample plus `min_ns`, `median_ns`, `p95_ns`, `p99_ns`, `max_ns`, `mean_ns`, `throughput_mops`, `throughput_mib_per_s`, `ratio_vs_clang_o2`, `ratio_vs_clang_o3_native`, ELF64 `.dynsym` `code_bytes`, exact proved `stack_bound_bytes`, and `unverified_rx_bytes = 0`.

## Running via Lattice

```bash
nickel typecheck workflows/noble-compiler-lab-bench.ncl
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-compiler-lab-bench.ncl
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-compiler-lab-bench
NOBLE_BENCH_COMPILER_LAB_BIN=/path/to/compiler-lab \
  NOBLE_CLANG_BIN=/path/to/clang \
  NOBLE_BUN_BIN=/path/to/bun \
  lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" \
    run noble-compiler-lab-bench --allow-local-effects --output json
```
