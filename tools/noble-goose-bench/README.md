# `noble-goose-bench` — Wave 15 Goose-Inspired Honest Flat-Data & `checkfree` Benchmark Suite

> **Trust Boundary Disclosure:** This standalone crate, C99 harness, `.nssa` benchmark kernels, and Lattice DAG live strictly outside Noble's Trusted Computing Base (`crates/noble-pcc`, `crates/noble-pcc-core`, `crates/noble-witness-check`, `crates/noble-ssa`, and `verification/`). They never emit Lean PCC `ReleaseReceipt`s or `status: "verified"` claims.

## Design Philosophy (Inspired by `aardappel/goose/bench/summary.html`)

1. **Measure Both Speed AND Exact Memory Footprint (Bytes):** Every workload reports exact latency distributions (`min`, `p50`, `p95`, `p99`, `max`, `mean`, plus every retained raw per-sample measurement) AND exact memory footprint (both logical struct/payload bytes AND glibc allocator-observed `malloc_usable_size + sizeof(size_t)` chunk bytes for heap baselines).
2. **Matching-Interface Comparisons & Zero Cherry-Picking:** Every comparison row is categorized honestly as `win` (`<= 0.95x`), `near_tie` (`(0.95x, 1.05x]`), or `loss` (`> 1.05x`), disclosing both wins (flat-data compactness, zero-copy `from_bytes`, `checkfree` bounds-check elimination) and honest losses (e.g., Noble regalloc vs Clang `-O3 -march=native` on identical flat layouts, or bounded `for` loop overhead in StoreWorld `.nssa` BST search).
3. **Strict Execution Discipline:** Single-core CPU pinning (`sched_setaffinity`), `CLOCK_MONOTONIC_RAW`, explicit warm-cache warmups, interleaved round-robin sampling (`>= 30` batches, default `40`), bit-for-bit output equivalence verification across all implementations BEFORE timing, and fail-closed 1-bit + structural tamper rejection.

## Workloads

| Workload | Dataset | Variants Benchmarked | Tamper Controls |
|---|---|---|---|
| `records_var` | 10,000 mixed `Dot` (1 B) / `Circle` (9 B) / `Rect` (17 B) records | Noble flat packed inline stream, C99 (`-O2` & `-O3 -march=native`) flat packed stream, C99 24 B padded array, C99 `malloc` pointer-per-record array | Unknown tag byte (`tag=3`), truncated stream (`len-1`) |
| `relptr_bst` | 256-node BST insert + zero-copy `from_bytes` + 10,000 lookups (50% hit / 50% miss) | Noble 12 B position-independent `u32` relative-link pool (`3,088 B`), C99 (`-O2` & `-O3 -march=native`) 12 B relptr pool, C99 24 B `malloc` pointer BST (`6,144 B` logical / `8,192 B` glibc chunks) | 6 single-bit flips (magic, count, `root_rel`, checksum, node key, `left_rel`) + 2 forged-checksum structural corruptions (misaligned `left_rel=13`, BST order swap) |
| `csr_bfs` | 1,024-node / 4,096-edge connected CSR graph (`20,500 B` CSR + `8,192 B` work) | Noble ingress `csr_validate` + `checkfree` BFS + per-edge `checked` BFS; C99 (`-O2` & `-O3 -march=native`) `csr_validate`, `checkfree` BFS, `checked` BFS | Out-of-bounds `col_idx` (`1024`), non-monotonic `row_ptr` |

## Pluggable Stage-2 Override (`--noble-so` / `--nssa-dir`)

By default, `build-noble-so` compiles the 5 self-contained `.nssa` kernels under `tools/noble-goose-bench/nssa/` using `noble-lower compile-store-world-regalloc --canonical-linked-pcc` and packs them into a W^X-clean `libnoble_goose.so`.

To benchmark Lean-proved Stage-2 artifacts (e.g., `goose-checkfree-graph` & `goose-packed-relptr`) directly without modifying this suite:
- Pass `--nssa-dir <DIR>` (or `NOBLE_GOOSE_NSSA_DIR=<DIR>` in Lattice) to compile custom `.nssa` sources, OR
- Pass `--noble-so <PATH>` (or `NOBLE_GOOSE_NOBLE_SO=<PATH>` in Lattice) to benchmark a prebuilt shared library exporting `noble_records_var_sum`, `noble_relptr_bst_exec`, `noble_csr_validate`, `noble_csr_bfs_checkfree`, and `noble_csr_bfs_checked`.

## Running via Lattice

```bash
nickel typecheck workflows/noble-goose-bench.ncl
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-goose-bench.ncl
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-goose-bench
NOBLE_CLANG_BIN=/path/to/clang \
  NOBLE_LOWER_BIN=/path/to/noble-lower \
  lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" \
    run noble-goose-bench --allow-local-effects --output json
```
