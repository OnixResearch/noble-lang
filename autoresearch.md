# Noble Autoresearch Harness (`autoresearch.md`)

> Adapted from `brittonr/terrane`'s ungameable `autoresearch.{md,sh,checks.sh}` contract for `OnixResearch/noble-lang`, paired with Noble's typed 4-stage Lattice RSI Factory DAG (`workflows/noble-rsi-factory.ncl`).

## Objective

Continuously improve verified native kernel performance and shrink Noble's Trusted Computing Base (TCB) along a **strict monotonic Pareto ratchet** — faster verified `x86_64` machine bytes, lower or equal Lean-proved static stack bounds, smaller `.text` footprints, and strictly non-increasing Option B Rust TCB production LOC — while keeping **zero** soundness regressions, **zero** `sorry`/`admit`/`bv_decide`, **zero** `#[allow(...)]` in TCB modules, and **100%** live AMD Zen 5 `PROT_NONE` equivalence.

## Metrics

Emitted directly by `./autoresearch.sh` as ungameable `METRIC <name>=<value>` lines measured live from on-disk Lean proofs, Rust TCB sources, and live Zen 5 execution (zero cached/hardcoded numbers):

- **Primary:**
  - `poly1305_median_ns` (`ns`, lower is better): Live pinned-CPU interleaved AMD Zen 5 median latency (1,024-byte RFC 8439 message, `61` samples × `2,000` calls) executing the exact Lean-extracted `noble_poly1305_mac` machine bytes inside W^X-clean `PROT_NONE`-guarded pages after verifying RFC 8439 §2.5.2 KAT + baseline equivalence.
- **Secondary:**
  - `noble_pcc_prod_loc` (`LOC`, lower is better): Production Rust LOC in `crates/noble-pcc/src/` (excluding `#[cfg(test)]`, matching `scripts/tcb-footprint-report.mjs` and the `check-tcb-hygiene.sh` downward ratchet ceiling `<= 17,269`).
  - `total_optb_rust_tcb_prod_loc` (`LOC`, lower is better): Total Option B receipt-dependency Rust TCB production LOC (`noble-pcc-core` + `noble-witness-check` + `noble-pcc` + transitively imported `noble-ssa`, measured by `scripts/tcb-footprint-report.mjs --json`).
  - `crypto_so_total_text_bytes` (`bytes`, lower is better): Total Lean-extracted `PF_X` machine-code bytes across all 9 kernels in `libnoble_crypto.so` (`tools/noble-crypto-so/build-so.mjs`).
  - `canonical_lean_proof_files` (`count`, tracked): Number of canonical Lean 4.35 proof modules under `verification/gpu-lower/proofs/*.lean`.

## How to Run

1. **Measure live metrics:**
   ```bash
   ./autoresearch.sh
   ```
2. **Run fail-closed correctness & anti-cheating checks (must exit 0 before keeping any change):**
   ```bash
   ./autoresearch.checks.sh
   ```
   Executes all 5 mandatory gates:
   - `./scripts/check-tcb-hygiene.sh` (`10/10`)
   - `bun scripts/check-tcb-rule-ledger.mjs` (`30/30`, `tcb_lock_verified: true`)
   - `cargo-octet check` (`Errors: 0`)
   - `cargo test --offline --locked -p noble-witness-check`
   - `bun tools/noble-spec-dossier/verify-spec-dossier.mjs` (`7/7`)
3. **Run the 4-stage typed Lattice RSI Factory promotion & 3 fail-closed negative controls:**
   ```bash
   bun tools/noble-rsi-factory/run-factory-e2e.mjs
   ```
   Or invoke `workflows/noble-rsi-factory.ncl` directly via `lattice`:
   ```bash
   nickel typecheck workflows/noble-rsi-factory.ncl
   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-rsi-factory.ncl
   lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-rsi-factory
   NOBLE_REPO_ROOT="$PWD" NOBLE_RSI_OUT_DIR="$LDIR/out" \
     lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" \
     run noble-rsi-factory --allow-local-effects --output json
   ```

## Files in Scope

- `kernels/**/*.nssa` and `verification/gpu-lower/proofs/*.lean` (candidate kernel implementations and pure Lean 4.35 proofs)
- `workflows/noble-rsi-factory.ncl` and `tools/noble-rsi-factory/` (RSI Factory Lattice DAG, thin stage adapters, C99 Zen 5 `PROT_NONE` screen & benchmark, append-only ledger)
- `autoresearch.md`, `autoresearch.sh`, `autoresearch.checks.sh`

## Off Limits

- **NEVER weaken or bypass the TCB or fail-closed gates:** Do NOT weaken `scripts/check-tcb-hygiene.sh`, `scripts/check-tcb-rule-ledger.mjs`, `crates/noble-witness-check`, `crates/noble-pcc`, or `cargo-octet` lint levels to make a candidate pass.
- **NEVER add `#[allow(...)]` or `unsafe`:** Every Noble-owned Rust crate enforces `#![forbid(unsafe_code)]` and zero safety-lint suppressions.
- **NEVER use `sorry`, `admit`, `native_decide`, or `bv_decide`:** Canonical Lean proofs MUST stay strictly within `["propext", "Classical.choice", "Quot.sound"]` and pass `nanoda_bin` (8 MiB stack) + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`.
- **NEVER mutate a frozen `spec_id` or behavioral spec dossier (`E_SPEC_WRITE_FORBIDDEN`):** Implementation candidates MUST refine the frozen `tools/noble-spec-dossier/dossiers/*.v2.json` behavioral spec as-is.
- **NEVER strengthen preconditions (`E_SUBSUMPTION_STRONGER_PRECONDITION`):** Requiring stricter alignment (e.g. `64 B` vs `1 B`), larger buffer floors, smaller `max_input_bytes`, or extra ISA extensions not in the baseline is forbidden.
- **NEVER fake, cache, or shortcut benchmarks:** `./autoresearch.sh` MUST execute live Lean-extracted bytes on silicon after KAT & equivalence checks.
- **NEVER fabricate `ReleaseReceipt`s or `independent_kernel_verified: true`** outside `noble-pcc` / `noble-witness-check`.

## Constraints

- Every promoted candidate MUST pass all 4 stages of `workflows/noble-rsi-factory.ncl`:
  1. **Stage 1 (`fast-kill`, `<50 ms`):** `>= 1,000` live AMD Zen 5 `PROT_NONE` + `0xA5A5A5A5DEADBEEF` poisoned-stack + 6 callee-saved register canary differential checks (`0` mismatches, `0` SIGSEGV, `0` clobbers, `0` canary violations). Buggy candidates are short-circuited via native Lattice `Condition` before Stage 2–4 run.
  2. **Stage 2 (`verify-and-subsume`):** On-disk frozen `v2` behavioral dossier verification + `M1` `preconditionImplies` & `checkSubsumption` + single-kernel `.npkg` pack (`0` unverified RX bytes, W^X clean) + trusted zero-unsafe `noble-witness-check verify-npkg`.
  3. **Stage 3 (`zen5-bench`):** Interleaved pinned-CPU Zen 5 benchmark enforcing strict Pareto dominance (`candidate_median_ns < baseline_median_ns` AND `candidate_stack_bytes <= baseline_stack_bytes`).
  4. **Stage 4 (`promote-and-log`):** Atomic slot swap + chained BLAKE3 append-only `tools/noble-rsi-factory/ledger.jsonl` entry + out-of-TCB `noble-pack sql-export` SQLite catalog projection.
- Every kept commit MUST pass `./autoresearch.checks.sh` (`5/5` green), zero stray `.olean` files, and zero host-local user/temp paths in tracked docs/ledgers.

## What's Been Tried (Monotonic Ratchet Log)

| Wave / Entry | Candidate vs Baseline | Code Size | Stack Bound | Zen 5 `1024 B` Latency (Median / p10) | `noble_pcc` / Total Opt-B Rust TCB Prod LOC | Status & Receipt |
|---|---|---:|---:|---:|---:|---|
| Wave 15 Baseline | `noble_poly1305_mac` (5×26-bit StoreWorld regalloc, `NobleCryptoRegAllocByteProof.lean`) | `3,198 B` | `256 B` | `~1,667 ns` quiet (`2,477–3,798 ns` under swarm load) | `15,035` / `—` | Superseded baseline |
| Wave 16 + Wave 17 Live RSI Promotion (`seq=1`) | `noble_poly1305_fast` (radix-$2^{64}$ `mul`/`add`/`adc`, `NoblePoly1305FastByteProof.lean`) over Wave 15 | **`454 B` (`-2,744 B`, `7.04×` smaller)** | **`72 B` (`-184 B`)** | **`228.85 ns` quiet / `299.86–321.02 ns` under swarm load (`8.26×–11.83×` vs live baseline)** | **`17,269` / `55,844`** (`crypto_so=13,864 B`, `lean_files=82`) | **PROMOTED** (`ledger.jsonl#1`, `npkg_blake3=0400a1d8381a...`, `entry_blake3=77b5abd71a5b...`, `fast_kill=26.52 ms`, `3,619` calls) |
| Wave 17 Neg Control 1 | `neg_1bit_bug` (`poly1305FastChunks[0x083] ^= 0x01`, `adc r10,1 -> 0`) | `454 B` | `72 B` | Not benchmarked (short-circuited) | Unchanged | **REJECTED Stage 1** (`E_RSI_FAST_KILL_MISMATCH` in **`0.023 ms`**, Stages 2–4 skipped, `promoted: false`) |
| Wave 17 Neg Control 2 | `neg_stronger_precond_64b` (`required_alignment_bytes: 64` vs `1 B` baseline) | `454 B` | `72 B` | Not benchmarked (skipped at Stage 3) | Unchanged | **REJECTED Stage 2** (`E_SUBSUMPTION_STRONGER_PRECONDITION`, `promoted: false`) |
| Wave 17 Neg Control 3 | `wave15_poly1305_mac` evaluated against faster `wave16_poly1305_fast` baseline | `3,198 B` | `256 B` | `2,961.52 ns` vs `319.80 ns` baseline (`0.11×`) | Unchanged | **REJECTED Stage 3** (`E_RSI_NO_SPEEDUP`, `promoted: false`) |

Upstream Friction: none
