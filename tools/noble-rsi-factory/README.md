# `tools/noble-rsi-factory` — Noble 4-Stage Verified RSI Factory

> **Trust Boundary Disclosure:** `tools/noble-rsi-factory/` and `workflows/noble-rsi-factory.ncl` are **strictly outside** Noble's Trusted Computing Base (`crates/noble-pcc-core`, `crates/noble-pcc`, `crates/noble-witness-check`, `crates/noble-ssa`, `verification/`). They NEVER fabricate Lean PCC `ReleaseReceipt`s or mutate frozen behavioral spec dossiers; binary/container verification authority stays in trusted zero-unsafe `noble-witness-check verify-npkg` and `M1` subsumption authority stays in `tools/noble-spec-dossier/dossier.mjs`.

## Architecture (Typed Lattice Nickel DAG)

Orchestrated by [`workflows/noble-rsi-factory.ncl`](../../workflows/noble-rsi-factory.ncl) using native Lattice `Condition` and `Merge` nodes:

1. **Stage 1 — `fast-kill` (`stage1-fast-kill.mjs` + `zen5_rsi_screen.c`, `<50 ms`):**
   - Extracts raw `x86_64` machine bytes directly from on-disk Lean 4.35 proofs and maps them into W^X-clean `PROT_NONE | PROT_READ|PROT_EXEC | PROT_NONE` guarded pages.
   - Runs RFC 8439 §2.5.2 KAT, invalid-op (`-44`) / bad-len (`-1`) zero-mutation controls, and `>= 1,000` (`1,200` default = `3,619` kernel calls) randomized differential trials against baseline inside `PROT_NONE`-guarded `ctx`/`io` buffers with `0x5A` canaries, `0xA5A5A5A5DEADBEEF` 8 KiB stack poisoning, 6-register SysV callee-saved preservation checks (`rbx..r15`), and `sigsetjmp` fault trapping (`SIGSEGV`/`SIGILL`/`SIGBUS`/`SIGFPE`).
   - Captures a quick `perf_event_open(HW_CPU_CYCLES)` / `rdtscp` + `CLOCK_MONOTONIC_RAW` screen.
   - Native Lattice `Condition` (`gate_fast_kill`) immediately short-circuits buggy candidates to `fail_closed_fast_kill_denied` (`promoted: false`, `killed_at_stage: 1`) without running Stages 2–4.
2. **Stage 2 — `verify-and-subsume` (`stage2-verify-subsume.mjs`):**
   - Verifies the frozen `tools/noble-spec-dossier/dossiers/rfc8439-chacha20-poly1305.v2.json` behavioral `spec_id` against on-disk `NobleRfc8439Sem.lean`.
   - Enforces `M1` structured precondition implication (`preconditionImplies` + `checkSubsumption` from `tools/noble-spec-dossier/dossier.mjs`), failing closed with `E_SUBSUMPTION_STRONGER_PRECONDITION` on any precondition strengthening (e.g. `64 B` alignment vs `1 B` baseline).
   - Builds a single-kernel ELF64 `.so` (`0` unverified RX bytes, W^X clean, `0` `DT_NEEDED`, `0` IFUNC), signs an SP 800-208 LMS envelope + symbol receipt bundle, packs a page-aligned `.npkg` via `noble-pack pack`, and verifies it via trusted zero-unsafe `noble-witness-check verify-npkg`.
3. **Stage 3 — `zen5-bench` (`stage3-zen5-bench.mjs` + `zen5_rsi_screen.c`):**
   - Runs sequentially after Stage 2 (quiet CPU, pinned to CPU 2 via `sched_setaffinity`) with interleaved A/B sampling (`61` samples × `2,000` calls/sample = `122,000` calls/kernel on 1,024-byte messages).
   - Enforces strict Pareto dominance: `candidate.median_ns < baseline.median_ns` (`E_RSI_NO_SPEEDUP`) AND `candidate.stack_bound_bytes <= baseline.stack_bound_bytes` (`E_RSI_STACK_REGRESSION`).
   - Feeds alongside Stage 2 into native Lattice `Merge` (`merge_rsi_gates`) -> `evaluate_rsi_verdict` -> native Lattice `Condition` (`gate_promotion`).
4. **Stage 4 — `promote-and-log` (`stage4-promote-and-log.mjs`):**
   - Executes ONLY when Stages 1–3 ALL pass.
   - Atomically swaps the verified `.npkg` into an isolated local slot (`slot/active/noble_poly1305_mac.npkg` via write+rename).
   - Appends a BLAKE3-chained JSONL entry to `tools/noble-rsi-factory/ledger.jsonl` (zero host-local paths).
   - Projects the promoted `.npkg` into a queryable SQLite catalog via out-of-TCB `noble-pack sql-export` (`promoted-catalog.sql` + `promoted-catalog.sqlite`) and runs a live SQL query on `symbols`.

## Running the Live End-to-End Suite

```bash
# Validate Nickel DAG, run 1 live Wave 16 promotion + 3 fail-closed negative controls via `lattice run`
bun tools/noble-rsi-factory/run-factory-e2e.mjs

# Same, updating tools/noble-rsi-factory/ledger.jsonl with the live promotion receipt
bun tools/noble-rsi-factory/run-factory-e2e.mjs --record-ledger

# Terrane-style metric & fail-closed gate harness
cargo xtask autoresearch
cargo xtask autoresearch-checks
```

## Live Verified Results (Wave 17)

| Campaign | Route | Result | Key Metrics / Diagnostic |
|---|---|---|---|
| Positive Promotion (`wave16_poly1305_fast` over `wave15_poly1305_mac`) | `Stage 1 -> Stage 2 -> Stage 3 -> Merge -> Stage 4` | **`PROMOTED`** (`promoted: true`) | `fast_kill: 26.52 ms` (`3,619` calls, `0` errors), `verify-npkg: PASS` (`0` unverified RX bytes), Zen 5 `3,798.14 ns -> 321.02 ns` (`11.83×`, `-2,744 B` code, `-184 B` stack), SQLite catalog queried |
| Negative Control 1 (`neg_1bit_bug`, `0x083 ^= 0x01`) | `Stage 1 -> Condition[killed] -> Deny` | **`REJECTED`** (`promoted: false`) | `killed_at_stage: 1`, `E_RSI_FAST_KILL_MISMATCH` in **`0.023 ms`** (Stages 2–4 skipped) |
| Negative Control 2 (`neg_stronger_precond_64b`, `64 B` alignment) | `Stage 1 -> Stage 2 -> Stage 3[skipped] -> Merge -> Deny` | **`REJECTED`** (`promoted: false`) | `killed_at_stage: 2`, `E_SUBSUMPTION_STRONGER_PRECONDITION` |
| Negative Control 3 (slower `wave15_poly1305_mac` vs `wave16_poly1305_fast`) | `Stage 1 -> Stage 2 -> Stage 3 -> Merge -> Deny` | **`REJECTED`** (`promoted: false`) | `killed_at_stage: 3`, `E_RSI_NO_SPEEDUP` (`319.80 ns -> 2,961.52 ns`) |

## Autonomous Multi-Round RSI Campaign (`workflows/noble-rsi-campaign.ncl`, Wave 18)

Orchestrates a bounded, deterministic 3-round self-hosted BLAKE3 (`noble_blake3_compress`) RSI campaign in typed Lattice Nickel (`34` nodes, `6` native `Condition` gates, `3` native `Merge` collectors), connecting `tools/noble-rsi-factory/autonomous-campaign.mjs` with `tools/noble-proof-oracle/noble-proof-oracle.mjs` (`diagnose` + `distill` + `scan`), `M1` subsumption, `noble-pack` (`pack` + `sql-export`), and trusted zero-unsafe `noble-witness-check verify-npkg`:

- **Round 1 (`blake3_compress_v1`, 473 B pure `x86_64+avx2`, 8 B stack):** establishes the verified self-hosted BLAKE3 baseline (`0` mismatches vs `clang 21.1.8 -O3 -march=native`, `0` unverified RX bytes, SQLite catalog exported, ledger seq #1).
- **Round 2 (`blake3_compress_v2`, 427 B `x86_64+avx2+avx512f+avx512vl`, 8 B stack):** EVEX `vprord` + row-1-fixed diagonalization + off-critical-path message schedule; passes `M1` subsumption, `verify-npkg`, and beats BOTH `v1` and `clang 21.1.8 -O3 -march=native` on pinned CPU 2 AMD Zen 5 (`-46 B` smaller code, atomic slot swap, BLAKE3-chained ledger seq #2, SQLite catalog updated).
- **Round 3 (`blake3_neg_1bit_rot`, 1-bit tamper `vprord $16 -> $17`):** killed by Stage 1 Zen 5 `PROT_NONE` fast-kill in `< 1 ms` (`E_RSI_FAST_KILL_MISMATCH`), routed via native Lattice `Condition` to live Lean 4.35 `noble-proof-oracle diagnose` (Stages 2–4 skipped, active slot and ledger untouched).

```bash
# Validate campaign Nickel DAG and run all 3 rounds LIVE via `lattice run --allow-local-effects`
bun tools/noble-rsi-factory/run-campaign-e2e.mjs
```

## Autonomous Multi-Kernel RSI Superoptimizer Factory (`workflows/noble-rsi-multi-kernel-fleet.ncl`, Wave 26 Track 4)

Generalizes the Lattice RSI Factory into a typed **101-node** Nickel DAG (`115` edges, `22` native `Condition` gates, `6` native `Merge` collectors) covering all **5 flagship crypto & hostile-input parser kernels** (`blake3_compress`, `poly1305_mac`, `utf8_validate_simd`, `http1_req_parse`, `dns_wire_parse`) plus **6 built-in fail-closed anti-cheat negative controls**:

- **All 5 Hard Admission Locks per Kernel:**
  1. Frozen `behavioral_lean_v2` Dual-Spec Dossier (`100%` mutation kill rate, `E_SPEC_WRITE_FORBIDDEN` armed; includes `dossiers/blake3-compress.v1.json` anchored to `NobleBlake3FastByteProof.lean` with `9/9` mutants killed).
  2. `M1` Contract Subsumption (`preconditionImplies` + `checkSubsumption`, rejecting stronger preconditions with `E_SUBSUMPTION_STRONGER_PRECONDITION`).
  3. Lean 4.35 proof pin (`0 sorry`/`admit`/`native_decide`/`bv_decide`) + W^X-clean ELF64 `.so` (`0` unverified RX bytes) + SP 800-208 LMS `.npkg` verified by trusted zero-unsafe `noble-witness-check verify-npkg` (`nanoda_stack_size_bytes == 8388608`).
  4. Live AMD Zen 5 `PROT_NONE` guard-page + `0xA5A5A5A5DEADBEEF` poisoned-stack + 6 callee-saved GPR canary parity (`>= 5,000` calls per kernel, `0` mismatches/clobbers/SIGSEGV).
  5. Strict Pareto speedup gate (`E_RSI_NO_SPEEDUP`) comparing against BOTH prior Noble baseline AND `clang 21.1.8 -O3 -march=native` (`NIX_ENFORCE_NO_NATIVE=0`).
- **Built-In Fail-Closed Anti-Cheat Negative Controls (`6/6` rejected):**
  - `neg_1bit_bug` -> Lock 4 `E_RSI_FAST_KILL_MISMATCH`
  - `neg_stronger_precond` -> Lock 2 `E_SUBSUMPTION_STRONGER_PRECONDITION`
  - `neg_slower_regression` -> Lock 5 `E_RSI_NO_SPEEDUP`
  - `neg_tampered_npkg` -> Lock 3 `E_RSI_NPKG_VERIFY_FAILED`
  - `neg_missing_dossier` -> Lock 1 `E_SPEC_DOSSIER_MISSING`
  - `neg_spec_write_forbidden` -> Lock 1 `E_SPEC_WRITE_FORBIDDEN`

```bash
# Validate 101-node multi-kernel Nickel DAG and run all 5 kernels + 6 anti-cheat controls LIVE
bun tools/noble-rsi-factory/run-multi-kernel-fleet-e2e.mjs --record-ledger
```

Upstream Friction: none
