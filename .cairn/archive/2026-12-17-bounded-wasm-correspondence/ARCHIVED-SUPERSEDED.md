# Archived — Superseded Pre-NSSA v0 Change

- **Cairn Slug:** `bounded-wasm-correspondence`
- **Archived On:** `2026-12-17`
- **Disposition:** `ARCHIVED_SUPERSEDED_PRE_NSSA_V0`
- **Legacy Baseline:** `95626e2b` (last `8df62d7e`, 2026-11-24); v0 MC1 `Exec` <-> `crates/noble-wasm/runtime/operations.wat` linear-memory emitter
- **Exact NSSA Successor(s):** `NobleCoreWasmModuleSem.lean`, `NobleCoreWasmT2Sem.lean`, `rtl-wasm-and-hardware-model-correspondence`, `wasm-t2-rust-cutover-and-js-retirement`
- **Triage Ledger:** [`docs/cairn-depth0-legacy-triage.md`](../../../docs/cairn-depth0-legacy-triage.md)

## Preservation Note

Per `AGENTS.md §1`, legacy concatenative Noble v0 (`crates/noble-wasm`, `crates/noble-contracts`, `crates/noble-cli`, `proofs/mc1..mc2`) is retired and excluded from active `Noble SSA` (`.nssa`). This change had `0` active Cairn DAG dependents and was moved intact without running `cairn sync` and without ticking unexecuted `tasks.md` checkboxes so historical execution state remains accurate.
