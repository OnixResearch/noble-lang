# Archived — Superseded Pre-NSSA v0 Change

- **Cairn Slug:** `allocation-strategy-contract`
- **Archived On:** `2026-12-17`
- **Disposition:** `ARCHIVED_SUPERSEDED_PRE_NSSA_V0`
- **Legacy Baseline:** Issue #5 (`0ea10d3` -> `44329dc`, last `8b5dc6f8`, 2026-11-23); v0 Wasm linear-memory/GC/`cabi_realloc` allocators A1-A7
- **Exact NSSA Successor(s):** `NobleMemSem` (`verification/gpu-lower/proofs/NobleMemSem.lean`), `crates/noble-pcc-core` Verus extent/capability arena, `nssa-first-order-refinement-types`, `monotonic-rewrite-cost-ct-and-callee-bounds`
- **Triage Ledger:** [`docs/cairn-depth0-legacy-triage.md`](../../../docs/cairn-depth0-legacy-triage.md)

## Preservation Note

Per `AGENTS.md §1`, legacy concatenative Noble v0 (`crates/noble-wasm`, `crates/noble-contracts`, `crates/noble-cli`, `proofs/mc1..mc2`) is retired and excluded from active `Noble SSA` (`.nssa`). This change had `0` active Cairn DAG dependents and was moved intact without running `cairn sync` and without ticking unexecuted `tasks.md` checkboxes so historical execution state remains accurate.
