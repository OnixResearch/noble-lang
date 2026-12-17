# Archived — Superseded Pre-NSSA v0 Change

- **Cairn Slug:** `ownership-lifetime-contract`
- **Archived On:** `2026-12-17`
- **Disposition:** `ARCHIVED_SUPERSEDED_PRE_NSSA_V0`
- **Legacy Baseline:** Issue #3 (`0ea10d3` -> `44329dc`, last `25d50207`, 2026-11-24); v0 concatenative `Data`/`Capture`/move-only resources, saved `Program` lifetime unit, `OWN-CASE-01..12`
- **Exact NSSA Successor(s):** `NobleMemSem` linear `World`, `crates/noble-ssa` linearity & `CheckedDefInit`, `crates/noble-pcc-core` Verus capability arena, `nssa-first-order-refinement-types`, `multi-module-nsto-dag-linker-and-live-hotswap`
- **Triage Ledger:** [`docs/cairn-depth0-legacy-triage.md`](../../../docs/cairn-depth0-legacy-triage.md)

## Preservation Note

Per `AGENTS.md §1`, legacy concatenative Noble v0 (`crates/noble-wasm`, `crates/noble-contracts`, `crates/noble-cli`, `proofs/mc1..mc2`) is retired and excluded from active `Noble SSA` (`.nssa`). This change had `0` active Cairn DAG dependents and was moved intact without running `cairn sync` and without ticking unexecuted `tasks.md` checkboxes so historical execution state remains accurate.
