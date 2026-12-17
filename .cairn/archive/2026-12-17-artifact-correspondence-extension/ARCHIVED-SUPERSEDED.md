# Archived — Superseded Pre-NSSA v0 Change

- **Cairn Slug:** `artifact-correspondence-extension`
- **Archived On:** `2026-12-17`
- **Disposition:** `ARCHIVED_SUPERSEDED_PRE_NSSA_V0`
- **Legacy Baseline:** Issue #10 (`0ea10d3` -> `44329dc`, last `7a3a32cd`, 2026-11-23); v0 MC2 `noble admit-artifact` / `build --require-proof` PAA-1 trusted rebuild
- **Exact NSSA Successor(s):** `crates/noble-pcc` Option B consumer-owned `ExportDag` & `LoaderImage`, `crates/noble-pcc-core` Verus ELF64, `native-refine-validator-and-corpus-closure`, `mandatory-nld1-embedded-npkg-v3`
- **Triage Ledger:** [`docs/cairn-depth0-legacy-triage.md`](../../../docs/cairn-depth0-legacy-triage.md)

## Preservation Note

Per `AGENTS.md §1`, legacy concatenative Noble v0 (`crates/noble-wasm`, `crates/noble-contracts`, `crates/noble-cli`, `proofs/mc1..mc2`) is retired and excluded from active `Noble SSA` (`.nssa`). This change had `0` active Cairn DAG dependents and was moved intact without running `cairn sync` and without ticking unexecuted `tasks.md` checkboxes so historical execution state remains accurate.
