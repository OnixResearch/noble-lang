# Archived — Superseded Pre-NSSA v0 Change

- **Cairn Slug:** `resource-safe-wiring-laws`
- **Archived On:** `2026-12-17`
- **Disposition:** `ARCHIVED_SUPERSEDED_PRE_NSSA_V0`
- **Legacy Baseline:** Issue #11 (`0ea10d3` -> `44329dc` / `ffcce53`, last `d73179d1`, 2026-11-23); v0 concatenative `wire@1` Arrow combinators over `Program<S,T,e>`, pure MC1 `Wire.*` theorems
- **Exact NSSA Successor(s):** `NobleRewriteTraceSem.lean`, `NobleRewriteTraceExt.lean` (29 verified LAP rewrite rules), `monotonic-rewrite-cost-ct-and-callee-bounds`, `NobleAuthorityInterfaceSem.lean`
- **Triage Ledger:** [`docs/cairn-depth0-legacy-triage.md`](../../../docs/cairn-depth0-legacy-triage.md)

## Preservation Note

Per `AGENTS.md §1`, legacy concatenative Noble v0 (`crates/noble-wasm`, `crates/noble-contracts`, `crates/noble-cli`, `proofs/mc1..mc2`) is retired and excluded from active `Noble SSA` (`.nssa`). This change had `0` active Cairn DAG dependents and was moved intact without running `cairn sync` and without ticking unexecuted `tasks.md` checkboxes so historical execution state remains accurate.
