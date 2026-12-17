# Archived — Superseded Pre-NSSA v0 Change

- **Cairn Slug:** `cranelift-backend-evaluation`
- **Archived On:** `2026-12-17`
- **Disposition:** `ARCHIVED_SUPERSEDED_PRE_NSSA_V0`
- **Legacy Baseline:** Issue #4 (`0ea10d3` -> `44329dc` / `ffcce53`, last `9754f541`, 2026-11-23); v0 Node/V8 vs Wasmtime/Cranelift vs direct `Native-Clif-Draft`
- **Exact NSSA Successor(s):** Direct untrusted `.nssa` lowering + PCC verification in `crates/noble-lower` (`noble-lower-shared-regalloc-and-isa-kits`, `aarch64-general-regalloc-and-silicon-gate`, `riscv64-lower-backend-and-npkg-slice`), `wasm-t2-rust-cutover-and-js-retirement`
- **Triage Ledger:** [`docs/cairn-depth0-legacy-triage.md`](../../../docs/cairn-depth0-legacy-triage.md)

## Preservation Note

Per `AGENTS.md §1`, legacy concatenative Noble v0 (`crates/noble-wasm`, `crates/noble-contracts`, `crates/noble-cli`, `proofs/mc1..mc2`) is retired and excluded from active `Noble SSA` (`.nssa`). This change had `0` active Cairn DAG dependents and was moved intact without running `cairn sync` and without ticking unexecuted `tasks.md` checkboxes so historical execution state remains accurate.
