# Archived — Superseded Pre-NSSA v0 Change

- **Cairn Slug:** `c-backend`
- **Archived On:** `2026-12-17`
- **Disposition:** `ARCHIVED_SUPERSEDED_PRE_NSSA_V0`
- **Legacy Baseline:** `8c6ab3d0` (last `93416dc7`, 2026-11-23); v0 Core-Bootstrap inert C11 source emitter (`SPEC-BE002`) & native sandbox design
- **Exact NSSA Successor(s):** Direct `.nssa` lowering in `crates/noble-lower` (`noble-lower-shared-regalloc-and-isa-kits`, `aarch64-general-regalloc-and-silicon-gate`, `riscv64-lower-backend-and-npkg-slice`); cold-path FFI only in `verus-freestanding-c99-and-daemon-shell-refinement`
- **Triage Ledger:** [`docs/cairn-depth0-legacy-triage.md`](../../../docs/cairn-depth0-legacy-triage.md)

## Preservation Note

Per `AGENTS.md §1`, legacy concatenative Noble v0 (`crates/noble-wasm`, `crates/noble-contracts`, `crates/noble-cli`, `proofs/mc1..mc2`) is retired and excluded from active `Noble SSA` (`.nssa`). This change had `0` active Cairn DAG dependents and was moved intact without running `cairn sync` and without ticking unexecuted `tasks.md` checkboxes so historical execution state remains accurate.
