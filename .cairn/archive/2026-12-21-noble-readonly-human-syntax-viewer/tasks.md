## Phase 1: Deterministic Read-Only Renderer (`crates/noble-tools/`)

- [x] [serial] Implement `noble view <file.nssa> --style rust|c` in `crates/noble-tools/src/view.rs` (`#![forbid(unsafe_code)]`) rendering canonical `.nssa` ASTs, refinement aliases, `@pre`/`@post`/`@inv` contracts, and `ssa_blake3` with an explicit `NON_AUTHORITATIVE_VIEW_ONLY` header. r[NVIEW-RENDER-01] r[NVIEW-TCB-01]

## Phase 2: Corpus Coverage & TCB Firewall Tests

- [x] [serial] Test `noble view` across 100% of admissible `.nssa` corpus kernels, add negative tests confirming rendered views are rejected as `.nssa` input and `noble-pcc` has zero dependency on the viewer, and verify `check-tcb-hygiene` (`14/14`). r[NVIEW-RENDER-01] r[NVIEW-TCB-01]
