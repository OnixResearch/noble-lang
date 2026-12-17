## Phase 1: Multi-Module `.nsto` DAG Linker

- [ ] [serial] Implement transitive multi-module `.nsto` DAG resolution, `ArtifactBaseTable` slot binding, and inclusive bound composition in `crates/noble-store-core/` backed by Verus-verified `store_link_core`. r[NLINK-DAG-01]
- [ ] [parallel] Add 4-module diamond DAG compilation/linking tests and cyclic-graph fail-closed negative controls. r[NLINK-DAG-01] r[NLINK-SAFETY-01]

## Phase 2: Live Zero-Downtime Hot-Swap in `noble-execd` & PVH

- [ ] [serial] Wire `wx_hotswap_core` + `check_hotswap_dep_not_evicted` + `caller_admitted_under_tighter_callee` live hot-swap and atomic rollback into `tools/noble-execd` and `crates/noble-embed` (PVH unikernel). r[NLINK-HOTSWAP-01]
- [ ] [serial] Add content-addressed refinement subtyping certificate edges (`refine_type_id_A <: refine_type_id_B`) to `.nsto` / `noble-iroh-store` supporting contravariant-input / covariant-output zero-reproof hot-swap and fail-closed `E_NSTO_SUBTYPE_VARIANCE_VIOLATION` rejection on weakened variance. r[NLINK-SUBTYPE-01]

## Phase 3: Adversarial Chaos, Crash-Recovery & Zero-POSIX Verification

- [ ] [serial] Run deterministic crash/rollback chaos tests, verify loosened-bound / cycle / self-eviction / un-flushed-TLB refusals, and confirm `check-zero-posix` (`7/7`), `check-tcb-hygiene` (`14/14`), and `verify-verus` (`0` errors). r[NLINK-SAFETY-01]
