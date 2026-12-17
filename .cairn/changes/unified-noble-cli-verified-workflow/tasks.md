## Phase 1: Cohesive `noble` CLI Command Surface

- [ ] [serial] Implement `noble build`, `noble verify`, `noble pack`, `noble run`, and `noble inspect` in `crates/noble-tools/` with strict consumer-owned handoff to `noble-pcc` / `noble-witness-check` (zero receipt minting in untrusted CLI glue). r[NCLI-UX-01]
- [ ] [parallel] Add deterministic JSON/human output modes and zero-config workspace discovery for frozen spec dossiers and `.nssa` kernels. r[NCLI-UX-01]

## Phase 2: 4-Layer Incremental Cache & Early-Cutoff Integration

- [ ] [serial] Wire content-addressed `.noble-cache/` keyed by `(spec_id, contract_id, abi_id, artifact_blake3, verifier_closure_sha256)` using Verus-verified `text_early_cutoff` and `caller_admitted_under_tighter_callee`, with 1-bit disk tamper rejection tests. r[NCLI-CACHE-01]

## Phase 3: Default `spec_verified` Enforcement & E2E Tests

- [ ] [serial] Enforce fail-closed `E_NCLI_UNVERIFIED_EXEC_FORBIDDEN` by default in `noble verify` / `noble run`, add positive + negative CLI E2E suites, and verify `cargo xtask check-tcb-hygiene` (`14/14`) and `check-zero-posix` (`7/7`). r[NCLI-DEFAULT-01]
