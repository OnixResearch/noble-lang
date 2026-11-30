## Phase 1: Specification & Architecture

- [x] [serial] Author `.cairn/changes/unison-codebase-identity/` (`proposal.md`, `design.md`, `tasks.md`, `specs/developer-experience/spec.md`) specifying dual structural/nominal/syntax identity, pluggable `redb` + `sqlite` Aspen-ready codebase storage, content-addressed proof caching, rename-invariant `impact`, alpha-invariant `find`, `Data`-only closure mobility, one-shot effect handlers, and runnable watches. r[UCB-ID-01] r[UCB-STORE-01] r[UCB-CACHE-01] r[UCB-FLOW-01]

## Phase 2: Standalone `tools/noble-codebase/` (`redb` + `sqlite` + Aspen envelopes)

- [x] [serial] Implement `tools/noble-codebase/` with dual BLAKE3 identity (`identity.rs`), pluggable `RedbStore` and `SqliteStore` with Aspen BLAKE3 chunk/snapshot envelopes (`store.rs`), content-addressed evidence cache (`evidence.rs`), rename-invariant `impact` + `--auto-prove` (`impact.rs`), alpha-invariant `find` (`search.rs`), `Data`-only closure `bundle`/`admit` (`mobility.rs`), and one-shot effect-row handlers + runnable `watch` (`effects.rs`). r[UCB-ID-01] r[UCB-STORE-01] r[UCB-CACHE-01] r[UCB-FLOW-01]

## Phase 3: End-to-End Verification & Workspace Gates

- [x] [serial] Execute `verification/codebase/run.mjs` (`UCB-CASE-01`..`UCB-CASE-08`) and `verification/egglog/run.mjs` (`EGG-CASE-01`..`EGG-CASE-14`), renew `policy/source-inventory.{ncl,json}`, and verify all workspace Nix checks (`cairn`, `documents`, `format`, `clippy`, `rust-tests`, `shipped-cli`, `octet`, `source-coverage`, `native-assurance`, `policy`, `tool-selection`). r[UCB-STORE-01] r[UCB-CACHE-01]
