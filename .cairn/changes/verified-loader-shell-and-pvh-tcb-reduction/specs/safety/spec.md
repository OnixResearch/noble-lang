# Verified loader core, daemon state machines, and PVH unverified-shell reduction

## ADDED Requirements

### Requirement: VLOAD-CORE-01
r[VLOAD-CORE-01]

Production `.npkg` and `.nsto` container verification across C99 (`noble_npkg.h`) and hosted SDKs (Python, Bun/TS, Go) MUST delegate parsing, BLAKE3/LMS authentication, W^X geometry, and `ArtifactBaseTable` subsumption to a single Verus-verified `#![no_std]` C-ABI core (`libnoble_verify_abi`), restricting per-language loader glue strictly to anonymous `MAP_PRIVATE | MAP_ANONYMOUS` allocation, in-place verification, I-cache flush, single `RW -> RX` `mprotect`, and typed invocation.

#### Scenario: VLOAD-CASE-01 single verified loader core eliminates cross-SDK parser drift

- GIVEN the `46` `.npkg` conformance vectors, `40` `.nsto` conformance vectors, and `250` `diff-fuzz-5-verifiers` cases
- WHEN executed across `noble-verify-core`, `noble-witness-check`, `noble_npkg.h`, and Python/Bun/Go SDKs backed by `libnoble_verify_abi`
- THEN all loaders agree bit-for-bit (`0` divergences, `0` false accepts) with zero duplicate container parsers and zero file-backed `MAP_PRIVATE` executable mappings

### Requirement: VLOAD-DAEMON-01
r[VLOAD-DAEMON-01]

Security-critical protocol parsers, budget accounting, slot-table recovery, ceremony crash-recovery, and peer-table immutability in `noble-execd`, `noble-agent-firewall`, `noble-human-signer`, and `noble-iroh-store` MUST execute Verus-verified `#![no_std]` pure cores (`execd_slot_core`, `firewall_http_core`, `ceremony_journal_core`, `gossip_peer_core`) pinned in `cargo xtask verify-verus`, with zero decision logic duplicated in unverified I/O wrappers.

#### Scenario: VLOAD-CASE-02 ceremony crash recovery and firewall HTTP invariants proved in Verus

- GIVEN `ceremony_journal_core` and `firewall_http_core` verified under `cargo xtask verify-verus` and `verus-ast-audit --strict-pin-tokens`
- WHEN tested against simulated mid-sign crashes (`state.json` lagging `leaf_journal.ndjson`) and adversarial HTTP requests (duplicate `Authorization`/`Host` headers, DNS rebinding, missing `ExecdLibraryAdmit` policy pin)
- THEN every violation is refuted both by Verus postconditions and live tool E2E tests
