# Unconditional `libnoble_verify_abi` cutover, SDK shim reduction, and 0-divergence 5-verifier fuzzing

## ADDED Requirements

### Requirement: LABI-CUTOVER-01
r[LABI-CUTOVER-01]

`tools/noble-pack/include/noble_npkg.h` and `examples/sdk-{python,bun,go}/` MUST delegate 100% of `.npkg`/`.nsto` parsing, BLAKE3 hashing, LMS/HSS verification, and `ArtifactBaseTable` checks unconditionally to `libnoble_verify_abi`, removing duplicate hand-written language parsers.

#### Scenario: LABI-CASE-01 all 4 host SDKs verify fixtures exclusively via libnoble_verify_abi

- GIVEN the committed `.npkg` (46) and `.nsto` (40) fixture suites
- WHEN verified through C, Python, Bun, and Go SDKs with no opt-in build flags
- THEN all 4 SDKs achieve 86/86 exact accept/reject parity solely via `libnoble_verify_abi` calls

### Requirement: LABI-NLD1-01
r[LABI-NLD1-01]

`libnoble_verify_abi` MUST export a `#![no_std]`-backed `NLD1` `spec_verified` verification entry point (`noble_abi_verify_npkg_nld1`) that returns explicit `admitted` / error codes and fails closed on 1-bit proof tamper or missing symbol deltas.

#### Scenario: LABI-CASE-02 Python/Bun/Go SDK rejects 1-bit tampered NLD1 proof via C-ABI

- GIVEN a valid `.npkg` paired with a 1-bit mutated `.nld1` delta proof
- WHEN passed to `noble_abi_verify_npkg_nld1` through any SDK
- THEN admission fails closed before `mprotect(RX)` is invoked

### Requirement: LABI-DIFFFUZZ-01
r[LABI-DIFFFUZZ-01]

`cargo xtask diff-fuzz-5-verifiers --seed 53 --cases 250` MUST achieve `250/250` agreement (`0` divergences) across `noble-verify-core`, `noble-witness-check`, `sdk-python`, `sdk-bun`, and `sdk-go`.

#### Scenario: LABI-CASE-03 5-verifier differential fuzzer reaches 0 divergences across 250 cases

- GIVEN the 45-strategy differential fuzz generator at `--seed 53 --cases 250`
- WHEN `cargo xtask diff-fuzz-5-verifiers --seed 53 --cases 250` runs
- THEN all 5 verifiers agree on 250/250 cases with `0` divergences
