# Default `spec_verified` consumer release bundles with `< 5 ms` `NLD1` replay

## ADDED Requirements

### Requirement: RELDEF-BUNDLE-01
r[RELDEF-BUNDLE-01]

Every release consumer bundle (`libnoble_crypto.npkg`, `libnoble_parse.npkg`, `libnoble_crypto_fat.npkg`) MUST ship compact `NLD1` binary Merkle-delta proofs for 100% of exported symbols and 100% of included ISA slices discharging consumer-reconstructed translation, signed-stack entry non-vacuity, and pinned behavioral `spec_id` equality within `< 5 ms` per symbol under mechanized `#![no_std]` `NoStdLeanKernel`.

#### Scenario: RELDEF-CASE-01 clean-room zero-Lean consumer verifies all 14 crypto symbols at `spec_verified`

- GIVEN the clean-room consumer release tarball in an environment with zero Nix, zero Lean, and zero Rust compiler
- WHEN `./verify-and-run.sh` runs `noble-witness-check verify-npkg --release`
- THEN all 14 symbols pass live `#![no_std]` `NLD1` `spec_verified` replay in `< 5 ms` each before `mprotect(PROT_READ|PROT_EXEC)`, while a 1-bit flip in either `.npkg` or `.nld1` or withholding 1 symbol's `.nld1` fails closed

### Requirement: RELDEF-DEFAULT-01
r[RELDEF-DEFAULT-01]

Release admission APIs (`noble-witness-check verify-npkg --release`, `noble-embed`) MUST default to requiring live `spec_verified` replay and MUST reject `authenticated_unreplayed` fail-closed (`E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`) unless an explicit non-default opt-in flag is provided (which MUST record `admitted: false`).

#### Scenario: RELDEF-CASE-02 signed-only bundle refused by default release verifier

- GIVEN a validly SP 800-208 LMS-signed `.npkg` without accompanying `.nld1` proof deltas
- WHEN passed to `noble-witness-check verify-npkg --release`
- THEN admission fails closed with `E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`

### Requirement: RELDEF-KEYS-01
r[RELDEF-KEYS-01]

Production release profiles MUST fail closed (`E_RELEASE_DEV_KEY_FORBIDDEN`) if presented with CI development LMS keys (`pins/dev-ci-lms-pubkey.json`), accepting only air-gapped SP 800-208 `H10×H10` root keys or out-of-band keyless `noble-pinned-spec-manifest/v2` exact-code pins.

#### Scenario: RELDEF-CASE-03 CI dev LMS key rejected in production release profile

- GIVEN a bundle signed by `pins/dev-ci-lms-pubkey.json`
- WHEN verified under `--release` mode
- THEN the verifier rejects it fail-closed with `E_RELEASE_DEV_KEY_FORBIDDEN`
