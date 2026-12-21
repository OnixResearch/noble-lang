# Mandatory embedded `NLD1` `spec_verified` proofs in `.npkg` v3

## ADDED Requirements

### Requirement: NPKGV3-WIRE-01
r[NPKGV3-WIRE-01]

Verus-verified `npkg_header_core.rs` and `#![no_std]` `noble-verify-core` MUST define `.npkg` v3 with a mandatory embedded `NLD1` proof-delta table in 1-to-1 bijection with every `(isa_slice, exported_symbol)`, failing closed (`E_NPKG_V3_MISSING_EMBEDDED_NLD1`) on any missing, truncated, out-of-bounds, or unmapped proof entry.

#### Scenario: NPKGV3-CASE-01 signature-only v3 container without embedded NLD1 deltas is structurally invalid

- GIVEN an `.npkg` v3 container with valid SP 800-208 LMS/HSS signature over 14 symbols but 1 symbol's `NLD1` delta omitted or zero-length
- WHEN parsed by Verus-verified `npkg_header_core` and `noble-verify-core`
- THEN parsing fails closed with `E_NPKG_V3_MISSING_EMBEDDED_NLD1` before any executable page mapping occurs

### Requirement: NPKGV3-LOADER-01
r[NPKGV3-LOADER-01]

Every production loader (`libnoble_verify_abi`, `noble-witness-check`, `noble-embed`, `noble-execd`, and C/Python/Bun/Go SDKs) MUST replay every embedded `NLD1` delta through `#![no_std]` `NoStdLeanKernel` at `VerificationDepth::SpecVerified` against the consumer's expected `spec_id` and exact mapped RX bytes before calling `mprotect(PROT_READ | PROT_EXEC)`, rejecting even a validly signed compromised-key forgery fail-closed.

#### Scenario: NPKGV3-CASE-02 compromised-key validly signed malicious .npkg v3 rejected before mprotect(RX)

- GIVEN an attacker possessing the valid LMS/HSS signing key who signs a modified `.npkg` v3 whose x86-64 bytes deviate by 1 instruction from `spec_id`
- WHEN loaded via `libnoble_verify_abi`, `noble-witness-check`, or `noble-execd`
- THEN `#![no_std]` `NoStdLeanKernel` rejects the embedded `NLD1` proof fail-closed and `mprotect(RX)` is never invoked

### Requirement: NPKGV3-PACK-01
r[NPKGV3-PACK-01]

`noble-pack` and `noble build` MUST require a frozen `spec_id` + verified `NLD1` proof delta for every exported symbol and emit `.npkg` v3 by default, while production loaders reject legacy unreplayed v1/v2 containers fail-closed (`E_NPKG_LEGACY_UNREPLAYED_RETIRED`).

#### Scenario: NPKGV3-CASE-03 noble-pack refuses to package an unproved symbol and legacy v1/v2 unreplayed fails closed

- GIVEN an unproved `.o` slice lacking an `NLD1` delta (and a legacy v1 signature-only `.npkg`)
- WHEN passed to `noble-pack` (and to a production loader)
- THEN `noble-pack` refuses to emit an `.npkg` v3 and the production loader rejects the legacy unreplayed container with `E_NPKG_LEGACY_UNREPLAYED_RETIRED`
