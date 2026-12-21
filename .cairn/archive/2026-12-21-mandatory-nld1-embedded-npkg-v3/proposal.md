## Why

Even with `spec_verified` set as the default loader policy (`default-spec-verified-release-bundles`), `.npkg` v1/v2 containers still allow a signature-only (`authenticated_unreplayed`) container to exist on disk with zero embedded proofs — meaning a compromised LMS/HSS signing key or a misconfigured caller passing an opt-out flag can still execute unproved machine bytes. Because Noble's Verus-backed `#![no_std]` `NoStdLeanKernel` now replays compact `NLD1` binary Merkle-delta proofs in `~1.2 ms` per symbol (`~17 ms` cold load for a 14-symbol library, `0 ns` per call after `mprotect(RX)`), **every `.npkg` container can structurally require embedded per-symbol, per-ISA-slice `NLD1` `spec_verified` proofs on the wire**, making an unverified `.npkg` structurally unrepresentable.

## What Changes

- Specify and Verus-verify the **`.npkg` v3 wire format** (`crates/noble-pcc-elf-core/src/npkg_header_core.rs` + `crates/noble-verify-core/src/npkg_core.rs`) mandating an embedded `NLD1` proof-delta table with a 1-to-1 entry for **every `(isa_slice, exported_symbol)`** bound to `(spec_id, contract_id, abi_id, artifact_blake3, stack_bound)`; structurally reject any `.npkg` v3 missing a proof delta (`E_NPKG_V3_MISSING_EMBEDDED_NLD1`) or lacking `VerificationDepth::SpecVerified` (`E_NPKG_V3_UNVERIFIED_FORBIDDEN`). r[NPKGV3-WIRE-01]
- Enforce unconditional `#![no_std]` `NoStdLeanKernel` replay of every embedded `NLD1` delta before `mprotect(PROT_READ | PROT_EXEC)` across **all** admission paths (`libnoble_verify_abi`, `noble-witness-check`, `noble-embed`, `noble-execd`, `noble-pack`, and C/Python/Bun/Go SDKs), demoting SP 800-208 LMS/HSS signatures strictly to publisher identity / freshness / revocation (even a validly signed forged binary with a compromised key MUST fail closed!). r[NPKGV3-LOADER-01]
- Require `noble-pack` and `noble build` to emit `.npkg` v3 exclusively (requiring a frozen `spec_id` via `@type`/`@pre`/`@post`/`@inv` VCGen + `vc_cert_solver -> NLD1` or a mechanized Lean `spec_id` theorem), while retiring v1/v2 signature-only execution from production loaders (`E_NPKG_LEGACY_UNREPLAYED_RETIRED`). r[NPKGV3-PACK-01]

## Impact

Makes "unverified `.npkg`" structurally impossible at the container wire format level: every executable `.npkg` carries its own self-contained `< 5 ms`/symbol `NLD1` proof replayed live before `mprotect(RX)` with zero Lean, zero Nix, zero compiler trust, and zero key-compromise forgeability.
