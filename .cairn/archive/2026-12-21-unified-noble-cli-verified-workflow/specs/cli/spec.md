# Unified `noble` CLI and single-command `spec_verified` developer workflow

## ADDED Requirements

### Requirement: NCLI-UX-01
r[NCLI-UX-01]

The `noble` CLI MUST provide cohesive `build`, `verify`, `pack`, `run`, and `inspect` subcommands that execute `.nssa` compilation, consumer-owned `spec_verified` certification, and `.npkg`/`.nsto` packaging in a single invocation while keeping untrusted compiler stages strictly isolated from TCB statement construction and receipt minting.

#### Scenario: NCLI-CASE-01 single-command build-and-run of a verified kernel

- GIVEN a clean project directory containing a frozen spec dossier and a valid `.nssa` kernel
- WHEN `noble build` followed by `noble run` is executed
- THEN the CLI compiles the kernel, generates and replays consumer-owned `NLD1` proofs at `spec_verified`, packages a valid `.npkg`, and executes it through verified `mprotect(RX)` admission with zero manual plumbing

### Requirement: NCLI-CACHE-01
r[NCLI-CACHE-01]

Incremental caching in `noble build` MUST key cache entries on `(spec_id, contract_id, abi_id, artifact_blake3, verifier_closure_sha256)`, use verified early-cutoff (`text_early_cutoff`) when semantics are unchanged, and re-verify cached receipts fail-closed against tampered disk entries.

#### Scenario: NCLI-CASE-02 tampered cache entry rejected fail-closed

- GIVEN a populated `.noble-cache/` where 1 byte of a cached `.npkg` or `.nld1` file is corrupted on disk
- WHEN `noble verify` or `noble run` is invoked
- THEN the CLI detects the digest/proof mismatch and fails closed rather than trusting the cached entry

### Requirement: NCLI-DEFAULT-01
r[NCLI-DEFAULT-01]

`noble verify` and `noble run` MUST require `spec_verified` admission by default and fail closed (`E_NCLI_UNVERIFIED_EXEC_FORBIDDEN`) on `authenticated_unreplayed` or `compilation_verified`-only artifacts.

#### Scenario: NCLI-CASE-03 compilation-verified-only artifact refused by default `noble run`

- GIVEN an `.npkg` lacking a behavioral `spec_id` equality proof
- WHEN `noble run <pkg>` is executed without diagnostic overrides
- THEN execution is refused fail-closed with `E_NCLI_UNVERIFIED_EXEC_FORBIDDEN` before any executable page mapping occurs
