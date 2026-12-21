## Why

Building, certifying, packaging, and executing a verified `.nssa` module today requires chaining multiple low-level binaries (`noble-spec-dossier`, `noble-lower`, `noble-pcc`, `noble-pack`, `noble-witness-check`, and custom shell/Lattice invocations). A real developer workflow needs a single cohesive `noble` CLI (`noble build`, `noble verify`, `noble pack`, `noble run`) that makes `spec_verified` proof-carrying artifacts the zero-friction default without sacrificing consumer-owned TCB separation.

## What Changes

- Deliver a unified `noble` CLI subcommand surface (`noble build`, `noble verify`, `noble pack`, `noble run`, `noble inspect`) in `crates/noble-tools` orchestrating dossier lookup, untrusted `noble-lower` compilation, consumer-owned `noble-pcc` / `NoStdLeanKernel` certification, and `.npkg`/`.nsto` packaging behind a single deterministic entry point. r[NCLI-UX-01]
- Wire content-addressed incremental build/proof caching keyed by 4-layer BLAKE3 identity (`spec_id`, `contract_id`, `abi_id`, `artifact_blake3`) with verified early-cutoff (`text_early_cutoff`, `caller_admitted_under_tighter_callee`) so unchanged specs or tighter callees skip redundant proof replay while preserving fail-closed TCB isolation. r[NCLI-CACHE-01]
- Enforce `spec_verified` admission by default in `noble verify` and `noble run` (failing closed with `E_NCLI_UNVERIFIED_EXEC_FORBIDDEN` on unsigned or `compilation_verified`-only artifacts unless an explicit diagnostic flag is passed that marks `admitted: false`). r[NCLI-DEFAULT-01]

## Impact

Turns Noble from an expert multi-tool research pipeline into a single-command verified systems toolchain where `spec_verified` execution is faster and easier than bypassing verification.
