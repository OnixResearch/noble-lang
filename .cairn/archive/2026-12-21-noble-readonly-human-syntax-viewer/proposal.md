## Why

`.nssa` is intentionally a minimal, canonical, first-order SSA waist optimized for cheap refinement proofs and AI synthesis — not a high-level human surface syntax (and `AGENTS.md §1` strictly forbids reintroducing `.ncore` or alternative parser frontends into the TCB). However, human reviewers auditing AI-authored `.nssa` kernels, refinement types, and frozen `spec_id` dossiers benefit enormously from reading canonical `.nssa` projected into familiar Rust- or C-like syntax.

## What Changes

- Add a strictly **read-only, untrusted** pretty-printer subcommand (`noble view <file.nssa> --style rust|c|nssa-annotated`) in `crates/noble-tools/` that renders canonical `.nssa` ASTs, `@type` refinements, `@pre`/`@post`/`@inv` contracts, and 4-layer BLAKE3 identities (`spec_id`/`contract_id`) into clean human-readable Rust-like or C-like syntax for code review. r[NVIEW-RENDER-01]
- Enforce a strict one-way architectural firewall (`NVIEW-TCB-01`): `noble view` lives strictly outside the TCB (`crates/noble-tools/`), never compiles or parses rendered Rust/C syntax back into `.nssa`, prints the authoritative `ssa_blake3` / `spec_id` header banner explicitly marking output as `READ-ONLY PROJECTION (NOT AUTHORITATIVE INPUT)`, and is audited by `check-tcb-hygiene` (`0` dependency from `noble-pcc`/`noble-verify-core`/`noble-ssa-ast`). r[NVIEW-TCB-01]

## Impact

Gives human auditors and security reviewers Alien-style readable syntax projections for reviewing AI-written `.nssa` code and frozen dossiers while preserving Noble's pure `.nssa`-only TCB waist with zero surface-frontend complexity.
