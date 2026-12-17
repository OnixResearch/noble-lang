# Read-only untrusted human syntax viewer (`noble view`) over canonical `.nssa`

## ADDED Requirements

### Requirement: NVIEW-RENDER-01
r[NVIEW-RENDER-01]

`noble view <file.nssa> --style rust|c` MUST deterministically project canonical `.nssa` functions, refinement aliases, `@pre`/`@post`/`@inv` contracts, and read-only/writable buffer permissions into human-readable Rust-like or C-like syntax annotated with `ssa_blake3`.

#### Scenario: NVIEW-CASE-01 rendering corpus kernels produces deterministic readable views

- GIVEN canonical `.nssa` kernels (`resp_reply_format.nssa`, `noble_mem_zero.nssa`, `kv_slot_commit.nssa`)
- WHEN `noble view <file> --style rust` and `--style c` execute
- THEN output is deterministic, displays all refinement/contract annotations and `ssa_blake3` faithfully, and succeeds on 100% of valid `.nssa` corpus files

### Requirement: NVIEW-TCB-01
r[NVIEW-TCB-01]

The human syntax viewer MUST be strictly read-only, live outside all TCB crates (`noble-pcc*`, `noble-verify-core`, `noble-ssa-ast`), NEVER accept rendered Rust/C syntax as compiler/verifier input, and emit an explicit `NON_AUTHORITATIVE_VIEW_ONLY` header banner.

#### Scenario: NVIEW-CASE-02 rendered output refused as input to noble build or verifier

- GIVEN the output of `noble view foo.nssa --style rust` saved to a file
- WHEN passed to `noble build` or `noble-witness-check`
- THEN the toolchain rejects it fail-closed because only canonical `.nssa` is accepted
