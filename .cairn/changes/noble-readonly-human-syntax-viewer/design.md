## Architecture & Trust Boundaries

1. **Strictly One-Way Read-Only Projection:** `noble view` parses canonical `.nssa` using `crates/noble-ssa-ast` and renders a deterministic, pure text projection (`--style rust` or `--style c`) showing structured `for` loops, named refinement types, contract annotations, and explicit linear `World` / buffer permissions (`ro` vs `rw`).
2. **Zero Round-Trip / Zero Surface Frontend:** There is intentionally NO parser from rendered Rust/C views back to `.nssa` (preserving `AGENTS.md §1`'s hard ban on `.ncore`/alternative frontends). Every rendered view prints a header carrying `ssa_blake3` and `NON_AUTHORITATIVE_VIEW_ONLY`.
3. **Zero TCB Dependency:** Implemented strictly in `crates/noble-tools/` (`#![forbid(unsafe_code)]`); zero code added to `noble-pcc`, `noble-pcc-core`, `noble-pcc-elf-core`, or `noble-verify-core`.
