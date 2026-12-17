## Architecture & Trust Boundaries

1. **Strict Rising-Tide Execution (Zero Local Workarounds):** All `--verify-triple-kernel` and `nssa`/`c`/`go` frontend code MUST land upstream in `OnixResearch/vein` (under a narrow Kiln claim on `OnixResearch/vein`) with full `cargo test --all-targets`, `cargo clippy --all-targets -- -D warnings`, and `nix flake check` passing before updating Noble's flake pin.
2. **Pure Zero-I/O `vein-core` Preserved:** `vein-core/src/lang/{nssa,c,go}.rs` strictly obey `vein-core`'s zero-I/O, `#![forbid(unsafe_code)]`, zero-`#[allow]` invariants, deterministic `BTreeMap`/`BTreeSet` ordering, and `--check-schema-drift` integration.
3. **Strict 8 MiB `nanoda_bin` Enforcement:** `--verify-triple-kernel` runs `nanoda_bin` under `prlimit --stack=8388608` (matching `AGENTS.md §4`), `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`, rejecting `bv_decide` / `Lean.ofReduceBool` / `sorryAx` fail-closed.
