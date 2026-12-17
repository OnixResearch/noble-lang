## Why

Under the **Cross-Repo Rising-Tide Mandate**, two missing capabilities in upstream `OnixResearch/vein` currently prevent Vein from automating 100% of Noble's verification stack:
1. **No `--verify-triple-kernel` mode in `vein-cli`:** Vein's `--verify-lake` checks generated `EquivCerts.lean` / `RustNickelEquivCerts.lean` with `lake`/`lean` only, and `--compiler-lab-audit` delegates to `compiler-lab`; Noble's release policy requires strict 8 MiB `nanoda_bin` + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh` (`⊆ [propext, Classical.choice, Quot.sound]`, `0` native `bv_decide` axioms).
2. **Missing `.nssa`, `c`, and `go` frontends in `vein-core/src/lang/`:** Vein parses `rust`, `verus`, `lean`, `nix`, `nickel`, `python`, and `ts`, leaving Noble's `.nssa` kernels (automated `call_sw` modular chunking and `@inv` VCGen template retrieval), C loader headers (`tools/noble-pack/include/noble_npkg*.h`), and Go SDK (`examples/sdk-go/`) blind to Vein similarity, schema-drift, and proof-template indexing.

## What Changes

- **Upstream `OnixResearch/vein` (`vein-cli`):** Add `--verify-triple-kernel` (accepting pinned `lean`, `leanexport`, `nanoda_bin` under strict `8,388,608 B` stack, `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`, failing closed on any axiom outside `["propext", "Classical.choice", "Quot.sound"]`) with regression tests in `OnixResearch/vein`, then wire it directly into Noble's `workflows/noble-vein-audit.ncl`. r[VEINUP-TK-01]
- **Upstream `OnixResearch/vein` (`vein-core/src/lang/`):** Add total, zero-I/O `#![forbid(unsafe_code)]` frontends for **`nssa`** (alpha-normalized `.nssa` functions, `@pre`/`@post`/`@inv`/`@decreases` annotations, `call_sw` blocks), **`c`** (struct/enum/const/function schemas for `noble_npkg*.h`), and **`go`** (struct/const/func schemas for `examples/sdk-go/`) with unit + proptest suites in `OnixResearch/vein`. r[VEINUP-LANG-01]
- **Noble Consumer Cutover:** Update Noble's pinned `vein` flake input and `.vein.toml` / `workflows/noble-vein-{audit,proof-index}.ncl` to scan `--lang all` (including `nssa,c,go`), run `--verify-triple-kernel` on every Vein-emitted Lean certificate, and feed `.nssa` `@inv` template retrieval into `vcgen-nested-loops-and-invariant-synthesis`. r[VEINUP-NOBLE-01]

## Impact

Closes the Rising-Tide loop between `OnixResearch/vein` and `OnixResearch/noble-lang`: Vein becomes capable of certifying Lean equivalence proofs directly to Noble's 3-kernel TCB bar and analyzing 100% of Noble's languages (Rust, Verus, Lean, Nickel, Nix, Python, TypeScript, `.nssa`, C, and Go).
