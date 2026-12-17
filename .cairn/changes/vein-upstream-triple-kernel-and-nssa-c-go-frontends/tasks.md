## Phase 1: Upstream `OnixResearch/vein` `--verify-triple-kernel`

- [x] [serial] Under a narrow Kiln claim on `OnixResearch/vein` (fence `5324`, commit `e333903612c8b976c73a06cf9697a869fe62ae9d`), implement `--verify-triple-kernel` (`nanoda_bin` strict 8 MiB stack + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh` + 3-axiom hard error) with positive + `sorry`/`native_decide`/`bv_decide`/custom-`axiom` negative tests; pass `cargo test --offline --all-targets` and `cargo clippy --all-targets --offline -- -D warnings` (0 warnings, 0 failures). r[VEINUP-TK-01]

## Phase 2: Upstream `OnixResearch/vein` `nssa`, `c`, and `go` Frontends

- [x] [parallel] Under a narrow Kiln claim on `OnixResearch/vein` (fence `5324`, commit `e333903612c8b976c73a06cf9697a869fe62ae9d`), implement zero-I/O `vein-core/src/lang/{nssa,c,go}.rs` frontends with schema-drift (including Python dataclasses & TypeScript `readonly`/typed-array alignment), `--blocks` (including `.nssa` `@inv`/`@decreases` templates and `call_sw` `#hash` alpha-normalization), and `--build-fleet-index` support + proptest/E2E regression tests on `OnixResearch/vein` `main`. r[VEINUP-LANG-01]

## Phase 3: Noble Consumer Cutover

- [ ] [serial] Bump Noble's pinned `vein` flake input (left for coordinator), enable `--verify-triple-kernel` and `--lang all` (`nssa,c,go` included) in `workflows/noble-vein-{audit,proof-index}.ncl` (wired & verified with `nickel typecheck` + `lattice import`), and verify end-to-end 5-SDK schema-drift checking + `.nssa` `@inv` retrieval + live `--verify-triple-kernel` on `NobleMemSem.lean` (verified live against upgraded `vein`). r[VEINUP-NOBLE-01]
