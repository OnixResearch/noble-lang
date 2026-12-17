## Phase 1: Upstream `OnixResearch/vein` `--verify-triple-kernel`

- [ ] [serial] Under a narrow Kiln claim on `OnixResearch/vein`, implement `--verify-triple-kernel` (`nanoda_bin` strict 8 MiB stack + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh` + 3-axiom hard error) with positive + `sorry`/`bv_decide` negative tests; pass `cargo test --all-targets`, `cargo clippy --all-targets -- -D warnings`, and `nix flake check`. r[VEINUP-TK-01]

## Phase 2: Upstream `OnixResearch/vein` `nssa`, `c`, and `go` Frontends

- [ ] [parallel] Under a narrow Kiln claim on `OnixResearch/vein`, implement zero-I/O `vein-core/src/lang/{nssa,c,go}.rs` frontends with schema-drift, `--blocks`, and `--build-fleet-index` support + proptest/E2E regression tests; merge to `OnixResearch/vein` `main`. r[VEINUP-LANG-01]

## Phase 3: Noble Consumer Cutover

- [ ] [serial] Bump Noble's pinned `vein` flake input, enable `--verify-triple-kernel` and `--lang all` (`nssa,c,go` included) in `workflows/noble-vein-{audit,proof-index}.ncl`, and verify end-to-end 5-SDK schema-drift checking + `.nssa` `@inv` retrieval. r[VEINUP-NOBLE-01]
