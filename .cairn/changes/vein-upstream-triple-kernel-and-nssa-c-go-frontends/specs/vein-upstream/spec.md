# Upstream `vein` triple-kernel verifier mode and `.nssa`/`c`/`go` frontends with Noble cutover

## ADDED Requirements

### Requirement: VEINUP-TK-01
r[VEINUP-TK-01]

Upstream `OnixResearch/vein` (`vein-cli`) MUST implement `--verify-triple-kernel` executing `lean` + `leanexport` + `nanoda_bin` (strict 8 MiB stack) + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh` and failing closed on any axiom outside `[propext, Classical.choice, Quot.sound]`.

#### Scenario: VEINUP-CASE-01 vein --verify-triple-kernel accepts pure-kernel EquivCerts.lean and rejects bv_decide/sorry

- GIVEN a pure-kernel Vein-emitted `EquivCerts.lean` and a negative fixture containing `bv_decide` or `sorry`
- WHEN checked with `vein --verify-triple-kernel`
- THEN the pure-kernel certificate passes all 3 independent kernels under 8 MiB stack while the `bv_decide`/`sorry` fixture fails closed

### Requirement: VEINUP-LANG-01
r[VEINUP-LANG-01]

Upstream `OnixResearch/vein` (`vein-core/src/lang/`) MUST provide total, zero-I/O, `#![forbid(unsafe_code)]` frontends for `nssa`, `c`, and `go` supporting similarity matching, `--blocks`, `--check-schema-drift`, and `--build-fleet-index`.

#### Scenario: VEINUP-CASE-02 vein detects cross-language schema drift across Rust, C, Python, TS, and Go SDKs

- GIVEN Noble's `.npkg` header definitions across `noble-pcc-elf-core` (Rust), `noble_npkg_core.h` (C), `sdk-python`, `sdk-bun` (TS), and `sdk-go` (Go) with 1 field mutated in `sdk-go` or `noble_npkg_core.h`
- WHEN `vein --lang rust,c,py,ts,go --check-schema-drift --fail-on-schema-drift` runs
- THEN Vein reports exact cross-language schema drift on the mutated C/Go definition and exits non-zero

### Requirement: VEINUP-NOBLE-01
r[VEINUP-NOBLE-01]

Noble MUST update its pinned `vein` flake input and Lattice workflows (`noble-vein-audit.ncl`, `noble-vein-proof-index.ncl`) to enforce `--verify-triple-kernel` and full `--lang all` (`nssa,c,go` included), with `.nssa` `@inv` template retrieval wired for VCGen.

#### Scenario: VEINUP-CASE-03 Noble workflows run full 10-language Vein scan and triple-kernel cert check

- GIVEN Noble's updated `flake.nix` and `workflows/noble-vein-{audit,proof-index}.ncl`
- WHEN `lattice import --check` and a live Vein scan over Noble's `.nssa` + Rust + C + Go + Python + TS + Lean + Nickel files execute
- THEN all 10 languages index cleanly, triple-kernel verification passes on emitted certs, and `check-tcb-hygiene` (`14/14`) stays green
