# 357-byte `hex0`-rooted `stage0-posix` independent proof checker

## ADDED Requirements

### Requirement: STG0-BOOT-01
r[STG0-BOOT-01]

The `stage0-nld1-check` verifier binary MUST bootstrap reproducibly and offline from a BLAKE3-pinned `oriansj/stage0-posix` `hex0` seed (`<= 512` bytes, human-auditable hex) through `M2-Planet` with zero precompiled `gcc`, `clang`, `LLVM`, `rustc`, or `Lean` binaries present in the build sandbox.

#### Scenario: STG0-CASE-01 zero-compiler full-source bootstrap from 357-byte hex0 seed

- GIVEN the pinned `stage0-posix` source tree and `tools/noble-stage0-checker/*.c` in an offline sandbox with no `gcc`, `clang`, `rustc`, or `lean` on `PATH`
- WHEN `workflows/noble-stage0-checker.ncl` runs `bootstrap_stage0_seed` and `build_stage0_checker`
- THEN `stage0-nld1-check` builds deterministically with a reproducible BLAKE3 digest rooted strictly in the audited `hex0` seed

### Requirement: STG0-CHECK-01
r[STG0-CHECK-01]

`tools/noble-stage0-checker/` MUST remain a minimal, bounded-memory `M2-Planet` C implementation (`<= 4,000` LOC, zero external library dependencies, zero unbounded recursion, explicit fuel limits) implementing BLAKE3-256, `.npkg`/`.nsto` container/pin checks, `NLD1` Merkle-delta pinning (`OPTB_BASE_DECL_DIGEST_DOMAIN`), and the `LeanExportCicSpec` CIC typechecker.

#### Scenario: STG0-CASE-02 stage0 checker rejects all CIC and container exploit fixtures

- GIVEN all `46` `.npkg` conformance vectors, all `40` `.nsto` conformance vectors, and the full CIC exploit suite (negative occurrence, empty `Eq.ctors`, parametric `Prop` spoof, forged `num_nested`, unpinned `Nat`/`String`, forged axiom, `NLD1` shadowing)
- WHEN evaluated by the `hex0`-bootstrapped `stage0-nld1-check` binary
- THEN every exploit is rejected fail-closed and every valid vector/proof is accepted identically to `NoStdLeanKernel`
