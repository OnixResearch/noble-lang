# Complete translation validation, closed-form fuel, and corpus closure

## ADDED Requirements

### Requirement: NATVAL-DEC-01
r[NATVAL-DEC-01]

`NobleRegionMachine`, `NobleNativeSym`, and `NobleNativeRefine.validate` MUST decode `64/64` kernels emitted by `noble-lower`'s superopt and regalloc backends (including `imul imm32`, `rol`, 32-bit ALU, AVX2 lane ops, and `bswap`), validate big-endian `loadBE`/`storeBE` memory accesses, and compositionally validate linked `call_sw` sites against verified callee contracts without inlining callees.

#### Scenario: NATVAL-CASE-01 big-endian and linked `call_sw` translation validation

- GIVEN compiled `kv_slot_commit.nssa` (big-endian `loadBE`/`storeBE` with `bswap`) and `kv_batch_apply.nssa` (invoking `kv_slot_commit` via `call_sw`)
- WHEN validated by `NobleNativeRefine.validate` and replayed under Lean 4.35 + `nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid`
- THEN `validate` returns `true` for both images and `validateBound_run` produces a composed linked refinement theorem with zero hand-written per-instruction binary lemmas

### Requirement: NATVAL-FUEL-01
r[NATVAL-FUEL-01]

`NobleNativeRefine.validateBound_run` MUST establish a closed-form derived resource bound (`ResourceUnit::InclusiveNativeInstructions`) rather than an existential `∃ N` fuel witness, and benchmark kernels promoted as verified (`literal_find`, `levenshtein_scalar`, regalloc/superopt Myers) MUST prove full functional specification equivalence rather than memory-safety-only theorems.

#### Scenario: NATVAL-CASE-02 literal_find first-match and scalar Levenshtein native proofs

- GIVEN `NobleLitFindComplete.lean` and `NobleScalarLevComplete.lean` bound to their rebuilt ELF executable segments
- WHEN replayed by `workflows/noble-regmyers-native.ncl` under triple-kernel Lean 4.35
- THEN `literal_find` proves exact `firstMatchIndex` equality within a closed-form bound and `levenshtein_scalar` proves minimum unit-cost edit distance equality within a closed-form bound

### Requirement: NATVAL-CORPUS-01
r[NATVAL-CORPUS-01]

Every valid (non-must-reject) `.nssa` kernel in `kernels/` MUST achieve pinned triple-kernel verification (`lean4.35+nanoda-8MB+con-ron+leanchecker-paranoid`) with `0` resource-skipped kernels (`keccak_f1600`, `lms_verify`, `mcp_json_egress_gatekeeper`, `http1_req_parse` all verified under strict `8,388,608 B` `nanoda_bin` stack), while every declared must-reject control in `verification/baseline-manifest.json` MUST fail closed with its exact `E_*` error code.

#### Scenario: NATVAL-CASE-03 zero resource skips across the 76-kernel corpus

- GIVEN the full 76-kernel corpus executed through `workflows/noble-corpus-pcc.ncl`
- WHEN audited under strict `ulimit -s 8192` `nanoda_bin`, `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`
- THEN `resource_skips` is empty, all positive kernels pass pinned release verification, and all `6` must-reject negative controls fail closed with exact expected error codes
