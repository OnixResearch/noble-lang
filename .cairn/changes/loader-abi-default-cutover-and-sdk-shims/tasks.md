## Phase 1: Export `NLD1` Replay in `libnoble_verify_abi`

- [ ] [serial] Add `noble_abi_verify_npkg_nld1` (backed by Verus-verified `noble-pcc-elf-core` + `#![no_std]` `NoStdLeanKernel`) to `tools/noble-verify-abi/` with C-ABI positive and 1-bit tamper negative tests. r[LABI-NLD1-01]

## Phase 2: Unconditional Default Cutover & Legacy Parser Deletion

- [ ] [serial] Make `libnoble_verify_abi` the unconditional default in `tools/noble-pack/include/noble_npkg.h` and `examples/sdk-{python,bun,go}/`, deleting duplicate hand-written parsers down to thin `mmap -> verify -> mprotect` shims while keeping `check-zero-posix` (`7/7`) green. r[LABI-CUTOVER-01]

## Phase 3: 0-Divergence 5-Verifier Differential Fuzz Closure

- [ ] [serial] Reconcile `noble-witness-check` pin-requirement handling across `v1_witness_*` fuzz strategies so `cargo xtask diff-fuzz-5-verifiers --seed 53 --cases 250`, `generate-npkg-fixtures --check`, and `generate-nsto-fixtures --check` all pass with `0` divergences. r[LABI-DIFFFUZZ-01]
