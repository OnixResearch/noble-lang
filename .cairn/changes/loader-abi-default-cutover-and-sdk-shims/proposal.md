## Why

Wave 2 introduced `tools/noble-verify-abi/` (`libnoble_verify_abi.so`/`.a`, 86/86 bit-exact parity) as an **opt-in** `-DNOBLE_NPKG_USE_VERIFIED_ABI` path, while `tools/noble-pack/include/noble_npkg.h` and `examples/sdk-{python,bun,go}/` still retain duplicate hand-written parsers in their default code paths. Additionally, `diff-fuzz-5-verifiers` still exhibits 9 pre-existing `E_NPKG_PINNED_STMT_MISSING` divergences between `noble-witness-check` and the other 4 verifiers.

## What Changes

- Make Verus-backed `libnoble_verify_abi` the **unconditional default** across `tools/noble-pack/include/noble_npkg.h` and `examples/sdk-{python,bun,go}/` (deleting duplicate hand-written C/Python/JS/Go `.npkg`/`.nsto`/LMS/BLAKE3 parser code and keeping only minimal `mmap(ANON RW) -> verify -> mprotect(RX)` shims). r[LABI-CUTOVER-01]
- Expose `< 5 ms` `#![no_std]` `NLD1` `spec_verified` replay through the `libnoble_verify_abi` C-ABI surface (`noble_abi_verify_npkg_nld1`) so C, Python, Bun, and Go callers all inherit identical Verus-verified container + CIC proof admission. r[LABI-NLD1-01]
- Resolve the remaining `noble-witness-check` vs `noble-verify-core`/SDK pin-requirement divergences so `cargo xtask diff-fuzz-5-verifiers --seed 53 --cases 250` achieves **250/250 (`0` divergences)** across all 5 verifiers, alongside `generate-npkg-fixtures --check` and `generate-nsto-fixtures --check`. r[LABI-DIFFFUZZ-01]

## Impact

Eliminates multi-language parser drift across 4 host ecosystems, collapsing every language SDK onto a single Verus-verified `#![no_std]` TCB with zero parser duplication.
