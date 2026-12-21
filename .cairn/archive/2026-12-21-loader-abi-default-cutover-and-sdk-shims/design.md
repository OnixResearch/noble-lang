## Architecture & Trust Boundaries

1. **One Verified Parser for Every Language:** `tools/noble-verify-abi` is the sole container/signature/proof verifier for C, Python, Bun, and Go. Each SDK retains only ~50–100 lines of FFI binding + OS memory-protection (`mmap(RW)` -> `memcpy` -> `noble_abi_verify_*` -> `mprotect(RX)`), with zero hand-rolled ELF/`.npkg`/`.nsto`/LMS/BLAKE3 parsing.
2. **Freestanding Bare-Metal Escape Hatch Preserved:** `tools/noble-pack/include/noble_npkg_core.h` remains strictly zero-POSIX freestanding C99 for bare-metal targets (checked by `check-zero-posix` Gate 4), while host `noble_npkg.h` delegates unconditionally to `libnoble_verify_abi`.
3. **Zero-Divergence Differential Fuzzing:** Aligns `v1_witness_default` / `v1_witness_bundle_pin` validation semantics across `noble-witness-check`, `noble-verify-core`, and the ABI-backed Python/Bun/Go SDKs so all 5 agree on 100% of accept/reject decisions.
