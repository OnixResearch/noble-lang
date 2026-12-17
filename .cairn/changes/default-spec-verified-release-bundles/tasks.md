## Phase 1: Per-Symbol, Per-Slice `NLD1` Proof Bundle Generation

- [x] [serial] Emit compact `NLD1` binary Merkle-delta proof bundles (`translation + signed-stack entry non-vacuity + pinned spec equality`) for all 14 `libnoble_crypto.npkg` symbols, all `libnoble_parse.npkg` symbols, and all `x86_64` + `aarch64` slices of `libnoble_crypto_fat.npkg`. r[RELDEF-BUNDLE-01]
- [ ] [serial] Verify every bundled `.nld1` replays in `< 5 ms` via mechanized `#![no_std]` `NoStdLeanKernel` AND passes hosted triple-kernel replay (`nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid`) in `nix flake check --offline`. r[RELDEF-BUNDLE-01]

## Phase 2: Default `spec_verified` Admission & Dev-Key Firewall

- [x] [serial] Make live `#![no_std]` `NLD1` `spec_verified` replay the default in `noble-witness-check`, `noble-embed`, and `tools/noble-release/verify-and-run.sh`, requiring explicit opt-in `--allow-unreplayed-auth-only` for non-replayed auth (`E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`). r[RELDEF-DEFAULT-01]
- [x] [serial] Add fail-closed `DEV_CI_LMS_PUBKEY_BLAKE3` rejection (`E_RELEASE_DEV_KEY_FORBIDDEN`) in release profiles, wire air-gapped `H10×H10` root ceremony + keyless v2 pins, and validate full clean-room consumer bundle (positive execution + `.npkg` tamper + `.nld1` tamper + missing-symbol refusal + dev-key refusal). r[RELDEF-KEYS-01]
