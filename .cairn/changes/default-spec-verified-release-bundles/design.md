# Design: Default `spec_verified` Consumer Release Bundles with `< 5 ms` `NLD1` Replay

## 1. Grounded Baseline (`bf6643e3`, 2026-12-17)

- Consumer release tarball (`tools/noble-release/`, `examples/ff-consumer-demo/`) ships 14-symbol `libnoble_crypto.npkg` authenticated by CI dev LMS keys (`pins/dev-ci-lms-pubkey.json`) or keyless v2 pins (`authenticated_unreplayed`, `admitted: false`).
- `#![no_std]` `NLD1` binary Merkle-delta replay (`crates/noble-verify-core/src/lean_kernel_nostd.rs`) runs in `1.158 ms` median (`200.4×` smaller wire than text NDJSON) with zero Nix/Lean/`bwrap` dependencies on the consumer machine.

## 2. Consumer Release Bundle Layout & Default Verification Flow

```text
  noble-v1.0-<arch>-linux-consumer.tar.gz
    ├── BLAKE3SUMS
    ├── lib/
    │   ├── libnoble_crypto.npkg              (14 symbols, x86_64)
    │   ├── libnoble_crypto_fat.npkg          (x86_64 + aarch64 slices)
    │   └── libnoble_parse.npkg               (UTF-8, HTTP/1.1, DNS, DER, CBOR)
    ├── proofs/
    │   ├── base-checkpoint.nld1              (pinned BaseEnvCheckpoint)
    │   └── <lib>/<isa>/<symbol>.nld1         (compact per-symbol translation + entry + spec delta)
    ├── pins/
    │   ├── spec-pins.json                    (noble-pinned-spec-manifest/v2 exact-code pins)
    │   └── root-h10x10-pubkey.json           (air-gapped SP 800-208 root; ZERO dev-ci keys)
    └── bin/noble-witness-check               (default: live #![no_std] NLD1 spec_verified replay)
```

### 2.1 Fail-Closed Default Admission Rules
1. **Complete symbol & slice coverage:** Missing `.nld1` for any exported symbol or ISA slice fails closed (`E_RELEASE_MISSING_SPEC_VERIFIED`); `compilation_verified` alone or cross-slice credit transfer is rejected.
2. **No silent downgrade:** `noble-witness-check verify-npkg --release` and `noble-embed` require `spec_verified` by default; `authenticated_unreplayed` requires explicit `--allow-unreplayed-auth-only` and stamps `admitted: false`.
3. **Dev-key firewall:** Compiled-in `DEV_CI_LMS_PUBKEY_BLAKE3` denylist rejects CI dev keys in `--release` mode (`E_RELEASE_DEV_KEY_FORBIDDEN`).
4. **Clean-room consumer test:** Verified in an offline clean-room container (`Dockerfile.verifier` / `cargo xtask build-consumer-bundle`) with zero Nix, zero Lean, and zero Rust compiler installed—checking positive live execution + 1-bit `.npkg` tamper + 1-bit `.nld1` proof tamper + 1-symbol missing-proof refusal + dev-key refusal.
