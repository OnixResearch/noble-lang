## Why

Today, a consumer unpacking `noble-v0.1-alpha-x86_64-linux-consumer.tar.gz` gets cryptographic authentication (`authenticated_unreplayed`, signed with CI dev LMS keys `pins/dev-ci-lms-pubkey.json`), **not** live consumer-replayed behavioral proof (`spec_verified`). To turn Noble's formal proofs into the default consumer security boundary:

1. **Every shipped symbol & slice must carry its own `NLD1` delta proof bundle by default:** `libnoble_crypto.npkg` (14/14 symbols), `libnoble_parse.npkg` (UTF-8, HTTP/1.1, DNS, ASN.1 DER, CBOR), and `libnoble_crypto_fat.npkg` (`x86_64` + `aarch64` slices) must embed or ship sidecar compact `NLD1` binary Merkle-delta proofs (`< 5 ms` standalone `#![no_std]` replay via `NoStdLeanKernel`) discharging consumer-reconstructed translation + signed-stack entry non-vacuity + pinned behavioral `spec_id` equality for **every** exported symbol and ISA slice.
2. **Default loader admission must require `spec_verified`:** `verify-and-run.sh`, `noble_npkg.h` (backed by `libnoble_verify_abi`), `noble-witness-check verify-npkg`, and `noble-embed` must default to enforcing `spec_verified` via `< 5 ms` `NLD1` replay (requiring an explicit opt-in `--allow-unreplayed-auth-only` flag to downgrade to `authenticated_unreplayed`).
3. **Production key custody replaces CI dev keys:** Release bundles must reject CI dev keys (`dev-ci-lms-pubkey.json`) fail-closed in production profiles, requiring either an air-gapped SP 800-208 `H10×H10` root ceremony (`tools/noble-human-signer/`) or keyless `noble-pinned-spec-manifest/v2` exact-code pins obtained out-of-band.

## What Changes

- Package compact `NLD1` binary Merkle-delta proof bundles alongside `libnoble_crypto.npkg` (14/14 symbols), `libnoble_parse.npkg`, and `libnoble_crypto_fat.npkg` (`x86_64` + `aarch64`), verified end-to-end by consumer-owned `certify_npkg_store_world` / `NoStdLeanKernel` (`< 5 ms` per symbol, zero Nix/Lean required on the consumer host). r[RELDEF-BUNDLE-01]
- Make live `#![no_std]` `NLD1` `spec_verified` replay the default admission path across `noble-witness-check`, `noble-embed`, and `tools/noble-release/`, gating any fallback to `authenticated_unreplayed` behind an explicit non-default opt-in flag (`E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`). r[RELDEF-DEFAULT-01]
- Enforce fail-closed rejection of CI dev LMS public keys in production release profiles (`E_RELEASE_DEV_KEY_FORBIDDEN`), requiring either an air-gapped `H10×H10` SP 800-208 trust root or keyless `noble-pinned-spec-manifest/v2` pins, and wire zero-reproof caller preservation (`caller_admitted_under_tighter_callee`) into bundle upgrade validation. r[RELDEF-KEYS-01]

## Impact

Eliminates the gap between "authenticated alpha tarball" and "default proof-carrying consumer release": consumers verify behavioral `spec_verified` proofs on every shipped symbol in milliseconds with zero Nix, zero Lean toolchain, and zero compiler trust.
