# Noble `.npkg` Go Consumer SDK (`examples/sdk-go`)

Zero-dependency Go package (`package noblenpkg`) implementing:
- **First-class admitted `.npkg` v3 loading (`OpenAdmitted` & `AdmitNpkgV3`)** via `libnoble_verify_abi` (`noble_npkg_open_admitted_v3` / `noble_stdlib_admit_npkg_v3`): unconditional `#![no_std]` `NoStdLeanKernel` CIC replay, mandatory consumer statements & exact code-byte bindings, production SP 800-208 LMS/HSS custody + `DEV_CI_LMS_PUBKEY_BLAKE3` firewall, and OS W^X RX sealing strictly inside the single Rust `SealPermit` + `OsExecMemoryPort` choke point (zero executable memory mapping in Go).
- **Pure-Go legacy container verification** (BLAKE3-256 + `.npkg` v1/v2 + `NFAT` multi-ISA slices + `noble-pinned-spec-manifest/v2` keyless pin authentication).

## Honest Trust Boundary
- **`OpenAdmitted` / `AdmitNpkgV3`:** `TrustLevel: "spec_verified_nld1"`, `Admitted: true`, `LeanProofReplayed: true`. Fails closed on any unadmitted, legacy v1/v2, keyless, tampered, or dev-key package.
- **Legacy `VerifyWithPinnedManifest`:** `TrustLevel: "authenticated_pinned_code"`, `LeanProofReplayed: false` — container/pin integrity only, zero proof replay, zero executable mapping.

## Run Tests
```sh
cargo build --offline --manifest-path tools/noble-verify-abi/Cargo.toml --lib
cd examples/sdk-go && go test -v ./...
```
