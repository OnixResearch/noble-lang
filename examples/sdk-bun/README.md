# Noble `.npkg` Zero-Dependency Bun TypeScript Consumer SDK (`examples/sdk-bun`)

Zero-dependency Bun TypeScript SDK (built-in pure-TS BLAKE3-256 + `libnoble_verify_abi` FFI bridge) implementing:
- **First-class admitted `.npkg` v3 loading (`openAdmittedNpkg` & `admitNpkgV3`)** delegating exclusively to `libnoble_verify_abi` (`noble_npkg_open_admitted_v3` / `noble_stdlib_admit_npkg_v3`): unconditional `#![no_std]` `NoStdLeanKernel` CIC replay, mandatory consumer statements & exact code-byte bindings, production SP 800-208 LMS/HSS custody + `DEV_CI_LMS_PUBKEY_BLAKE3` firewall, and OS W^X RX sealing strictly inside the single Rust `SealPermit` + `OsExecMemoryPort` choke point.
- **Pure-TS legacy container verification** (`.npkg` v1/v2 + `NFAT` multi-ISA slice selection + `noble-pinned-spec-manifest/v2` keyless pin authentication).

## Honest Trust Boundary
- **`openAdmittedNpkg` / `admitNpkgV3`:** `trustLevel: "spec_verified_nld1"`, `admitted: true`, `leanProofReplayed: true`. Fails closed on any unadmitted, legacy v1/v2, keyless, tampered, or dev-key package.
- **Legacy `verifyWithPinnedManifest`:** `trustLevel: "authenticated_pinned_code"`, `leanProofReplayed: false` — container/pin integrity only, zero proof replay, zero executable memory mapping in TypeScript.

## Run Tests
```sh
cargo build --offline --manifest-path tools/noble-verify-abi/Cargo.toml --lib
bun test examples/sdk-bun/noble_npkg.test.ts
```
