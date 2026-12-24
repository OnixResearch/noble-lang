# Noble `.npkg` Zero-Dependency Bun TypeScript Consumer SDK (`examples/sdk-bun`)

Zero-dependency Bun TypeScript SDK (built-in pure-TS BLAKE3-256 + `libnoble_verify_abi` FFI bridge) implementing strict `.npkg` v1/v2 + `NFAT` multi-ISA slice selection, `noble-pinned-spec-manifest/v2` keyless pin verification, and `.npkg` v3 admission delegation (`admitNpkgV3`).

## Honest Trust Boundary
- **`trustLevel: "authenticated_pinned_code"`, `leanProofReplayed: false`:** Verifies `.npkg` container geometry, zero-padding gaps, all 6 section BLAKE3-256 digests, `NFAT` multi-ISA slice digests, and `noble-pinned-spec-manifest/v2` symbol pins.
- Rejects spec-only v1 manifests (`E_NPKG_PINNED_SPEC_V1_REJECTED`) and any 1-bit tamper fail-closed.
- Does **not** map executable memory in TypeScript (zero raw `libc` `mmap`/`mprotect` surface). Admission is `admitNpkgV3` (`noble_stdlib_admit_npkg_v3`), or `verify_npkg_v3_and_admit` in Rust.

## Run Tests
```sh
bun test examples/sdk-bun/noble_npkg.test.ts
```
