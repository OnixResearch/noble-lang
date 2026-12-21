# Noble `.npkg` Zero-Dependency Bun TypeScript Consumer SDK (`examples/sdk-bun`)

Zero-dependency Bun TypeScript SDK (`bun:ffi` + built-in pure-TS BLAKE3-256) implementing strict `.npkg` v1/v2 + `NFAT` multi-ISA slice selection + `noble-pinned-spec-manifest/v2` keyless pin verification + strict W^X (`PROT_READ|PROT_WRITE` -> `mprotect(PROT_READ|PROT_EXEC)`) native symbol execution.

## Honest Trust Boundary
- **`trustLevel: "authenticated_pinned_code"`, `leanProofReplayed: false`:** Verifies `.npkg` container geometry, zero-padding gaps, all 6 section BLAKE3-256 digests, `NFAT` multi-ISA slice digests, and `noble-pinned-spec-manifest/v2` symbol pins before mapping executable memory.
- Rejects spec-only v1 manifests (`E_NPKG_PINNED_SPEC_V1_REJECTED`) and any 1-bit tamper fail-closed.
- Does **not** replay Lean 4.35 proof exports.
- **Nothing here admits code.** `loadUnadmittedNpkg` (formerly `loadVerifiedNpkg`) and `loadUnadmittedNpkgNld1` (formerly `loadVerifiedNpkgNld1`) map code that is authenticated but not admitted: no proof is bound to the consumer's statements or to these bytes. The NLD1 sidecar replay reports `admitted: false`, `trustLevel: "replayed_unbound_unadmitted"` (audit F2). Admission is `noble_stdlib_admit_npkg_v3`, or `verify_npkg_v3_and_admit` in Rust.

## Run Tests
```sh
bun test examples/sdk-bun/noble_npkg.test.ts
```
