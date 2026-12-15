# Noble `.npkg` Zero-Dependency Go Consumer SDK (`examples/sdk-go`)

Zero-dependency Go package (`package noblenpkg`) implementing pure-Go BLAKE3-256 + strict `.npkg` v1/v2 + `NFAT` multi-ISA header/section/zero-gap/digest verification + `noble-pinned-spec-manifest/v2` keyless pin authentication.

## Honest Trust Boundary
- **`TrustLevel: "authenticated_pinned_code"`, `LeanProofReplayed: false`:** Verifies `.npkg` container integrity, `NFAT` multi-ISA slice hashes, and `noble-pinned-spec-manifest/v2` exact symbol code & offset pins in constant time.
- Rejects spec-only v1 manifests (`E_NPKG_PINNED_SPEC_V1_REJECTED`), duplicate JSON keys, and any 1-bit tamper fail-closed.
- Does **not** replay Lean 4.35 proof exports.

## Run Tests
```sh
cd examples/sdk-go && go test -v ./...
```
