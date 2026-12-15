# Canonical Cross-Language `.npkg` Conformance Vector Suite v1

This directory is the single canonical cross-language conformance matrix executed by all five Noble `.npkg` verifiers:

1. **Rust `#![no_std]` Core (`noble-verify-core`)**: `crates/noble-verify-core/tests/npkg_conformance_v1.rs`
2. **Rust Hosted Verifier (`noble-witness-check`)**: `crates/noble-witness-check/tests/npkg_conformance_v1.rs`
3. **Python Zero-Dep SDK (`sdk-python`)**: `examples/sdk-python/test_conformance.py`
4. **Bun TypeScript Zero-Dep SDK (`sdk-bun`)**: `examples/sdk-bun/conformance.test.ts`
5. **Go Zero-Dep SDK (`sdk-go`)**: `examples/sdk-go/conformance_test.go`

## Honest Trust & Scope Boundary (`docs/SCOPE_CARD.md`)

- **`noble-verify-core` (`#![no_std]`)**: Verifies `.npkg` v1 (`NPKG\x01`) and v2 (`NPKG\x02` + `NFAT` multi-ISA directory) binary geometry, zero-padding gaps, all 6 section BLAKE3-256 digests, flat symtab bounds, and whole-text keyless BLAKE3 / SP 800-208 LMS / HSS authentication. It intentionally does NOT parse hosted `noble-pinned-spec-manifest/v2` JSON manifests or ELF64 `.dynsym` tables.
- **Hosted Verifiers (`noble-witness-check`, `sdk-python`, `sdk-bun`, `sdk-go`)**: Enforce `noble-pinned-spec-manifest/v2` exact per-symbol code (`artifact_blake3`) and `exec_offset` pins, exact symbol-set bijection, strict duplicate-key JSON rejection, and fail-closed `v1` manifest rejection. Keyless pin verification authenticates pinned code (`authenticated_pinned_code`, `lean_proof_replayed = false`) and NEVER claims Lean 4.35 proof replay.

## Fixture Bundle Budget (`< 32 KB`)

All deterministic binary fixtures live in `fixtures/` (total `28,338` bytes < `32,768` bytes):

- `fixtures/v1_single_isa.npkg` (`8,778` B): Valid v1 single-ISA `.npkg` with compact valid `ET_DYN` ELF64 payload (`PT_LOAD` RO + `PT_LOAD` RX on disjoint 4 KiB virtual pages) exporting `noble_add_u32` and `noble_sub_u32`.
- `fixtures/v2_fat_multi_isa.npkg` (`8,416` B): Valid v2 multi-ISA fat `.npkg` (`NFAT` slices for `x86_64-baseline` and `aarch64-neon`).
- `fixtures/v1_with_witness.npkg` (`11,144` B): Valid v1 single-ISA `.npkg` carrying a format-valid `noble-symbol-receipt-bundle/v1` witness section pinned against `pins/verifier-toolchain.json`.

All 27 vectors (6 positive + 21 adversarial fail-closed negative controls) are defined in `conformance_vectors.json` and generated deterministically by `generate_fixtures.py`.

## Recorded Cross-Verifier Divergences

Running one canonical matrix across all five verifiers surfaced three exact behavioral divergences, recorded explicitly in `conformance_vectors.json`:

1. **`D1_SYMBOL_RECEIPTS_BLAKE3_SEMANTICS`**: For `witness: "symbol_receipts"`, `noble-witness-check` (matching `noble-tools` and `noble-embed`) pins `manifest.symbol_receipts_blake3` against structured `bundle.bundle_blake3` (`noble-symbol-receipt-bundle-digest/v1`), whereas `sdk-python`, `sdk-bun`, and `sdk-go` compare it against raw `BLAKE3(witness_bytes)`.
2. **`D2_WITNESS_CHECK_V1_ONLY_NO_NFAT`**: `noble-verify-core`, `sdk-python`, `sdk-bun`, and `sdk-go` all verify `NPKG\x02` fat multi-ISA (`NFAT`) containers, whereas `noble-witness-check/src/npkg.rs` currently accepts only `NPKG\x01` single-ISA containers (`E_NPKG_BAD_MAGIC` on v2).
3. **`D3_METADATA_JSON_AND_WITNESS_NONE_STRICTNESS`**: `noble-witness-check` strictly parses `.npkg` metadata JSON (rejecting duplicate keys and requiring header ID parity) and rejects `witness: "none"` when `witness_len > 0`; the three language SDKs treat metadata as opaque BLAKE3-verified bytes and ignore non-empty witness sections when `witness: "none"`.

## Running All 5 Conformance Runners

```sh
nix develop --offline --command cargo test --offline -p noble-verify-core --test npkg_conformance_v1
nix develop --offline --command cargo test --offline -p noble-witness-check --test npkg_conformance_v1
nix develop --offline --command python3 examples/sdk-python/test_conformance.py
/nix/store/ffgyf7g2n4gbhi1zgbcphssivfah1c4s-bun-1.3.10/bin/bun test examples/sdk-bun/conformance.test.ts
(cd examples/sdk-go && nix shell nixpkgs#go -c go test -v -run TestCanonicalNpkgConformanceV1Go ./...)
```
