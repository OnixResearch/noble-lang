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

All deterministic binary fixtures live in `fixtures/` (total `28,858` bytes < `32,768` bytes):

- `fixtures/v1_single_isa.npkg` (`8,778` B): Valid v1 single-ISA `.npkg` with compact valid `ET_DYN` ELF64 payload (`PT_LOAD` RO + `PT_LOAD` RX on disjoint 4 KiB virtual pages) exporting `noble_add_u32` and `noble_sub_u32`.
- `fixtures/v2_fat_multi_isa.npkg` (`8,936` B): Valid v2 multi-ISA fat `.npkg` (`NFAT` slices carrying a real `ET_DYN` ELF64 for `x86_64-baseline` and raw machine code for `aarch64-neon`).
- `fixtures/v1_with_witness.npkg` (`11,144` B): Valid v1 single-ISA `.npkg` carrying a format-valid `noble-symbol-receipt-bundle/v1` witness section pinned against `pins/verifier-toolchain.json`.

All 31 vectors (5 positive + 26 adversarial fail-closed negative controls) are defined in `conformance_vectors.json` and generated deterministically by `generate_fixtures.py`.

## Zero Cross-Verifier Divergences (`known_divergences: []`)

All three Wave 51 behavioral divergences (`D1_SYMBOL_RECEIPTS_BLAKE3_SEMANTICS`, `D2_WITNESS_CHECK_V1_ONLY_NO_NFAT`, `D3_METADATA_JSON_AND_WITNESS_NONE_STRICTNESS`) are closed with permanent regression controls:

- **100% Hosted Agreement (31/31 vectors, `0` divergences):** `noble-witness-check`, `sdk-python`, `sdk-bun`, and `sdk-go` agree identically on every positive and fail-closed adversarial vector, including `NPKG\x02` fat multi-ISA `NFAT` slice selection (`E_NPKG_TARGET_ISA_REQUIRED` / `E_NPKG_ISA_SLICE_NOT_FOUND`), canonical structured `noble-symbol-receipt-bundle-digest/v1` verification (rejecting raw `BLAKE3(witness_bytes)`), strict duplicate-key-rejecting metadata JSON with mandatory header ID parity (`E_NPKG_INVALID_METADATA` / `E_NPKG_METADATA_ID_MISMATCH`), and fail-closed `E_NPKG_UNEXPECTED_WITNESS` when `witness: "none"` meets a non-empty witness section.
- **`#![no_std]` Core Agreement (16/16 structural/whole-text/NFAT vectors):** `noble-verify-core` agrees on every applicable container/NFAT/keyless-pin vector.

## Running All 5 Conformance Runners

```sh
nix develop --offline --command cargo test --offline --frozen -p noble-verify-core --test npkg_conformance_v1
nix develop --offline --command cargo test --offline --frozen -p noble-witness-check --test npkg_conformance_v1
nix develop --offline --command python3 examples/sdk-python/test_conformance.py
nix develop --offline --command /nix/store/ffgyf7g2n4gbhi1zgbcphssivfah1c4s-bun-1.3.10/bin/bun test examples/sdk-bun/conformance.test.ts
nix develop --offline --command bash -c 'cd examples/sdk-go && go test -v -run TestCanonicalNpkgConformanceV1Go ./...'
```
