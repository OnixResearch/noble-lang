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

All 46 vectors (5 positive + 41 adversarial fail-closed negative controls) are defined in `conformance_vectors.json` and generated deterministically by `cargo xtask generate-npkg-fixtures`.

## Zero Cross-Verifier Divergences (`known_divergences: []`)

All Wave 51/52/53 behavioral divergences and `gate-w52`/`gate-w53` P0/P1 structural edge cases are closed with permanent regression controls:

- **100% Hosted Agreement (46/46 vectors, `0` divergences):** `noble-witness-check`, `sdk-python`, `sdk-bun`, and `sdk-go` agree identically on every positive and fail-closed adversarial vector, including `NPKG\x02` fat multi-ISA `NFAT` slice selection (`E_NPKG_TARGET_ISA_REQUIRED` / `E_NPKG_ISA_SLICE_NOT_FOUND`), NFAT ELF64 `ET_DYN` loader-view / `e_machine == EM_X86_64` / `PF_X` vs `exec_text` binding, raw ISA NFAT slice vs `exec_text` byte equality, NFAT duplicate wire_id / zero-slice / inter-slice padding / overlap / strictly ascending order / 8-byte alignment rejection, canonical structured `noble-symbol-receipt-bundle-digest/v1` verification, strict duplicate-key-rejecting metadata JSON with mandatory `spec_id`/`contract_id`/`abi_id` parity, and fail-closed `E_NPKG_UNEXPECTED_WITNESS` when `witness: "none"` meets a non-empty witness section.
- **`#![no_std]` Core Agreement (24/24 structural/whole-text/NFAT vectors):** `noble-verify-core` agrees on every applicable container/NFAT/keyless-pin vector.
- **5-Verifier Differential Fuzzer (`cargo xtask diff-fuzz-5-verifiers`):** Deterministic seeded fuzzer (`--seed 53 --cases 250`) generating 250+ valid and adversarially mutated containers/manifests across 45 strategies and enforcing 100% cross-verifier accept/reject parity (`0` divergences, `0` panics, `0` false accepts).

## Running All 5 Conformance Runners & Differential Fuzzer

```sh
nix develop --offline --command cargo test --offline --frozen --release -p noble-verify-core --test npkg_conformance_v1
nix develop --offline --command cargo test --offline --frozen --release -p noble-witness-check --test npkg_conformance_v1
nix develop --offline --command python3 examples/sdk-python/test_noble_npkg.py
nix develop --offline --command python3 examples/sdk-python/test_conformance.py
nix develop --offline --command bun test examples/sdk-bun/
nix develop --offline --command bash -c 'cd examples/sdk-go && go test -count=1 -v ./...'
nix develop --offline --command cargo --offline xtask diff-fuzz-5-verifiers --seed 53 --cases 250
```
