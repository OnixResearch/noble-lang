# Canonical Cross-Language `NSTO` v1 Conformance Suite (`tests/nsto-conformance-v1/`)

Deterministic cross-language conformance matrix for the Wave 54 `NSTO` v1 proof-carrying `storeld` binary format, fixed-stride 8-byte W^X trampolines, and monotone hot-swap contract subsumption (`c_new <= c_old`).

## Honest Trust Boundary
- Verifying an `NSTO` v1 artifact against a content-addressed `artifact_blake3` / `code_blake3` pin yields `trust_level = "authenticated_store_linked_code"` (`lean_proof_replayed = false`).
- It verifies structural bounds, 8-byte direct-branch trampolines (zero `0xFF` / `BR` / `BLR` indirect gadgets), strictly ascending disjoint function bodies, zero unverified gap/tail bytes (`<= 15 B`), BLAKE3-256 content pins, and monotone hot-swap subsumption (`new_entry_count >= old_entry_count`, equal `contract_id`, `(new.cap_mask & ~old.cap_mask) == 0`, `new.stack_bound_bytes <= old.stack_bound_bytes`) **before** any executable `mmap`.
- It does **not** replay Lean 4.35 proof exports.

## Suite Contents
- `cargo xtask generate-nsto-fixtures`: Deterministic pure-Rust generator producing compact fixtures (`1,784 B < 16 KB`) and `conformance_vectors.json`.
- `fixtures/`:
  - `x86_64_v1.nsto` (208 B): Valid `x86_64-baseline` artifact with 2 real executable functions (`add_u32_v1`, `xor_tag_v1`) and 3B `0xCC` inter-body gap.
  - `x86_64_v2_hotswap.nsto` (312 B): Valid `x86_64-baseline` hot-swap successor (`v2 <= v1`) with 3 entries, shifted `body_offset`s (`16->32`, `24->48`), tighter `cap_mask` & `stack_bound_bytes`, and a newly appended `mul_u32` slot.
  - `aarch64_v1.nsto` (216 B): Valid `aarch64-neon` artifact with `B imm26; BRK #0` trampolines, `NOP` gap, and `BRK #0` tail.
  - `x86_64_multi_dep.nsto` (336 B): Valid `x86_64-baseline` artifact declaring 2 `O(artifacts)` dependencies.
  - `neg_dirty_header_pad.nsto` (224 B), `neg_gap_16_nops.nsto` (221 B), `neg_a64_unaligned_body_len.nsto` (133 B), `neg_a64_unaligned_code_len.nsto` (134 B): Compact boundary negative fixtures.
- `conformance_vectors.json`: **40 vectors** (`4` positive + `36` fail-closed adversarial negative controls), `known_divergences: []`, `0` divergences across `sdk-python`, `sdk-bun`, and `sdk-go`.

## Running Across All 3 SDKs
```bash
nix develop --offline --command python3 examples/sdk-python/test_noble_nsto.py
nix develop --offline --command bun test examples/sdk-bun/
nix develop --offline --command bash -c 'cd examples/sdk-go && go test -count=1 -v ./...'
```
