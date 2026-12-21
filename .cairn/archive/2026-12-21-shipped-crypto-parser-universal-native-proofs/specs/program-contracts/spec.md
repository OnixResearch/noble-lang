# Per-symbol and per-slice behavioral certification contracts

## ADDED Requirements

### Requirement: UNIVNAT-BUNDLE-01
r[UNIVNAT-BUNDLE-01]

A release `.npkg` or `.nsto` package claiming `spec_verified` MUST supply, for every exported symbol and every included ISA slice, an independently consumer-replayed certification triple bound to exact extracted executable bytes: (1) translation refinement (`StoreWorld` / `NobleNativeRefine`), (2) constructive non-vacuity entry witness at the exact signed stack bound, and (3) behavioral equality between the verified `.nssa` program and its independently pinned `spec_id`.

#### Scenario: UNIVNAT-CASE-04 missing per-symbol spec witness blocks release promotion

- GIVEN a validly LMS-signed `libnoble_crypto.npkg` where 13 of 14 symbols carry `spec_verified` receipts and 1 symbol carries only `compilation_verified` (translation without pinned spec equality)
- WHEN `noble_witness_check::option_b::certify_npkg_store_world` runs in release mode
- THEN package-level `spec_verified` admission fails closed and identifies the exact under-certified symbol
