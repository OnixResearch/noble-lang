# Frozen Spec Dossier: `noble_cbor_canon_parse` (IETF RFC 8949 §4.2 Deterministic CBOR)

## 4-Layer Content-Addressed Identity

- `spec_id`: `5c9ff48089cd1f5581ebb99ce2e37628d8f78090170ddef28853ce70883cf485`
- `contract_id`: `59459073c6459720bb19af623a2c81e615a80db6c6636cc89fc29525018ca983`
- `abi_id`: `3e8efe351e2069e6f22c056674fb92e3c424ece26fdfb6fd06a1f8007379420b`
- `ssa_blake3`: `56c6d35d82f66012afbb563ce83980d3682ead028c40e5f20f05d1f9e5e8476f`
- `dossier_blake3`: `7c355949aac9f764c9f4889c012e1c4150f08c9d8d48053c6893306fd98846a4`
- `lean_module`: `verification/gpu-lower/proofs/NobleCborCanonByteProof.lean` (`NobleCborCanonByteProof.cborCanonGateSpec`)
- `verification_tier`: `T1_NATIVE_BYTES`

## Dual-Spec Differential Agreement

- Agreed: `true` across `20` cases (`agreement_blake3`: `e2aad3d4ce372de3da4bff128149270fe461105d3c3e06e5831e6f357574c7f3`)

## Mutation Kill-Rate Gate (`100%` Required)

- Killed: **12/12** (`100%`)

| Mutant | Description | Killed By | Expected RC | Mutant RC |
|---|---|---|---:|---:|
| `M1_allow_bad_op` | Accept op != 1 | `reject_bad_op` | -44 | 0 |
| `M2_allow_empty_buf` | Skip 1..=4096 buffer bounds guard | `reject_empty_buf` | -1 | -5 |
| `M3_allow_indefinite_ai31` | Accept RFC 8949 indefinite-length ai=31 | `reject_indefinite_array_ai31` | -2 | -7 |
| `M4_allow_reserved_ai28_30` | Accept reserved additional info ai=28..30 | `reject_reserved_ai28` | -3 | 0 |
| `M5_allow_non_canon_ai24` | Accept non-canonical ai=24 with val < 24 | `reject_non_canon_ai24_val23` | -4 | 0 |
| `M6_allow_non_canon_ai25` | Accept non-canonical ai=25 with val < 256 | `reject_non_canon_ai25_val255` | -4 | 0 |
| `M7_allow_non_canon_ai26` | Accept non-canonical ai=26 with val < 65536 | `reject_non_canon_ai26_val65535` | -4 | 0 |
| `M8_allow_non_canon_ai27` | Accept non-canonical ai=27 with val < 2^32 | `reject_non_canon_ai27_val_u32max` | -4 | 0 |
| `M9_allow_non_canon_simple` | Accept major 7 ai=24 simple value < 32 | `reject_non_canon_simple_lt32` | -4 | 0 |
| `M10_allow_truncated_payload` | Accept truncated byte/text string payload | `reject_truncated_bstr` | -5 | 0 |
| `M11_allow_depth_overflow` | Accept CBOR nesting depth overflow >= 32 | `reject_depth_overflow` | -6 | 0 |
| `M12_allow_trailing_junk` | Accept trailing bytes after root CBOR item | `reject_trailing_junk` | -7 | 0 |
