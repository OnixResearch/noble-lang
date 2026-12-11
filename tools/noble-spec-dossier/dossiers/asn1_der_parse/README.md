# Frozen Spec Dossier: `noble_asn1_der_parse` (ITU-T X.690 / RFC 5280 ASN.1 DER)

## 4-Layer Content-Addressed Identity

- `spec_id`: `5ad5607c67e0a6cde30d4d65c44ce73df129b7e74fea9f23c459525d61054b56`
- `contract_id`: `f1ae8e628c02db93570b1a326eef38ac852129a23838e66112021790109fd511`
- `abi_id`: `93f2988140b3ee5215b97a119d43d8ac50b4cc52bbe58ada68f97180880f0203`
- `ssa_blake3`: `d07effd39253be0b8e76f5c66b78604679c5f3f53bf62dbd4f1d63d6caee640c`
- `dossier_blake3`: `49754400dc8ba13506e32db2276f8009234d719ac4930b235ecc5c3ec49edf23`
- `lean_module`: `verification/gpu-lower/proofs/NobleAsn1DerByteProof.lean` (`NobleAsn1DerByteProof.asn1DerGateSpec`)
- `verification_tier`: `T1_NATIVE_BYTES`

## Dual-Spec Differential Agreement

- Agreed: `true` across `18` cases (`agreement_blake3`: `0bbd6513027fd44f1c09fd789289f844b75f71a2ef7fc759775f6086ef3c148c`)

## Mutation Kill-Rate Gate (`100%` Required)

- Killed: **10/10** (`100%`)

| Mutant | Description | Killed By | Expected RC | Mutant RC |
|---|---|---|---:|---:|
| `M1_allow_bad_op` | Accept op != 1 | `reject_bad_op` | -44 | 0 |
| `M2_allow_short_buf` | Skip min/max buffer length guard | `reject_short_len_1` | -1 | -5 |
| `M3_allow_indefinite_0x80` | Accept DER indefinite length 0x80 | `reject_indefinite_length_0x80` | -2 | -7 |
| `M4_allow_non_minimal_long_len` | Accept long-form length for content < 128 | `reject_non_minimal_long_len_127` | -3 | 0 |
| `M5_allow_leading_zero_len` | Accept leading 0x00 octet in multi-byte length | `reject_leading_zero_long_len` | -3 | 0 |
| `M6_allow_len_octs_gt4` | Accept length-of-length > 4 or 0xFF | `reject_len_octets_gt4` | -3 | -5 |
| `M7_allow_bad_high_tag` | Accept non-minimal or overflowing high-tag-number | `reject_high_tag_non_minimal_lt31` | -4 | 0 |
| `M8_allow_truncated_payload` | Accept content_len exceeding remaining buffer | `reject_truncated_payload` | -5 | 0 |
| `M9_allow_depth_overflow` | Accept ASN.1 nesting depth >= 32 | `reject_depth_overflow_32` | -6 | 0 |
| `M10_allow_trailing_junk` | Accept trailing bytes after root DER TLV | `reject_trailing_junk` | -7 | 0 |
