# Native-byte nonce, anti-replay, and key-epoch monotonicity

## ADDED Requirements

### Requirement: MONOLIFE-NONCE-01
r[MONOLIFE-NONCE-01]

Persistent AEAD storage (`os_pddb_aead.nssa`) and encrypted transport/auth kernels (`os_aead_chacha.nssa`, `os_quic_tls13.nssa`, `os_blake3_auth.nssa`) MUST carry triple-kernel Lean 4.35 native-byte proofs (`NobleNativeNonceEpochMonotone.lean`) establishing strict nonce advancement before ciphertext emission, monotone key-update epochs, and post-crash nonce lower-bound preservation.

#### Scenario: MONOLIFE-CASE-03 post-crash nonce reuse refuted at native machine-byte level

- GIVEN a native AEAD seal kernel interrupted after committing durable nonce `N` and restarted on recovery
- WHEN verified by `NobleNativeNonceEpochMonotone.lean` under Lean 4.35 + `nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid`
- THEN every post-recovery seal emits strictly `nonce >= N + 1` and any attempt to reuse `<= N` or wrap `2^64` fails closed
