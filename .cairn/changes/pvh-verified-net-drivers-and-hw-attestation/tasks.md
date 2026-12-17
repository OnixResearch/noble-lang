## Phase 1: Verified PVH Network & KV Slab Hot Paths

- [ ] [serial] Port PVH ARP/IPv4/TCP framing and KV slab allocation/lookup into PCC-verified `.nssa` with `#ifdef`-removed C fallbacks at equal `-O2`, verifying `>= 5,000` live Zen 5 `PROT_NONE` parity + live CHV/QEMU stub ablation and monotonic `unverified_text_bytes` reduction. r[PVHNET-STACK-01]

## Phase 2: Durable AEAD + NVMe PDDB Storage

- [ ] [serial] Replace fixture-only `kernels/os/os_pddb_basis.nssa` with verified AEAD + NVMe durable nonce-journal storage matching `NoblePddbAeadSpec.lean`, adding crash/reboot recovery and 1-bit ciphertext tamper tests on CHV + QEMU KVM. r[PVHNET-PDDB-01]

## Phase 3: Verus-Verified `BootAttestAuthority` Typing

- [ ] [serial] Add closed `BootAttestAuthority` typing and fail-closed self-measurement refusal to `crates/noble-pcc-core/src/boot_attest_core.rs` and PVH receipts, pin obligations in `cargo xtask verify-verus`, and verify `check-coverage-gate --require-provenance`. r[PVHNET-ATTEST-01]
