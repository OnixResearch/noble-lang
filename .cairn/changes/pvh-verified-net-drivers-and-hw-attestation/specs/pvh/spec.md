# Verified PVH network/storage drivers, durable AEAD PDDB, and typed boot attestation

## ADDED Requirements

### Requirement: PVHNET-STACK-01
r[PVHNET-STACK-01]

PVH ARP/IPv4/TCP framing, VirtIO/NVMe ring drivers, and KV slab hot paths MUST be lowered from PCC-verified `.nssa` with `#ifdef`-compiled-out C fallbacks at equal `-O2`, strictly reducing absolute `unverified_text_bytes` on both Cloud Hypervisor 54.0 and QEMU 11.1.2 KVM while passing live stub ablation and `>= 5,000` Zen 5 `PROT_NONE` parity runs.

#### Scenario: PVHNET-CASE-01 live PVH unikernel shrinks unverified_text_bytes and fails stub ablation cleanly

- GIVEN the compiled PVH unikernel ELF with verified network/KV `.nssa` slots enabled
- WHEN audited by `noble-pcc check-coverage-gate --require-provenance` and booted on both Cloud Hypervisor 54.0 and QEMU 11.1.2 KVM
- THEN `unverified_text_bytes` drops monotonically, end-to-end TCP/KV conformance passes, and replacing any verified slot with a stub immediately breaks protocol handling (zero C fallback)

### Requirement: PVHNET-PDDB-01
r[PVHNET-PDDB-01]

The PVH storage unikernel MUST wire verified AEAD encryption + durable NVMe nonce-journal recovery matching `NoblePddbAeadSpec.lean` (retiring fixture-only `os_pddb_basis.nssa`) and reject nonce reuse or ciphertext tamper across crash/reboot cycles.

#### Scenario: PVHNET-CASE-02 crash-reboot nonce anti-reuse and 1-bit disk tamper rejection

- GIVEN a live PVH PDDB disk image after unclean shutdown and a copy with a 1-bit ciphertext flip
- WHEN re-mounted in QEMU KVM / Cloud Hypervisor
- THEN the valid image recovers cleanly with strictly advancing monotonic nonce, while the tampered block fails AEAD verification with zero plaintext leak

### Requirement: PVHNET-ATTEST-01
r[PVHNET-ATTEST-01]

Verus-verified `crates/noble-pcc-core/src/boot_attest_core.rs` and PVH receipts MUST encode boot measurement provenance as a closed `BootAttestAuthority` enum and reject `InGuestSelfMeasuredNonAuthoritative` whenever host or hardware root-of-trust attestation is required.

#### Scenario: PVHNET-CASE-03 in-guest self-measurement cannot satisfy host/hardware attestation gate

- GIVEN a PVH receipt carrying only `InGuestSelfMeasuredNonAuthoritative`
- WHEN evaluated by `boot_attest_core` under a host/hardware-attested policy
- THEN admission fails closed with `E_BOOT_ATTEST_SELF_MEASUREMENT_INSUFFICIENT`
