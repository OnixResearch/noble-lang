## Why

Even after Wave 2's `-6,803 B` RESP2 reply formatter (`resp_reply_format.nssa`), ~85–90% of the bare-metal PVH unikernel's executable `.text` remains unverified C/assembly: VirtIO/NVMe ring drivers, ARP/IPv4/TCP framing, KV slab management, and boot/PCI glue. Furthermore, `kernels/os/os_pddb_basis.nssa` is still a fixture-only basis rather than live durable AEAD+NVMe nonce-journal storage, and in-guest RX measurement is still self-measurement executed by unverified boot code rather than typed host/hardware attestation.

## What Changes

- Port PVH ARP/IPv4/TCP packet framing, VirtIO/NVMe descriptor-ring management, and KV slab/compaction hot paths into PCC-verified `.nssa` (compiling out C fallbacks via `#ifdef` at equal `-O2`), driving absolute `unverified_text_bytes` monotonically downward on both Cloud Hypervisor 54.0 and QEMU 11.1.2 KVM with live stub ablation. r[PVHNET-STACK-01]
- Wire verified AEAD + NVMe durable nonce-journal storage matching `NoblePddbAeadSpec.lean` into the live PVH disk unikernel, retiring fixture-only `kernels/os/os_pddb_basis.nssa` and proving crash-recovery nonce anti-reuse (`ceremony_journal_core` / `NoblePddbAeadSpec`). r[PVHNET-PDDB-01]
- Introduce an explicit, closed `BootAttestAuthority` enum (`HostPreBootElfVerified` vs `HardwareRoTAttested` vs `InGuestSelfMeasuredNonAuthoritative`) in `crates/noble-pcc-core/src/boot_attest_core.rs` and PVH receipts so unverified in-guest self-measurement can never masquerade as a hardware root of trust. r[PVHNET-ATTEST-01]

## Impact

Pushes Noble's bare-metal PVH unikernel from a small set of verified leaf/router slots toward a predominantly verified Ring-0 network + encrypted storage unikernel with honest, type-enforced boot attestation.
