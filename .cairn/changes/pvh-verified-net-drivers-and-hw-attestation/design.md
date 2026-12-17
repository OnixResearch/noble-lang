## Architecture & Trust Boundaries

1. **Monotonic Absolute `unverified_text_bytes` Ratchet:** Every C-to-`.nssa` port compiles out its C counterpart unconditionally via `#ifdef` at identical `-O2` flags and is verified by `noble-pcc check-coverage-gate --require-provenance` + live stub ablation (proving zero hidden C fallback remains reachable).
2. **Durable Encrypted PDDB:** Replaces `os_pddb_basis.nssa` with a verified AEAD (`NobleAeadStreamingNative`) + NVMe queue (`NobleComposedNvmeAuthE2E`) + monotonic nonce-journal pipeline tested across simulated crash/reboot cycles in Cloud Hypervisor and QEMU KVM.
3. **Closed `BootAttestAuthority` Typing:** Verus-verified `boot_attest_core.rs` enforces that `InGuestSelfMeasuredNonAuthoritative` cannot satisfy hardware-attestation or host-verified release gates (`E_BOOT_ATTEST_SELF_MEASUREMENT_INSUFFICIENT`).
