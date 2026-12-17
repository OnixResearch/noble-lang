## Phase 1: Single Verus-Verified Loader ABI (`libnoble_verify_abi`)

- [x] [serial] Expose a `#![no_std]`, zero-allocation C-ABI library (`libnoble_verify_abi`) backed directly by Verus-verified `noble-pcc-elf-core` + `noble-verify-core` (`npkg_header_core`, `store_link_core`, `blake3_core`, `pqc_lms_core`, `wx_hotswap_core`). r[VLOAD-CORE-01]
- [x] [parallel] Migrate `tools/noble-pack/include/noble_npkg.h` and Python/Bun/Go SDKs (`examples/sdk-{python,bun,go}/`) to delegate container parsing, hashing, LMS verification, and `ArtifactBaseTable` checks to `libnoble_verify_abi`, reducing language code to minimal `mmap(ANON RW) -> verify -> mprotect(RX)` shims. r[VLOAD-CORE-01]
- [x] [serial] Verify `cargo xtask generate-npkg-fixtures --check`, `generate-nsto-fixtures --check`, `diff-fuzz-5-verifiers --seed 53 --cases 250`, and `check-zero-posix` (`7/7`) pass with zero divergences. r[VLOAD-CORE-01]

## Phase 2: Verus-Verified Daemon & Tool State Machines

- [x] [parallel] Author and Verus-verify `execd_slot_core.rs` (`AtomicFsSlotTable` recovery + `InFlightByteGuard` conservation) and wire into `tools/noble-execd`. r[VLOAD-DAEMON-01]
- [x] [parallel] Author and Verus-verify `firewall_http_core.rs` (strict HTTP/1.1 security header parser, CSRF/DNS-rebinding, policy binding) and wire into `tools/noble-agent-firewall`. r[VLOAD-DAEMON-01]
- [x] [parallel] Author and Verus-verify `ceremony_journal_core.rs` (1-step forward-burn crash recovery OTS anti-reuse) and `gossip_peer_core.rs` (immutable seed peers + stream quotas) and wire into `tools/noble-human-signer` and `tools/noble-iroh-store`. r[VLOAD-DAEMON-01]
- [x] [serial] Pin all new obligations in `cargo xtask verify-verus` + `verus-ast-audit --strict-pin-tokens` and re-run all 5 standalone tool test suites + `16/16` adversarial firewall E2E. r[VLOAD-DAEMON-01]

## Phase 3: Monotonic PVH Unikernel Shell Reduction & Fixture Closure

- [ ] [serial] Port PVH ARP/IPv4/TCP framing and KV slab/RESP2 reply formatting into PCC-verified `.nssa` (compiling out C fallbacks via `#ifdef` at equal `-O2`), pushing `unverified_text_bytes` strictly below `48,294 B` (RESP/VirtIO) and `6,623 B` (NVMe-auth) across both Cloud Hypervisor 54.0 and QEMU 11.1.2 KVM with live stub ablation and host/guest tamper controls. r[VLOAD-PVH-01]
- [ ] [serial] Wire verified AEAD + NVMe durable nonce-journal storage matching `NoblePddbAeadSpec.lean` (retiring fixture-only `os_pddb_basis.nssa`), enforce explicit host-vs-in-guest boot-measurement typing in PVH receipts, and pass `noble-pcc check-coverage-gate --require-provenance`. r[VLOAD-PVH-01]
