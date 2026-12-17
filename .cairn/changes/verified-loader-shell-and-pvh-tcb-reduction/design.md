# Design: Single Verified Loader Core, Verified Daemon State Machines & PVH Shell Reduction

## 1. Grounded Baseline (`2f4e2dbd`, 2026-12-16)

- **Duplicate unverified loaders:**
  - `tools/noble-pack/include/noble_npkg.h` (`27 KB`) & `noble_npkg_core.h` (`46 KB`): freestanding C99 parsers/hashers/mappers checked by `check-zero-posix` and `diff-fuzz-5-verifiers` (`250/250`).
  - `examples/sdk-python/`, `examples/sdk-bun/`, `examples/sdk-go/`: independent pure-language `.npkg` & `.nsto` parsers checked by `46` `.npkg` + `40` `.nsto` conformance vectors.
- **Unverified daemon/tool decision logic:**
  - `tools/noble-execd`: `AtomicFsSlotTable` recovery, `InFlightByteGuard` streaming budgets, `/proc/self/fd/<fd>` anti-TOCTOU exec validation.
  - `tools/noble-agent-firewall`: loopback HTTP/1.1 header parser (duplicate security headers, RFC 9110 `Bearer`, CSRF/DNS-rebinding), policy pin binding.
  - `tools/noble-human-signer`: 1-step forward-burn crash recovery journal (`leaf_journal.ndjson` vs `state.json`).
  - `tools/noble-iroh-store`: seed-peer immutability, per-peer stream quotas, `BundleHash` verification.
- **PVH unikernels:**
  - 9-kernel RESP/VirtIO PVH image: `4,954 B` verified RX, `48,294 B` unverified `.text` (equal `-O2`, `provenance_verified: true`).
  - Composed NVMe-auth PVH image: `6,623 B` unverified RX.
  - Local fixtures explicitly disclosed outside release scope: `kernels/os/os_pddb_basis.nssa`, `tools/noble-sandbox/wan-mesh-daemon.mjs`.

## 2. Architecture

### 2.1 Single Verus-Verified Loader ABI (`libnoble_verify_abi`)
1. Build a `#![no_std]`, zero-allocator, panic-abort static C-ABI wrapper over Verus-verified `noble-pcc-elf-core` + `noble-verify-core` (`npkg_header_core`, `store_link_core`, `blake3_core`, `pqc_lms_core`, `wx_hotswap_core`).
2. Expose strictly bounded buffer-in / status-out C entrypoints (`noble_verify_npkg_v2`, `noble_verify_nsto_v1`, `noble_verify_hotswap_subsumption`, `noble_compute_base_table_blake3`) with explicit output buffer lengths and zero heap allocation.
3. Refactor `noble_npkg.h` and the Python/Bun/Go SDKs to call `libnoble_verify_abi` for all container parsing, BLAKE3/LMS authentication, and `ArtifactBaseTable` checks, restricting language-specific code strictly to:
   - `open(O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK)` -> anonymous `MAP_PRIVATE | MAP_ANONYMOUS` RW buffer -> verified check in-place -> `__builtin___clear_cache` (non-x86) -> single `mprotect(PROT_READ | PROT_EXEC)` transition -> typed call.
4. Keep the existing `46` `.npkg` + `40` `.nsto` conformance vectors and `diff-fuzz-5-verifiers` as permanent regression suites verifying zero drift across all bindings.

### 2.2 Verus-Verified Daemon & Tool Pure Cores
Extract four new `#![no_std]`, zero-dep Verus modules in `crates/noble-pcc-core/src/` (or `noble-pcc-elf-core/src/`), all pinned in `verus-reviewed-properties.json` and `verus-ast-audit --strict-pin-tokens`:
1. **`execd_slot_core.rs`:** Proves `AtomicFsSlotTable` recovery integrity (`layout_binding_blake3`, `slot_receipt_blake3`), monotone generation counters, and `InFlightByteGuard` budget conservation (never exceeding `max_in_flight_bytes` or underflowing on release).
2. **`firewall_http_core.rs`:** Proves HTTP/1.1 request-line & security-header parsing rejects duplicate security/auth/host headers (`HTTP 400`), enforces strict loopback `Host`/`Origin` anti-DNS-rebinding, parses RFC 9110 case-insensitive `Bearer` tokens, and couples every `ExecdLibraryAdmit` request to its pinned `.npkg` policy digest.
3. **`ceremony_journal_core.rs`:** Extends `hss_state_core.rs` with Verus-proved crash-recovery invariants for 1-step forward-burn (`state.json` vs append-only hash-chained `leaf_journal.ndjson`), proving that no crash/restart interleaving can ever reuse an OTS leaf index.
4. **`gossip_peer_core.rs`:** Proves seed-peer table immutability against untrusted gossip updates and bounded per-peer stream/byte quotas for `tools/noble-iroh-store`.

### 2.3 Monotonic PVH Unikernel Shell Reduction & Fixture Retirement
1. **Verified `.nssa` Networking & Storage Modules:**
   - Port ARP/IPv4/TCP framing and KV slab/RESP2 reply formatting out of C (`unikernel_resp.c` / `unikernel_os.rs`) into PCC-verified chained `StoreWorld` `.nssa` modules compiled out of C via `#ifdef` (strictly keeping `UNIKERNEL_C_OPT_FLAG = "-O2"`).
   - Enforce monotonic reduction in `unverified_text_bytes` (`< 48,294 B` for RESP/VirtIO; `< 6,623 B` for composed NVMe-auth) via `noble-pcc check-coverage-gate --require-provenance` across both Cloud Hypervisor 54.0 and QEMU 11.1.2 KVM ELFs, plus live stub-ablation and host/guest tamper controls.
2. **Retiring Local Fixtures:**
   - Replace `kernels/os/os_pddb_basis.nssa` with a verified AEAD (`ChaCha20-Poly1305`) + NVMe durable nonce-reservation journal implementation matching `NoblePddbAeadSpec.lean` (or archive `os_pddb_basis.nssa` out of active `kernels/os/` if superseded by `os_pddb_aead.nssa`).
   - Quarantine or replace `tools/noble-sandbox/wan-mesh-daemon.mjs` so no unverified loopback fixture is mistaken for release transport.
3. **Honest Boot Measurement Boundary:**
   - Explicitly separate host-side pre-boot `noble-pcc verify-static-pvh-entry` + `pvh_pt_audit` (trusted host/VMM root) from in-guest RX hashing (diagnostic self-measurement by unverified boot code) in all PVH receipts, and integrate hardware/VMM measured-boot attestation (e.g., SEV-SNP / TDX / oreboot SPI measurement) where available.
