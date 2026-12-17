## Phase 1: Verified PVH Network & KV Slab Hot Paths

- [x] [serial] Port PVH ARP/IPv4/TCP framing (`kernels/nssa2/pvh_net_frame.nssa`) and KV slab allocation/lookup (`kernels/nssa2/pvh_kv_slab.nssa`) into PCC-verified `.nssa` with `#ifdef`-removed C fallbacks at equal `-O2` (`unikernel_os.o`: `-467 B`; `unikernel_resp.o`: `-9,389 B` combined / `-2,576 B` incremental), verifying `5,200` live Zen 5 `PROT_NONE` parity checks each + zero-fallback stub ablation. r[PVHNET-STACK-01]

## Phase 2: Durable AEAD + NVMe PDDB Storage

- [x] [serial] Wire verified AEAD + NVMe durable dual-superblock nonce-journal storage (`kernels/os/os_pddb_nvme_journal.nssa` matching `NoblePddbAeadSpec.lean`) into `unikernel_blk.rs` (`-DNOBLE_VERIFIED_PDDB_AEAD`, retiring fixture-only `os_pddb_basis.nssa` from live PVH storage), adding simulated torn-write power-loss crash/reboot recovery, 1-bit on-disk ciphertext/tag/AAD tamper rejection (`-83`), epoch-replay rejection (`-84`), and `5,200` live Zen 5 `PROT_NONE` parity checks. r[PVHNET-PDDB-01]

## Phase 3: Verus-Verified `BootAttestAuthority` Typing

- [x] [serial] Add closed `BootAttestAuthority` typing (`HostVmmVerifiedExternal`, `HardwareTeeQuote`, `InGuestSelfMeasuredNonAuthoritative`) and fail-closed self-measurement refusal (`E_BOOT_ATTEST_SELF_MEASURE_NON_AUTHORITATIVE`) to `crates/noble-pcc-core/src/boot_attest_core.rs` (`verus --crate-type=lib --no-cheating`: `1742 verified, 0 errors`) and PVH `BuildUnikernelReceipt` + promotion gate in `crates/noble-lower/src/unikernel.rs`. r[PVHNET-ATTEST-01]
- [ ] [serial] Coordinator batch pin: register new `boot_attest_core` obligations in `xtask/src/verify_verus.rs` and `scripts/verus-reviewed-properties.json`, and run live CHV/QEMU `check-coverage-gate --require-provenance` after Wave-5 merge. r[PVHNET-ATTEST-01]
