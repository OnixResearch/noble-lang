## Phase 1: Verus-Verified `.npkg` v3 Wire Format (`npkg_header_core.rs`)

- [ ] [serial] Add `.npkg` v3 header & mandatory 1-to-1 `(isa_slice, exported_symbol) -> NLD1` proof-table verification to Verus-verified `crates/noble-pcc-elf-core/src/npkg_header_core.rs` and `crates/noble-verify-core/src/npkg_core.rs`; pin all new obligations in `cargo xtask verify-verus`. r[NPKGV3-WIRE-01]

## Phase 2: Unconditional Embedded `NLD1` Replay Across All Loaders

- [ ] [serial] Wire mandatory `#![no_std]` `NoStdLeanKernel` replay of all embedded `NLD1` deltas before `mprotect(RX)` into `tools/noble-verify-abi/`, `crates/noble-witness-check/`, `crates/noble-embed/`, `tools/noble-execd/`, and C/Python/Bun/Go SDKs, adding compromised-key forgery negative tests. r[NPKGV3-LOADER-01]

## Phase 3: Producer Enforcement & Legacy Unreplayed Retirement

- [ ] [serial] Update `tools/noble-pack/` and `noble build` to emit `.npkg` v3 exclusively, reject legacy unreplayed v1/v2 containers in production loaders (`E_NPKG_LEGACY_UNREPLAYED_RETIRED`), benchmark 14-symbol cold-load latency (`< 25 ms`), and pass `verify-verus`, `check-zero-posix` (`7/7`), and `check-tcb-hygiene` (`14/14`). r[NPKGV3-PACK-01]
