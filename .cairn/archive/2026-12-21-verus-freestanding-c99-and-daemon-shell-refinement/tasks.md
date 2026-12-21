## Phase 1: Verified Bare-Metal Container ABI

- [x] [serial] Build freestanding `#![no_std]` `staticlib` targets (`x86_64-unknown-none`, `aarch64-unknown-none`, `riscv64gc-unknown-none-elf`, `wasm32v1-none`) backed directly by Verus-verified `noble-pcc-elf-core` (`npkg_header_core` + `nld1_nfat_core`) and wire bare-metal C99 delegation in `tools/noble-pack/include/noble_npkg_core.h` (`NOBLE_NPKG_CORE_VERUS_BAREMETAL_ABI_ACTIVE`), keeping `check-zero-posix` (`7/7`) green. r[DSHELL-C99-01]

## Phase 2: Verus Crash-Safe Daemon Shell Trace Refinement

- [x] [serial] Author and Verus-verify `crates/noble-pcc-core/src/daemon_shell_trace_core.rs` (`verus --crate-type=lib --no-cheating crates/noble-pcc-core/src/lib.rs`: `1773 verified, 0 errors`, `0` proof bypasses) proving crash-safe effect-trace refinement for `noble-execd`, `noble-agent-firewall`, `noble-human-signer`, `noble-iroh-store`, and `noble-pack` (Note: Verus pin registration in `xtask/` + `scripts/verus-reviewed-properties.json` batched by coordinator post-merge). r[DSHELL-TRACE-01]

## Phase 3: Port Isolation & Crash-Injection Replay Suite

- [x] [serial] Enforce zero ambient I/O outside hexagonal adapters across all 5 tools, run deterministic crash-injection trace replay across every syscall boundary (`0..N`) in `tools/{noble-execd,noble-agent-firewall,noble-human-signer,noble-iroh-store,noble-pack}/tests/daemon_shell_trace_replay.rs`, and verify `check-tcb-hygiene` (`14/14`) + `check-zero-posix` (`7/7`) + all 6 tool test suites. r[DSHELL-REPLAY-01]
