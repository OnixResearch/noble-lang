## Phase 1: Verified Bare-Metal Container ABI

- [ ] [serial] Build freestanding `#![no_std]` `staticlib` targets (`x86_64`/`aarch64`/`riscv64`/`wasm32-unknown-none`) backed directly by Verus-verified `noble-pcc-elf-core` and retire hand-written C99 parsing in `tools/noble-pack/include/noble_npkg_core.h` (or prove full Frama-C/WP equivalence), keeping `check-zero-posix` (`7/7`) green. r[DSHELL-C99-01]

## Phase 2: Verus Crash-Safe Daemon Shell Trace Refinement

- [ ] [serial] Author and Verus-verify `crates/noble-pcc-core/src/daemon_shell_trace_core.rs` proving crash-safe effect-trace refinement for `noble-execd`, `noble-agent-firewall`, `noble-human-signer`, `noble-iroh-store`, and `noble-pack`, and pin all obligations in `cargo xtask verify-verus`. r[DSHELL-TRACE-01]

## Phase 3: Port Isolation & Crash-Injection Replay Suite

- [ ] [serial] Enforce zero ambient I/O outside hexagonal adapters across all 5 tools, run deterministic crash-injection trace replay across every syscall boundary, and verify `check-tcb-hygiene` (`14/14`) + all 5 tool test suites. r[DSHELL-REPLAY-01]
