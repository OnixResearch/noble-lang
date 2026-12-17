## Why

Even after Verus-verifying the inner state machines of all 5 standalone tools (`execd_slot_core`, `firewall_http_core`, `ceremony_journal_core`, `gossip_peer_core`) and adding opt-in `libnoble_verify_abi`, two concrete check-instead-of-proof gaps remain at the host/bare-metal boundary:
1. Freestanding C99 `tools/noble-pack/include/noble_npkg_core.h` (used on bare-metal targets without Rust) has **no formal C proof** (checked only by `-std=c99 -Werror` compilation and fixture tests).
2. The outer OS/filesystem/network/crash-recovery shells of `tools/noble-execd`, `tools/noble-agent-firewall`, `tools/noble-human-signer`, `tools/noble-iroh-store`, and `tools/noble-pack` are checked only by integration/E2E tests and `noble-chaoscontrol-dst`, with no formal refinement proof connecting their syscall/effect traces to their Verus-verified pure cores.

## What Changes

- Either formally verify `tools/noble-pack/include/noble_npkg_core.h` (via Frama-C/WP ACSL memory-safety + functional equivalence proofs to `npkg_header_core.rs`) OR replace bare-metal C99 container parsing with a Verus-verified `#![no_std]` zero-alloc static library (`libnoble_verify_abi_baremetal.a` targeting `x86_64/aarch64/riscv64/wasm32-unknown-none`) leaving only a 1-screen C header binding. r[DSHELL-C99-01]
- Author a Verus-verified hexagonal effect-trace refinement layer (`crates/noble-pcc-core/src/daemon_shell_trace_core.rs`) formalizing POSIX/crash-recovery port traces (`fsync`/`rename`, socket read/write, slot lock/release, OTS journal write-before-sign) for all 5 daemon shells and proving every shell action refines its Verus-verified pure core under crash/interruption at any syscall boundary. r[DSHELL-TRACE-01]
- Wire deterministic fault-injection crash-trace replay tests across all 5 standalone tools verifying 1-to-1 correspondence between real OS port calls and the Verus-verified trace model (`0` unmodeled side effects). r[DSHELL-REPLAY-01]

## Impact

Eliminates unverified hand-written C99 container parsing on bare-metal targets and closes the shell-to-core refinement gap across all 5 Noble security daemons.
