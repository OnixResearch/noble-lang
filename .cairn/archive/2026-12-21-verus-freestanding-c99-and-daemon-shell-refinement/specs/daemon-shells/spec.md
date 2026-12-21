# Verified bare-metal container ABI and Verus crash-safe effect-trace refinement for all 5 daemon shells

## ADDED Requirements

### Requirement: DSHELL-C99-01
r[DSHELL-C99-01]

Bare-metal `.npkg`/`.nsto` verification MUST eliminate unverified hand-written C99 parsing either by linking a Verus-verified `#![no_std]` zero-alloc `staticlib` across `x86_64`/`aarch64`/`riscv64`/`wasm32` bare-metal targets or by proving memory safety and bit-exact equivalence of `noble_npkg_core.h` under Frama-C/WP.

#### Scenario: DSHELL-CASE-01 bare-metal C consumer verifies fixtures with zero unverified C parser code

- GIVEN a freestanding `-ffreestanding -nostdlib -std=c99` consumer linked against the verified bare-metal staticlib
- WHEN compiled across `x86_64-unknown-none`, `aarch64-unknown-none`, and `wasm32-unknown-unknown` and tested against all 86 `.npkg`/`.nsto` fixtures
- THEN all 3 freestanding targets build cleanly (`check-zero-posix` PASS) and match 86/86 Verus verdicts bit-for-bit

### Requirement: DSHELL-TRACE-01
r[DSHELL-TRACE-01]

`crates/noble-pcc-core/src/daemon_shell_trace_core.rs` MUST prove in Verus (`0` errors, `0` `assume`/`admit`/`external_body`) that the I/O port call sequences of all 5 daemons preserve OTS anti-reuse, atomic slot recovery, HTTP policy enforcement, and gossip quotas even under arbitrary crash/interruption between syscalls.

#### Scenario: DSHELL-CASE-02 crash between journal write and signature emission preserves OTS anti-reuse by proof

- GIVEN a modeled power-loss crash at every step of `noble-human-signer`'s signing sequence
- WHEN checked by Verus in `daemon_shell_trace_core.rs`
- THEN Verus proves that upon recovery, the leaf index strictly advances and no OTS index can ever be signed twice

### Requirement: DSHELL-REPLAY-01
r[DSHELL-REPLAY-01]

All 5 standalone tools MUST route 100% of side effects through typed hexagonal port traits and pass crash-injection trace replay confirming exact adherence to the Verus-verified trace automaton.

#### Scenario: DSHELL-CASE-03 deterministic crash-injection replay across all 5 daemon shells passes

- GIVEN simulated crashes injected at every port-call boundary in `noble-execd`, `noble-agent-firewall`, `noble-human-signer`, `noble-iroh-store`, and `noble-pack`
- WHEN replayed by the deterministic chaos harness
- THEN 100% of post-crash states satisfy the Verus core invariants with zero unmodeled side effects
