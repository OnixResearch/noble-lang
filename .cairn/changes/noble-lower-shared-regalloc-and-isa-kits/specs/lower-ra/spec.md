# Shared target-independent linear-scan RA, value-pinned facts, and compact ISA backend kits in `noble-lower`

## ADDED Requirements

### Requirement: LOWRA-CORE-01
r[LOWRA-CORE-01]

`crates/noble-lower/src/shared_ra/` MUST provide a deterministic, `#![forbid(unsafe_code)]`, target-independent hole-aware linear-scan register allocator, liveness/spill/frame planner, cycle-safe parallel-copy resolver, and `locations/v2` report builder with zero `#[allow(...)]` attributes and zero TCB dependencies.

#### Scenario: LOWRA-CASE-01 shared RA matches or improves x86-64 regalloc corpus parity and Zen 5 hardware checks

- GIVEN the admissible `.nssa` corpus lowered through `shared_ra` + the x86-64 `TargetBackendKit`
- WHEN verified by `NobleNativeRefineExt2` and executed across `>= 5,000` live AMD Zen 5 `PROT_NONE` + poisoned-stack differential runs
- THEN all kernels pass `NobleNativeRefineExt2` with zero code-size regression, `0` mismatches, `0` SIGSEGV, and `0` callee-saved clobbers

### Requirement: LOWRA-FACTS-01
r[LOWRA-FACTS-01]

`shared_ra` MUST propagate value-pinned `.nssa` refinement facts (range, alignment, non-null, read-only borrow masks) through internal MIR strictly below their justifying guards to elide redundant bounds checks and dead branches, while relying exclusively on downstream consumer-owned PCC validators (`NobleNativeRefine*`) for soundness.

#### Scenario: LOWRA-CASE-02 refinement-fact guard elision shrinks native bytes and still passes PCC

- GIVEN a `.nssa` kernel whose parameter carries a refinement type (`@type BufLen = u64 where 1 <= self && self <= 64`)
- WHEN compiled with `shared_ra` fact propagation enabled
- THEN redundant inner-loop range checks are elided, emitted `.text` shrinks monotonically, and consumer-owned `NobleNativeRefine` certifies the emitted machine bytes fail-closed

### Requirement: LOWRA-KITS-01
r[LOWRA-KITS-01]

`TargetBackendKit` MUST cleanly isolate ISA-specific register files, ABI rules, and constructor-audited typed instruction selection (`X86Inst`, `A64Inst`, `Rv64Inst`) so x86-64, AArch64, and RISC-V 64 share one allocator and `locations/v2` pipeline while passing `lap-constructor-audit` (`0` violations) and `llvm-mc 21.1.8` parity.

#### Scenario: LOWRA-CASE-03 same `.nssa` loop kernel lowers through shared_ra to x86-64 and AArch64 kits

- GIVEN a bounded-loop `.nssa` kernel with register pressure requiring spills and `call_sw`
- WHEN lowered via `shared_ra` with both the `x86_64` and `aarch64` `TargetBackendKit`s
- THEN both targets emit deterministic, `llvm-mc 21.1.8`-verified machine code and valid `locations/v2` reports from the same allocator with `0` `lap-constructor-audit` violations
