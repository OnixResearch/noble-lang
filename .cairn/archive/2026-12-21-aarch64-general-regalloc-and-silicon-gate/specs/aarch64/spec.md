# General-purpose AArch64 register allocation, native refinement, and ARM64 parity gate

## ADDED Requirements

### Requirement: A64GEN-REGALLOC-01
r[A64GEN-REGALLOC-01]

`crates/noble-lower` MUST provide a general-purpose AAPCS64 register allocator and `locations/v2` reporter compiling arbitrary admissible `.nssa` kernels (loops, spills, `call_sw`, big-endian loads/stores) strictly through typed `A64Inst` constructors with zero `unsafe` and zero raw byte sites.

#### Scenario: A64GEN-CASE-01 corpus kernels compile cleanly to AAPCS64 with valid locations/v2

- GIVEN the admissible `.nssa` corpus (including `byte_levenshtein`, `literal_find`, `kv_slot_commit`, and `resp_cmd_router`)
- WHEN lowered via `noble-lower --target aarch64`
- THEN all kernels emit valid AAPCS64 ELF64 `.o`/`.npkg` slices with `100%` `llvm-mc 21.1.8` decode agreement and consistent `locations/v2` reports

### Requirement: A64GEN-REFINE-01
r[A64GEN-REFINE-01]

`Aarch64NativeRefine.lean` MUST prove a sound single-pass validator over `Aarch64PureSem` checking AAPCS64 machine bytes against `.nssa` semantics with concrete `peakStackFn` and closed-form `InclusiveNativeInstructions` bounds, passing triple-kernel Lean 4.35 replay (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`, `0` native axioms).

#### Scenario: A64GEN-CASE-02 tampered AArch64 callee-saved restore rejected fail-closed

- GIVEN a compiled AArch64 kernel whose epilogue omits restoring `x19` or mutates a read-only input buffer
- WHEN checked by `Aarch64NativeRefine.validate`
- THEN the validator rejects the binary fail-closed and refuses certification

### Requirement: A64GEN-SILICON-01
r[A64GEN-SILICON-01]

Every newly compiled AArch64 codegen path MUST pass `>= 5,000` `PROT_NONE` guard-page + poisoned-stack differential executions (`0` mismatches, `0` SIGSEGV, `0` `x19..x28`/`sp`/`lr` clobbers) with explicit host-vs-emulated provenance typing.

#### Scenario: A64GEN-CASE-03 poisoned-stack AAPCS64 differential parity passes 5,000 calls

- GIVEN compiled AArch64 `.npkg` slices executed under `PROT_NONE` guard pages and `0xA5A5A5A5DEADBEEF` stack poisoning
- WHEN 5,000 randomized differential calls run against the `.nssa` reference evaluator
- THEN all 5,000 calls match bit-for-bit with zero crashes and zero callee-saved register clobbers
