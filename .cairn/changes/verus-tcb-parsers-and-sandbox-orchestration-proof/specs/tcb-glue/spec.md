# Verus proofs for TCB parsers (`.nssa`, JSON, `ExportDag`), `.olean` staging, and cBPF seccomp sandbox orchestration

## ADDED Requirements

### Requirement: TCBGLUE-PARSE-01
r[TCBGLUE-PARSE-01]

Strict RFC 8259 JSON parsing, `ExportDag`/`witness_envelope` wire decoding, and the minimal TCB `.nssa` lexer/parser MUST be backed by Verus-verified `#![no_std]` cores proving zero-panic termination, bounded nesting, duplicate-key/leading-zero refusal, and canonical AST determinism.

#### Scenario: TCBGLUE-CASE-01 adversarial JSON and NSSA inputs rejected with proved panic-freedom

- GIVEN malformed JSON (duplicate keys, leading-zero numbers, depth > 64) and malformed `.nssa` (trailing tokens, uninitialized reads, nesting > 64)
- WHEN parsed through `strict_json_core`, `export_dag_parse_core`, and `nssa_parser_core`
- THEN all malformed inputs fail closed with exact error variants and zero panics, guaranteed by Verus proofs

### Requirement: TCBGLUE-SANDBOX-01
r[TCBGLUE-SANDBOX-01]

`VerifiedBaseOleanStage` (`LEAN_PATH` ordering + manifest BLAKE3 binding), cBPF seccomp filter construction (`seccomp_cbpf_core`), and triple-kernel `ReleaseChecker` quorum admission MUST be Verus-verified (`0` errors, `0` `assume`/`admit`/`external_body`).

#### Scenario: TCBGLUE-CASE-02 cBPF seccomp filter proved fail-closed for all unallowlisted syscalls

- GIVEN the cBPF filter instruction slice emitted by `seccomp_cbpf_core`
- WHEN verified by Verus over all 64-bit syscall numbers and architectures
- THEN Verus proves wrong-arch and every unallowlisted syscall (including `socket`/`connect`/`execve`/`ptrace`) returns `SECCOMP_RET_KILL_PROCESS`

### Requirement: TCBGLUE-WIRE-01
r[TCBGLUE-WIRE-01]

`crates/noble-ssa-ast`, `crates/noble-verify-core`, and `crates/noble-pcc` MUST delegate directly to the new Verus cores, strictly shrinking unverified TCB glue LOC (`noble-pcc` `prod_loc < 16,396`) while passing `verify-verus`, `check-tcb-hygiene` (`14/14`), and `check-tcb-rule-ledger` (`0` errors).

#### Scenario: TCBGLUE-CASE-03 TCB lock and rule ledger confirm Verus coverage of wired glue

- GIVEN the workspace after wiring all 6 new Verus cores
- WHEN `cargo xtask verify-verus`, `check-tcb-hygiene`, and `noble-ci-gates check-tcb-rule-ledger` execute
- THEN all gates pass with ratcheted Verus obligation count and strictly lower unverified `noble-pcc` LOC
