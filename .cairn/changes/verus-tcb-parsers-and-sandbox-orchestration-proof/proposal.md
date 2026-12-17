## Why

While `noble-pcc-elf-core` and `noble-pcc-core` now carry `1,500` Verus-verified items (`503` named obligations), the surrounding Rust TCB glue — `crates/noble-ssa-ast` (`.nssa` lexer and recursive-descent parser), `crates/noble-verify-core` (`~28k` LOC of strict JSON, `ExportDag`, `.npkg`, `.nsto`, `witness_envelope`, and `recipe` wire parsers), and `crates/noble-pcc` (`16,396` LOC of `VerifiedBaseOleanStage`, `ReleaseChecker`, triple-kernel dispatch, and `bwrap`+`prlimit`+cBPF seccomp filter construction) — is still verified only by unit tests and CI gates, not formal Verus proofs.

## What Changes

- Author and Verus-verify `#![no_std]` wire/syntax parser cores for (1) strict RFC 8259 JSON (`strict_json_core.rs`: zero duplicate keys, zero leading-zero ints, bounded depth), (2) `ExportDag` & `witness_envelope` wire decoding (`export_dag_parse_core.rs`), and (3) the `.nssa` lexer + recursive-descent parser (`nssa_parser_core.rs`, proving whole-input exhaustion, deterministic AST canonicalization, and zero-panic parsing). r[TCBGLUE-PARSE-01]
- Author and Verus-verify the pure decision state machines inside `crates/noble-pcc`: `base_olean_stage_core.rs` (zero disk TOCTOU cache-key + manifest + `0500` staged `LEAN_PATH` order invariant), `seccomp_cbpf_core.rs` (exact cBPF seccomp-bpf instruction generation proving every disallowed syscall defaults to `SECCOMP_RET_KILL_PROCESS` and zero network/exec escape), and `release_checker_core.rs` (multi-kernel quorum + `ReleaseReceipt` minting preconditions). r[TCBGLUE-SANDBOX-01]
- Wire all 6 new Verus cores into `crates/noble-ssa-ast`, `crates/noble-verify-core`, and `crates/noble-pcc`, shrinking unverified Rust TCB glue monotonically (`crates/noble-pcc/src/` prod LOC ratcheted strictly below `16,396`) with `verify-verus` 0 errors and `check-zero-posix` (`7/7`). r[TCBGLUE-WIRE-01]

## Impact

Converts the remaining outer Rust TCB parsers, cache-staging invariants, cBPF seccomp filter builder, and multi-kernel admission glue from test-checked Rust into Verus-verified `#![no_std]` cores.
