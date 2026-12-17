## Phase 1: Verus-Verified TCB Parsers

- [x] [parallel] Author and Verus-verify `strict_json_core.rs` and `export_dag_parse_core.rs` in `crates/noble-pcc-elf-core/src/` and wire into `crates/noble-verify-core/src/{witness_envelope,option_b_dag}.rs`. r[TCBGLUE-PARSE-01]
- [x] [parallel] Author and Verus-verify `nssa_parser_core.rs` (lexer + bounded recursive-descent parser + canonical AST) and wire into `crates/noble-ssa-ast/src/parser.rs`. r[TCBGLUE-PARSE-01]

## Phase 2: Verus-Verified Staging, cBPF Seccomp & Quorum Admission

- [x] [parallel] Author and Verus-verify `base_olean_stage_core.rs` and `seccomp_cbpf_core.rs` (proving `LEAN_PATH` order, manifest integrity, and default-kill cBPF semantics). r[TCBGLUE-SANDBOX-01]
- [x] [serial] Author and Verus-verify `release_checker_core.rs` (triple-kernel quorum + `ReleaseReceipt` minting invariants) and wire all 3 cores into `crates/noble-pcc/src/release/`. r[TCBGLUE-SANDBOX-01] r[TCBGLUE-WIRE-01]

## Phase 3: Pins, Lockfile & Downward LOC Ratchet

- [ ] [serial] Pin all new obligations in `cargo xtask verify-verus` + `verus-reviewed-properties.json`, update `docs/tcb.lock` + `docs/tcb-rule-ledger.json`, ratchet `noble-pcc` LOC ceiling strictly below `16,396`, and pass `check-tcb-hygiene` (`14/14`) + `check-zero-posix` (`7/7`). r[TCBGLUE-WIRE-01]
