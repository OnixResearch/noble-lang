# Design: `v1.0` Production-Readiness Capstone Gate & Pass-3 Adversarial Audit

## 1. Unified Release Gate Architecture (`workflows/noble-v1-release-gate.ncl`)

```text
  Clean-Tree Release Commit (HEAD, zero unstaged changes, zero stray .olean)
    ├── Node 1: `nix flake check --offline -L` (all 33+ pure-sandbox checks,
    │           incl. every triple-kernel Lean 4.35 module & live Yosys RTL equiv)
    ├── Node 2: `cargo xtask verify-verus` (13 pinned /nix/store/ closure hashes,
    │           0 errors, 100% obligations + verus-ast-audit --strict-pin-tokens)
    ├── Node 3: `cargo xtask verify-vermilion-core` (100% userland Verus TCB modules,
    │           exact per-module status, zero aggregate masking)
    ├── Node 4: `cargo xtask check-tcb-hygiene` (14/14 PASS, noble-pcc <= 16,463)
    │           + `check-zero-posix` (7/7 PASS) + `check-tcb-rule-ledger` (0 errors)
    │           + `lean-core-uniqueness` (0) + `lap-constructor-audit` (0)
    │           + `vein --find-semantic-drift` (0 high-confidence findings)
    ├── Node 5: Clean-room zero-Lean consumer bundle `spec_verified` replay
    │           (all 14 crypto + parse + fat x86_64/aarch64 symbols + 4 tamper controls)
    └── Merge + Condition Gate -> Mint commit-bound `v1.0` Release Evidence Receipt
```

## 2. Pass-3 Adversarial Red-Team Audit Protocol

An independent read-only audit squad inspects 5 disjoint tracks armed with all 18 Never-Regress TCB invariants (Vault #02 §7):
1. **Verus Cores & AST Gate:** Hunt `spec fn` truncation, weak `ensures`, `cfg` escapes, unverified glue bypassing Verus cores, and `tcb-rule-ledger` gaps.
2. **Embedded `#![no_std]` CIC Kernel & Weakening/Fuel:** Hunt CIC positivity/recursor/`Quot`/`Prop`-irrelevance/cache/fuel-monotonicity exploits in `NoStdLeanKernel` & `NLD1` replay.
3. **Lean 4.35 Native Proofs & ISA Correspondence:** Hunt vacuous preconditions, fixed-harness/oracle shortcuts, missing callee-saved/stack/flag checks, and `llvm-mc 21.1.8` encoding drift across x86-64, AArch64, WASM, and Yosys RTL.
4. **Monotonicity & Concurrency Lifecycle:** Hunt repackage authority amplification, multi-hop RSI rollback, missing cross-core TLB shootdown, and post-crash nonce reuse.
5. **Release Bundles, Loaders & Daemons:** Hunt `libnoble_verify_abi` FFI bounds/TOCTOU, dev-key acceptance, missing-symbol credit transfer, and daemon HTTP/ceremony/gossip bypasses.

**Hard Exit Criterion:** `0` open P0 and `0` open P1 findings, with every finding closed at the type/proof level (not ad-hoc string checks) and re-verified on a single clean commit.
