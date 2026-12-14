# Noble Rewrite-Trace Experiment

> **Scope:** Optional instruction-layer experiment implementing named length-changing peephole rewrite rules, deterministic content-addressed trace replay, and separate 2-run constant-time validation over the final optimized instruction stream.
>
> **TCB Boundary:** Strictly out of the trusted `noble-pcc` crate (`crates/noble-research` + standalone proof module `verification/gpu-lower/proofs/NobleRewriteTrace.lean`). Zero e-graphs inside `noble-pcc` (and zero e-graph search inside deterministic trace replay).

## 1. Architecture & Core Design Principle

Length-changing peephole rewrites (such as fusing a 4-instruction shift-or sequence into `rol r, k`, shrinking 4-byte `shl r, 1` (`REX.W C1 /4 01`) to 3-byte `shl r, 1` (`REX.W D1 /4`), or deleting dead-flag `add r, 0`) **necessarily change instruction fetch byte addresses** between the original and optimized programs (`NobleRewriteTrace.length_changing_rewrite_differs_fetch_trace`). Consequently, trace equality between original and optimized runs is the wrong constant-time specification.

Instead, verification factors cleanly into **two orthogonal, composable guarantees**:

1. **One-Time Functional Refinement per Peephole Rule + Deterministic Trace Replay (`replayTrace_sound`):**
   - Each peephole rule is a named straight-line window (`pattern -> replacement`) guarded by explicit computable side conditions:
     - `noInternalJumpTarget`: no jump in the program lands strictly inside `[offset, offset + pattern.length)`.
     - `flagsDeadAfter`: greatest-fixpoint backward RFLAGS liveness invariant proving RFLAGS are dead at `offset + pattern.length`.
     - `scratchRegDead`: greatest-fixpoint backward register liveness invariant proving the dead scratch register is non-`rax`, non-System-V-preserved, and overwritten or discarded before any read.
   - Functional soundness (`RuleLocalSound`) is proved **once per rule**; `applyRule_sound` and `replayTrace_sound` lift local soundness + side conditions + jump-target relocation (`relocateIndex`) to full-program functional refinement (`FunctionalEquiv`: identical `rax`, caller-visible `mem`, and all System V AMD64 preserved registers `rbx, rbp, r12..r15, rsp`) across arbitrary loops and branches.
2. **Separate 2-Run Constant-Time Validation on the Final Optimized Program (`validateOptimizedCt_sound`):**
   - Runs a forward CFG secrecy taint fixed-point analysis (`SecrecyLabel.pub | .sec`) over the **final optimized instruction stream** with fail-closed `.sec` defaults for unlabeled inputs.
   - Rejects any secret-dependent conditional branch (`jcc` on `.sec` flags -> `E_REWRITE_CT_SECRET_BRANCH`) and any secret-dependent memory address (`load64`/`store64` on `.sec` address register or `pushReg`/`popReg` on `.sec` `rsp` -> `E_REWRITE_CT_SECRET_MEM_ADDR`), while permitting branchless `cmov`.
   - Proves termination-insensitive 2-run observational non-interference: any two terminating runs of the final optimized program agreeing on public inputs emit **identical** observable leakage traces (`RtLeakEvent`: exact fetch byte PCs + branch outcomes + memory read/write addresses).

## 2. Formal Proof Inventory (`verification/gpu-lower/proofs/NobleRewriteTrace.lean`)

Reuses canonical System V AMD64 registers, flags, condition codes, and memory primitives directly from `X86_64RegAllocSem` (`0` duplicated core types under `noble-ci-gates lean-core-uniqueness`).

| Exported Theorem | Role | Axioms |
|---|---|---|
| `NobleRewriteTrace.ruleShiftOrToRol_sound` | One-time bitvector proof: `(mov tmp, r; shl r, k; shr tmp, 64-k; or r, tmp) -> rol r, k` (4 insns / 14 B -> 1 insn / 3–4 B) | `[propext, Quot.sound]` |
| `NobleRewriteTrace.ruleShiftByOneCompact_sound` | One-time proof: `shl r, 1` (`REX.W C1 /4 01`, 4 B) -> `shlOneCompact r` (`REX.W D1 /4`, 3 B) | `[propext, Quot.sound]` |
| `NobleRewriteTrace.ruleAddZeroElim_sound` | One-time proof: `add r, 0` (with `flagsDeadAfter`) -> `[]` (1 insn / 4 B -> 0 insns / 0 B) | `[propext, Quot.sound]` |
| `NobleRewriteTrace.applyRule_sound` | Single-step replay soundness with jump relocation & backward liveness invariants (loops + branches) | `[propext, Classical.choice, Quot.sound]` |
| `NobleRewriteTrace.replayTrace_sound` | Generic multi-step trace replay soundness preserving `rax`, `mem`, and all SysV callee-saved regs | `[propext, Classical.choice, Quot.sound]` |
| `NobleRewriteTrace.validateOptimizedCt_sound` | 2-run observational non-interference on final optimized program (fetch byte PCs + branches + mem addrs) | `[propext, Classical.choice, Quot.sound]` |
| `NobleRewriteTrace.length_changing_rewrite_differs_fetch_trace` | Proves length-changing rewrites alter fetch byte PCs between `orig` and `opt` | `[propext, Classical.choice, Quot.sound]` |
| `NobleRewriteTrace.gate_length_changing_rewrite_accepted` | **Gate 1:** 3-rule length-changing trace (`10 -> 6` insns, `35 -> 20` B) passes replay, functional refinement, CT, resource, and layout checks | `[propext, Classical.choice, Quot.sound]` |
| `NobleRewriteTrace.gate_secret_branch_rewrite_rejected` | **Gate 2:** Functionally equivalent secret-branch rewrite fails `validateOptimizedCt = false` + concrete 2-run leak counterexample | `[propext, Classical.choice, Quot.sound]` |
| `NobleRewriteTrace.gate_secret_addr_rewrite_rejected` | **Gate 3:** Functionally equivalent secret-indexed table-lookup rewrite fails `validateOptimizedCt = false` + concrete 2-run leak counterexample | `[propext, Classical.choice, Quot.sound]` |
| `NobleRewriteTrace.neg_interior_jump_target_rejected` | Negative control: jump landing inside `[off, off + patLen)` returns `none` | `[propext]` |
| `NobleRewriteTrace.neg_live_flags_add_zero_rejected` | Negative control: `add r, 0` before `jcc` (flags live) returns `none` | `[propext]` |
| `NobleRewriteTrace.neg_live_scratch_reg_shift_or_rejected` | Negative control: `tmp` read after window returns `none` | `[propext]` |

### Cold Triple-Kernel Verification Summary

- **Lean 4.35.0:** `0` errors, `0` warnings; all `13/13` exported theorems strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]` (`0 sorryAx`, `0` native `bv_decide`/`native_decide` axioms).
- **Export (`leanexport`):** `15,250,753` bytes (`SHA-256: fc948bacf21ce9dd442a9851905777b72a921528f48ddb1ec35bf7ee801ad5e9`).
- **Kernel 1 (`nanoda_bin`, strict 8 MiB stack `ulimit -s 8192`):** `Checked 3351 declarations with no errors`.
- **Kernel 2 (`con-ron --verified --jobs=1`):** `con-ron: accepted 2997 declarations (--verified)`.
- **Kernel 3 (`leanchecker-paranoid --fresh --verbose NobleRewriteTrace`):** verified clean (`replaying NobleRewriteTrace with --fresh`).

## 3. Content-Addressed Rule Store & Rust Replay Gate (`crates/noble-research`)

Implemented in `crates/noble-research/src/rewrite_trace.rs` (`#![forbid(unsafe_code)]`, `0` `#[allow(...)]`, `0` clippy warnings) with integration tests in `crates/noble-research/tests/rewrite_trace_gate.rs`:

- **Content-Addressed Rule Identity:**
  `RuleId = BLAKE3("noble-rewrite-rule/v1", canon{name, pattern, replacement, side_cond, lean_module, lean_theorem, theorem_export_digest})` computed via exhaustive struct destructuring (zero `..` wildcards).
- **Pure Trace Replay (`replay_and_validate_trace`):**
  Takes `(orig_prog, trace: &[RewriteStep], store: &RewriteRuleStore, pub_labels)` where each `RewriteStep` is `(offset, rule_id)`. Replays steps deterministically without any e-graph search, re-verifies every rule digest, enforces all side conditions + jump relocation, checks resource non-regression (`opt_insns <= orig_insns && opt_bytes <= orig_bytes`) and layout validity, and runs `validate_optimized_ct` on the final stream.

### Rust Gate Test Matrix (`crates/noble-research/tests/rewrite_trace_gate.rs` — 11/11 PASS)

| Test | Scenario | Expected Verdict / Error Code |
|---|---|---|
| `gate_length_changing_shift_or_to_rol_accepted` | `ruleShiftOrToRol` (`8 -> 5` insns) + forward jump relocation + differential `exec_logged` + 2-run CT check | **ACCEPTED** |
| `gate_length_changing_shift_by_one_compact_accepted` | `ruleShiftByOneCompact` (`4 B C1 -> 3 B D1`, `8 -> 7` B) + byte PC shift + 2-run CT check | **ACCEPTED** |
| `gate_length_changing_add_zero_elim_accepted` | `ruleAddZeroElim` (`3 -> 2` insns, `8 -> 4` B) with dead flags | **ACCEPTED** |
| `gate_combined_multi_step_trace_with_loop_relocation_accepted` | All 3 rules inside a counted public loop (`12 -> 8` insns) with backedge & exit relocation | **ACCEPTED** |
| `gate_secret_branch_rewrite_rejected` | Functionally equivalent `if secret == 0` branch (concrete leak verified) | **REJECTED** (`E_REWRITE_CT_SECRET_BRANCH`) |
| `gate_secret_mem_addr_rewrite_rejected` | Functionally equivalent secret-indexed table load & secret-addr store (concrete leak verified) | **REJECTED** (`E_REWRITE_CT_SECRET_MEM_ADDR`) |
| `gate_interior_jump_target_rejected` | Jump targeting offset 2 inside rewrite window `[1, 5)` | **REJECTED** (`E_REWRITE_INTERIOR_JUMP_TARGET`) |
| `gate_live_flags_violation_rejected` | `add rax, 0` before `jcc` and across `mov + jmp -> cmov` | **REJECTED** (`E_REWRITE_FLAGS_LIVE`) |
| `gate_live_scratch_reg_violation_rejected` | Scratch `r10` read after window + SysV callee-saved `rbx` scratch | **REJECTED** (`E_REWRITE_SCRATCH_REG_LIVE`) |
| `gate_unknown_and_tampered_rule_id_rejected` | Bit-flipped `RuleId`, mutated rule body, and unknown `RuleId` in trace | **REJECTED** (`E_REWRITE_RULE_DIGEST_MISMATCH` / `E_REWRITE_UNKNOWN_RULE_ID`) |
| `gate_resource_regression_rejected` | Expanding rewrite (`1 -> 2` insns) | **REJECTED** (`E_REWRITE_RESOURCE_REGRESSION`) |

## 4. Upstream Friction Audit

`Upstream Friction: none`
