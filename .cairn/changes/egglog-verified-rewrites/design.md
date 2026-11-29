# Design: Untrusted `egglog` Verified Rewrites (`EGG-P1` Contextual Proof Search & `EGG-P2` Datalog/DAG Pure-IR Optimization)

## 1. Grounded Baseline (`95eac96c`)

This design is grounded on `OnixResearch/noble-lang` `main` at `95eac96c3f76549a41e69f1f8cd96f061853d1b4` (Push D):

- **Intrinsic & reusable-call proofs (`preuse-r3`, `crates/noble-contracts/src/intrinsic/named_v3.rs`)**:
  - `Sort3` admits strictly `{I64, Boolean}` (no `Pair` sort).
  - `Term3` admits strictly `{Input, Output, Bound, Ghost, I64, BoolLit, Add, Sub, Mul, Equals}` (no term-level `&&` or `!`; `And`/`Not`/`Lt`/`Le`/`Eq` live in `Prop3`).
  - `Rule3` admits strictly 3 built-in rules: `bv-add-assoc`, `bv-add-comm`, `bv-mul-add`, plus `refl`, `subst`, `apply`, `use` (resolving up to `MAX_FACTS = 64` local facts and `MAX_LEMMA_USES = 16` exported logical lemmas), and `by-true`.
  - Lowering (`named_v3/lower.rs`) produces closed, tactic-free Lean terms checked by the pinned Lean 4.35.0 consumer under `[propext, Classical.choice, Quot.sound]`.
- **MC1 external proof path (`crates/noble-cli/src/workflow.rs`)**: `noble verify CONTRACT --proof FILE` checks a producer-supplied Lean module against the host's independently regenerated `MC1Obligation.claim` inside `crates/noble-cli/src/sandbox/` (`bwrap` + `prlimit` + `systemd-run`).
- **Existing DAG rewrite certificates (`crates/noble-ngraph/src/cert.rs` & `cert/scoped.rs`)**:
  - `ngraph-cert/0..2` provides a Lean-modeled (`GraphRewrite.lean`, `Certificate.lean`, `CertificateCodec.lean`, `CertificateChained.lean`) DAG rewrite checker with chained intermediate digests and checker-derived unreachable pruning (`FoldAddConstants`, `NeutralAddLeft`, `NeutralMulRight`).
  - `ngraph-cert-scoped/0` provides guard-scoped and input-fact-scoped in-place folds (`GuardedRewrite.lean`), preserving first-failing-guard observation order.
  - `belt::check` (`crates/noble-ngraph/src/belt.rs`, `MAX_CAPACITY = 64`, `MAX_SAVE_SLOTS = 8`) and `schedule::check` (`crates/noble-ngraph/src/schedule.rs`) independently validate lowered instruction streams against `CheckedGraph`.
- **Proof-automation scaffolding (`proof-automation-diagnostics`)**: Untrusted producers emit candidate explicit Noble proof text or `MC1Proof.lean` modules directly into the existing checker (`check_batch_with_budgets` + pinned Lean 4.35.0 consumer); editor-only `noble-proof-editor/v1` holes, `noble obligations`, and `noble goal-view` provide the trusted obligation substrate.
- **Allocation & quota failure split (`allocation-strategy-contract`)**: Distinct `F1`–`F4` refusal classes.
- **Known-graph wiring (`resource-safe-wiring-laws`)**: `WIRE-GRAPH-01` observes that 63 left-nested `compose`s hit `runtime-exhausted` on `recipe leaves`, `reflect` observes recipe shape (`[ 1 1 + ] reflect != [ 2 ] reflect`), and non-`Data` values (`Resource`, `LiveRef`) reject `dup`/`drop`/`quote`.
- **TCB & build constraints**: `noble-kernel` and `noble-contracts` are `no_std`, Aeneas-extracted, and subject to Octet's deny-all lint + `8,192`-item unit cap (`noble_contracts` sits at `8,175 / 8,192`). `policy/tool-selection.json` hash-pins `crates/noble-cli/src/main.rs` and `workflow/intrinsic.rs`.

## 2. Core Architectural Principle: Zero New Trusted Lowerers

Instead of inventing a new trusted `"Noble Witness Lowerer"` in the TCB, witness lowering lives **inside the untrusted `noble-egglog-worker` sidecar**. Every output artifact is a **native Noble witness** validated directly by Noble's existing independent checkers:

```text
  Trusted Noble Input:
   - CheckedGraph (`ngraph-i64/0` + facts/guards)
   - OR Prepared Obligation (`MC1` claim / `preuse-r3` hole + facts + lemmas)
   - OR Pure `wire@1` Stack Graph (`reflect_escapes` / `has_effect` / `is_data` tags)
                  │
                  ▼  (strict JSON query; disjoint producer budget pool)
   ┌────────────────────────────────────────────────────────────┐
   │  noble-egglog-worker (UNTRUSTED standalone Rust binary)    │
   │  - Built outside root Cargo workspace (`tools/egglog-worker`)
   │  - Links `egglog 3.0`; runs in `sandbox.rs`                │
   │    (`bwrap` + `prlimit` + `systemd-run`, no network)       │
   │  - Equality saturation + Datalog relations + DAG extractor │
   │  - Translates internal proof/derivation steps to native    │
   │    Noble witnesses (fail-closed if budget exceeded)        │
   └─────────────────────────┬──────────────────────────────────┘
                             │ returns ONE native Noble witness:
                             │  • `ngraph-cert/3` + `ngraph-cert-scoped/0`
                             │  • `preuse-r3` explicit source term
                             │  • tactic-free `MC1Proof.lean`
                             │  • checked `wire-opt` step trace
                             ▼
   ┌────────────────────────────────────────────────────────────┐
   │  EXISTING Independent Trusted Checkers (ZERO new TCB)      │
   │  - `noble_ngraph::cert` (`ngraph-cert/2..3`, `scoped`)     │
   │  - `belt::check` / `schedule::check`                       │
   │  - `noble-contracts` `check_batch_with_budgets`            │
   │  - Pinned Lean 4.35.0 consumer under                       │
   │    `[propext, Classical.choice, Quot.sound]`               │
   └────────────────────────────────────────────────────────────┘
```

### Why a Thin Standalone Rust Worker (`tools/egglog-worker/`) Instead of Stock `egglog` CLI
1. **Proof extraction is a Rust API, not a stock CLI feature**: Stock `egglog` CLI does not emit linear `noble-eq-trace/v1` JSON or `ngraph-cert/*` envelopes. A small Rust worker binary invokes `egglog::EGraph`, enforces explicit node/e-class/iteration bounds, runs DAG-aware extraction, and serializes native Noble certificates directly.
2. **Zero workspace/TCB coupling**: Living outside the root Cargo workspace (`tools/egglog-worker/` has its own `Cargo.toml`/`Cargo.lock`) means `noble-kernel`, `noble-contracts`, root `Cargo.lock`, `reviewedVendor`, `native-assurance.json`, Aeneas extraction, and Octet's `8,192`-item cap are completely untouched.
3. **Full Linux process & cgroup isolation**: Reusing `crates/noble-cli/src/sandbox/` (`bwrap` + `prlimit` + `systemd-run --user --scope` with `MemoryMax`, `MemorySwapMax=0`, `TasksMax=64`, `--cpu`) guarantees hard OOM/timeout containment identical to Lean proof checking.
4. **Replay independence**: Retained evidence stores only the checked `ngraph-cert/3` derivation, explicit `preuse-r3` source term, or `MC1Proof.lean` proof — never `egglog` invocations.

## 3. Native Witness Targets & `ngraph-cert/3` DAG Algebra

### 3.1 `ngraph-cert/3`: Extended Algebraic Chained DAG Certificates
`ngraph-cert/0`, `ngraph-cert/1`, and `ngraph-cert/2` remain **unchanged** so every existing receipt, test, and corpus retains its exact meaning.

`ngraph-cert/3` (`ALGEBRAIC_CHAINED_REVISION = "ngraph-cert/3"`) extends `ngraph-cert/2` over admitted, total, guard-free `ngraph-i64/0` DAGs (`ngraph-sem/0` wrapping `BitVec 64` semantics), backed by strict-axiom Lean 4.35 theorems in `proofs/foundation/NobleFoundation/GraphRewriteAlgebra.lean`:

| Token | Rule | Local DAG Transformation (node `i`, operands `< i`) | Lean Theorem (`GraphRewriteAlgebra.lean`) |
| :--- | :--- | :--- | :--- |
| `0` | `FoldAddConstants` | `add(const x, const y)` → `const (x + y)` | `fold_add_constants` (existing) |
| `1` | `NeutralAddLeft` | `add(const 0, y)` → rewire uses to `y` | `neutral_add_left` (existing) |
| `2` | `NeutralMulRight` | `mul(x, const 1)` → rewire uses to `x` | `neutral_mul_right` (existing) |
| `3` | `FoldSubConstants` | `sub(const x, const y)` → `const (x - y)` | `fold_sub_constants` |
| `4` | `FoldMulConstants` | `mul(const x, const y)` → `const (x * y)` | `fold_mul_constants` |
| `5` | `NeutralAddRight` | `add(x, const 0)` → rewire uses to `x` | `neutral_add_right` |
| `6` | `NeutralSubRight` | `sub(x, const 0)` → rewire uses to `x` | `neutral_sub_right` |
| `7` | `NeutralMulLeft` | `mul(const 1, y)` → rewire uses to `y` | `neutral_mul_left` |
| `8` | `AbsorbMulZeroLeft` | `mul(const 0, y)` → `const 0` (total `ngraph-i64/0`) | `absorb_mul_zero_left` |
| `9` | `AbsorbMulZeroRight` | `mul(x, const 0)` → `const 0` (total `ngraph-i64/0`) | `absorb_mul_zero_right` |
| `10` | `CancelSubSelf` | `sub(x, x)` → `const 0` (total `ngraph-i64/0`) | `cancel_sub_self` |
| `11` | `AddComm` | `add(a, b)` → `add(b, a)` | `add_comm_node` |
| `12` | `MulComm` | `mul(a, b)` → `mul(b, a)` | `mul_comm_node` |
| `13` | `MulTwoToAdd` | `mul(x, const 2)` → `add(x, x)` | `mul_two_to_add` |
| `14` | `AddSelfToMulTwo` | `add(x, x)` (with `const 2` at `c`) → `mul(x, c)` | `add_self_to_mul_two` |
| `15` | `ShareDuplicate` | identical op at `u < v` → rewire uses of `v` to `u` | `share_duplicate_node` |

In addition, `ngraph-cert/3` preserves `PruneUnreachable` (checker-derived unreachable node removal) and composes cleanly with `ngraph-cert-scoped/0` (`FoldScoped` / `FoldPreflight`) when guards or input-validated single-value facts are present, without violating first-failing-guard observation order.

### 3.2 `EGG-P1`: Exact `preuse-r3` Alignment & Reviewed `bv64-algebra@1` Lemma Library
Because `named_v3.rs` admits only `Sort3::{I64, Boolean}`, `Term3` (no term `&&`/`!`, no `Pair`), and 3 built-in `Rule3` constructors (`bv-add-assoc`, `bv-add-comm`, `bv-mul-add`), `EGG-P1` operates on two exact targets without touching `noble-contracts`:

1. **`preuse-r3` target (`egg-p1-preuse`)**:
   - Consumes goals over `Term3`/`Prop3` plus up to `MAX_FACTS = 64` local facts (`(use fact_i)`) and explicitly imported reviewed logical lemmas from `fixtures/bv64-algebra.noble` (or user-provided verified modules).
   - Uses `egglog` Datalog relations to close `Eq` (via `(union ...)`) and `Lt`/`Le` (via congruence and reflexivity/transitivity) over the local facts alongside the admitted algebraic rules.
   - Emits explicit `preuse-r3` source terms (`subst`, `refl`, `apply`, `use`, `bv-add-assoc`, `bv-add-comm`, `bv-mul-add`) that splice directly into `(editor-hole LABEL)` and pass `check_batch_with_budgets` + Lean 4.35 independent recheck.
2. **MC1 target (`egg-p1-mc1`)**:
   - Consumes MC1 `BitVec 64` equational and contextual goals and emits a closed, tactic-free `MC1Proof.lean` term built strictly from `Eq.refl`, `Eq.symm`, `Eq.trans`, `congrArg`, and reviewed Lean 4.35 `BitVec` lemmas (`@BitVec.add_comm 64`, `add_assoc`, `add_zero`, `mul_comm`, `mul_assoc`, `mul_one`, `mul_zero`, `mul_add`, `add_mul`, `sub_self`, `add_sub_cancel`, `zero_add`, `one_mul`), checked by `noble verify --proof` under `[propext, Classical.choice, Quot.sound]`.

## 4. Datalog Analyses & DAG-Aware Extraction (Using the `"log"` in `egglog`)

1. **Contextual `facts` + `Lt`/`Le` closure (`EGG-P1`)**: Hypotheses from `scope.facts` enter `egglog` as `(union a b)` for `Eq(a, b)` and Datalog tuples `(Lt a b)` / `(Le a b)` propagated through e-class merges, allowing bridge discovery that mixes algebraic rewrites with callee postconditions.
2. **Joint algebraic + `ngraph-facts/0` + `guard_dominates` (`EGG-P2`)**: `guard_pins(guard_id, node_id, bits)` and `dominates(g, n)` (`g < n` in canonical node order) run in the same `egglog` fixpoint as `BitVec 64` algebraic rules. Constant values uncovered by algebraic simplification unlock guarded folds and vice versa, emitting checkable `ngraph-cert/3` + `ngraph-cert-scoped/0` chains.
3. **DAG-aware extraction for `belt` and `schedule`**: Rather than tree extraction (which duplicates `dup`-shared subexpressions and can exceed `belt`'s `MAX_CAPACITY = 64` / `MAX_SAVE_SLOTS = 8`), `noble-egglog-worker` supports three selectable DAG cost models:
   - `nodes`: minimize unique DAG node count (preserving CSE sharing),
   - `belt`: minimize `(unique_ops, estimated_live_width)` to keep belt spills low, then verify the lowered stream with `noble_ngraph::belt::check`,
   - `u32-pair`: cost `mul = 12`, `add/sub = 3`, `const/input = 1` (reflecting the `GPU-Map-Draft` u32-pair lowering cost model) to strength-reduce `x * 2 → x + x`.
4. **Effect / `reflect` / linearity-gated `WIRE-GRAPH-01` flattening (`wire-opt`)**: Datalog tables `reflect_escapes(e)`, `has_effect(e)`, `trapping(e)`, and `is_data(e)` gate concatenative stack laws (`compose` associativity/flattening, `[ ] compose → id`, `[ f ] dip [ g ] dip → [ f g ] dip`, `swap swap → id`) so flattening reduces recipe-leaf depth (avoiding O11-2's 63-composition exhaustion) while never rewriting across `reflect`, host effects, traps, or move-only `Resource`/`LiveRef` values.

### Soundness Boundaries for `EGG-P2` (Optimization)
1. **No trap erasure**: Rules that drop a subterm (`AbsorbMulZeroLeft/Right`, `CancelSubSelf`) are admitted ONLY on the total, guard-free `ngraph-i64/0` fragment (no `div`/`rem`, no host effects, no unchecked indexing). Any expression with a trapping operator or guarded node outside `ngraph-cert-scoped/0` refuses erasure and preserves exact trap/first-failing-guard observation order.
2. **No `F32` ring axioms**: IEEE-754 `ngraph-f32/0` is non-associative and NaN/`-0`-sensitive; `EGG-P2` refuses `ngraph-f32/0` as `outside-profile` rather than applying real-number algebra.
3. **No quota amplification**: Extraction enforces monotone `(alloc_cost(B) <= alloc_cost(A), step_cost(B) <= step_cost(A))` so optimization cannot convert an accepted run into an `F1`–`F4` refusal.
4. **No reflection/identity leakage**: Optimization runs behind `ACORR-TB-01` and never alters reflected source ASTs (`reflect`) or declared contract proof subjects.

## 5. Failure Modes & Outcome Taxonomy

| Condition | Outcome (`verify-module` v2 / `ngraph`) | Category | Checker Pool Charged? |
| :--- | :--- | :--- | :--- |
| Valid native witness accepted by existing checker + Lean 4.35 | `proved` / `ok` | `checked` | Yes (independent recheck) |
| Sidecar hits node/iter/RAM/time cap | `unknown` | `producer-exhausted` | No |
| Sidecar crashes / malformed JSON | `unknown` | `producer-internal` | No |
| Unknown rule / invalid cert / broken digest chain | `unknown` / `reject` | `producer-trace-invalid` | No (or local cert check) |
| Lowered term rejected by source/Lean checker | `unknown` | `rejected-term` | Yes |
| Goal contains effects / `F32` / partial ops / unsupported sorts | `unsupported` | `outside-profile` | No |
| Sidecar binary not installed / disabled | `unknown` | `producer-unavailable` | No |

## 6. Evaluation Scenarios (`EGG-CASE-01` .. `EGG-CASE-10`)

- **`EGG-CASE-01`**: Replay independence — `EGG-P1`-synthesized `MC1` and `preuse-r3` evidence replays cleanly with `noble-egglog-worker` absent, verified by pinned Lean 4.35 under `[propext, Classical.choice, Quot.sound]`.
- **`EGG-CASE-02`**: Producer exhaustion — tiny node/iteration cap returns `unknown / producer-exhausted` without charging checker pool.
- **`EGG-CASE-03`**: Adversarial tampered sidecar — invalid rewrite step (`add_comm` swapped onto `sub`, or forged `ngraph-cert/3` bits/rule) rejected fail-closed before acceptance.
- **`EGG-CASE-04`**: Multi-step `BitVec 64` bridge synthesis (`((a + b) * c) = (c * b + c * a)` plus contextual `facts` + `Lt`/`Le` goal) lowered to `MC1Proof.lean` and `preuse-r3` (`bv64-algebra@1` lemmas) and accepted by pinned Lean 4.35 under `[propext, Classical.choice, Quot.sound]`.
- **`EGG-CASE-05`**: Outside-profile refusal — effectful, `F32`, or trapping goal refused as `outside-profile` without invoking `egglog`.
- **`EGG-CASE-06`**: `EGG-P2` pure `ngraph-i64/0` algebraic + CSE reduction (`((x * 2) + (x * 2)) + 0` and multi-output shared DAG) emitting checked `ngraph-cert/3` + `belt::check` validation and reference/compiled parity.
- **`EGG-CASE-07`**: Trap & guard preservation — `(a / b) * 0` refuses `mul_zero` erasure; guarded `ngraph-i64/0` graph preserves first-failing-guard observation under joint Datalog `guard_dominates` + `ngraph-cert-scoped/0`.
- **`EGG-CASE-08`**: Quota monotonicity — allocation/step-increasing distribution rewrite rejected under monotone `(alloc_cost, step_cost)` policy.
- **`EGG-CASE-09`**: `WIRE-GRAPH-01` pure compose-tree flattening (`compose (compose f g) h` and 64-deep compose chain) with Datalog `reflect_escapes` / `has_effect` / `is_data` guards preserving `reflect` invariance and rejecting non-`Data` drops.
- **`EGG-CASE-10`**: Benchmark & overhead gate — measured saturation time, `ngraph-cert/3` check time, node/belt-instruction reduction, and `u32-pair` cost reduction across representative pure `ngraph-i64/0` workloads.

## 7. Phased Roadmap

1. **Phase 1 (Design & Spec Refinement)**: Align `egglog-verified-rewrites` with zero-TCB direct witness emission (`ngraph-cert/3`, `ngraph-cert-scoped/0`, `preuse-r3`, `MC1Proof.lean`), `named_v3.rs` scope, `sandbox.rs` (`systemd-run`), and Datalog/DAG extraction; validate with `cairn` and `tools/check-specs.mjs`.
2. **Phase 2 (`ngraph-cert/3` Lean Foundation & Rust Checker)**: Prove algebraic `BitVec 64` DAG rules in `proofs/foundation/NobleFoundation/GraphRewriteAlgebra.lean` (checked by pinned Lean 4.35) and implement `ngraph-cert/3` in `crates/noble-ngraph/src/cert.rs` with tamper/negative controls (`EGG-CASE-03`).
3. **Phase 3 (Standalone `tools/egglog-worker/` + `EGG-P1` & `EGG-P2` Wiring)**: Build out-of-workspace `noble-egglog-worker` on `egglog 3.0` supporting `ngraph-opt` (with Datalog `facts`/`guard_dominates` + DAG-aware `nodes`/`belt`/`u32-pair` extraction), `egg-p1-mc1`, `egg-p1-preuse` (with reviewed `fixtures/bv64-algebra.noble`), and `wire-opt` (with Datalog `reflect_escapes`/`has_effect`/`is_data` guards); wire sandboxed invocation into `noble-cli` (`sandbox.rs` `bwrap` + `prlimit` + `systemd-run`).
4. **Phase 4 (End-to-End Verification & Benchmarks)**: Execute `EGG-CASE-01` through `EGG-CASE-10` against pinned Lean 4.35, `noble_ngraph::cert`, and `belt::check`, renew `policy/source-inventory.{ncl,json}`, and pass workspace Nix checks.
