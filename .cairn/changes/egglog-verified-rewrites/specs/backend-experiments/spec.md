# Verified pure-IR equality-saturation optimization via egglog

## ADDED Requirements

### Requirement: EGG-OPT-01
r[EGG-OPT-01]

Profile `EGG-P2` MAY run the untrusted `noble-egglog-worker` sidecar as an opt-in Datalog + equality-saturation optimization pass over pure, total, trap-free IR DAGs (`ngraph-i64/0` graphs with optional `ngraph-facts/0` and guard dominance, and `WIRE-GRAPH-01` known-graph compose-tree flattening) only when every transformation is backed by an independently verified native witness (`ngraph-cert/2`, `ngraph-cert/3`, `ngraph-cert-scoped/0`, or checked `wire-opt` witness).

- **Totality, guard order, and IEEE-754 boundaries.** `EGG-P2` MUST refuse any rule or subgraph containing partial/trapping operations (unchecked division/remainder, out-of-bounds access, or host effects) unless totality is established by a checked precondition. A rewrite MUST NOT eliminate, reorder, or introduce a trap or alter first-failing-guard observation order. Real-number ring axioms MUST NOT be applied to `ngraph-f32/0` (refused as `outside-profile`).
- **DAG-aware, monotone cost and quota preservation.** Extraction MUST preserve DAG sharing (avoiding tree-expansion `dup` blowup) and support target-aware DAG cost models (`nodes`, `belt` bounded by `MAX_CAPACITY`/`MAX_SAVE_SLOTS` and validated by `belt::check`, and `u32-pair` strength reduction). Every admitted optimization MUST guarantee non-increasing `(alloc_cost, step_cost)` demand relative to the unoptimized program so that no `F1`–`F4` quota refusal can be newly introduced, and Datalog `reflect_escapes` / `has_effect` / `is_data` guards MUST keep `reflect` and move-only resource boundaries intact.
- **Translation validation before codegen.** Before lowering an `EGG-P2`-optimized IR into `belt`, `schedule`, Wasm, C, or Cranelift/Wasmtime execution, Noble MUST independently verify the emitted `ngraph-cert/*` / `belt::check` / `wire-opt` witness against the original admitted IR and bind original digest, optimized digest, and witness digest into the artifact-correspondence record. On witness failure or producer exhaustion, Noble MUST fail closed (falling back to unoptimized IR only when explicitly configured, recording `optimization: "skipped"`).

#### Scenario: EGG-CASE-06 pure ngraph algebraic and CSE optimization with verified cert and belt check

- GIVEN a pure `I64` `ngraph-i64/0` DAG computing `((x * 2) + (x * 2)) + 0` (and shared multi-output expressions)
- WHEN optimized via `noble ngraph optimize` with `noble-egglog-worker`
- THEN `EGG-P2` extracts a reduced equivalent DAG under the selected cost model (`nodes`, `belt`, or `u32-pair`), emits a `ngraph-cert/3` derivation that passes `noble_ngraph::cert::check_algebraic_chained`, passes `belt::check`, and produces identical observed outputs across reference, compiled, and belt evaluators

#### Scenario: EGG-CASE-07 trapping subexpression not eliminated and guard order preserved

- GIVEN an expression containing a potentially trapping division `(a / b) * 0` or a guarded `ngraph-i64/0` graph with a guard pinning an operand before a downstream fold
- WHEN evaluated by `EGG-P2`
- THEN `(a / b) * 0` refuses `mul_zero` erasure (preserving the exact trap when `b = 0`), and the guarded `ngraph-i64/0` graph only folds nodes strictly dominated by the guard (`g < n`) via `ngraph-cert-scoped/0`, preserving first-failing-guard observation

#### Scenario: EGG-CASE-08 quota-increasing rewrite refused

- GIVEN a rewrite candidate (such as distributing a shared composite allocation across two branches) whose checked `(alloc_cost, step_cost)` delta is strictly positive
- WHEN `EGG-P2` evaluates the candidate under the monotone quota policy
- THEN the candidate is rejected before extraction and cannot cause an `F1`–`F4` quota regression relative to the unoptimized baseline
