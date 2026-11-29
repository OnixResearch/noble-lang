# Verified pure-IR equality-saturation optimization via egglog

## ADDED Requirements

### Requirement: EGG-OPT-01
r[EGG-OPT-01]

Profile `EGG-P2` MAY run the untrusted `egglog` sidecar as an opt-in optimization pass over pure, total, trap-free IR sub-graphs (`ngraph-ir` pure arithmetic graphs, `Pure` Noble expressions, and `WIRE-GRAPH-01` known-graph compose-tree flattening) only when every transformation is backed by a verified `noble-eq-trace/v1` witness.

- **Totality and trap preservation.** `EGG-P2` MUST refuse any rule or sub-graph containing partial/trapping operations (such as unchecked division/remainder, out-of-bounds memory access, or host effects) unless totality is already established by a checked precondition. A rewrite MUST NOT eliminate, reorder, or introduce a trap.
- **Monotone cost and quota preservation.** Every admitted optimization rewrite and cost-model extraction MUST guarantee non-increasing allocation and fuel/budget demand relative to the unoptimized program so that no `F1-logical-quota`, `F2-strategy-exhaustion`, `F3-memory-growth`, or `F4-engine-oom` refusal can be newly introduced by optimization, and reflection/proof identity boundaries remain intact.
- **Translation validation before codegen.** Before lowering an `EGG-P2`-optimized IR into Wasm, C, or Cranelift/Wasmtime execution, Noble MUST verify the emitted `noble-eq-trace/v1` equivalence witness against the original IR and bind both the original digest, optimized digest, and witness digest into the artifact-correspondence record. On witness failure or producer exhaustion, Noble MUST fail closed (refuse the opt-in verified-opt request or cleanly fall back to unoptimized IR only when explicitly configured with `--opt-fallback=unoptimized`, recording `optimization: "skipped"`).

#### Scenario: EGG-CASE-06 pure ngraph algebraic optimization with verified witness

- GIVEN a pure `I64` `ngraph-ir` sub-graph computing `((x * 2) + (x * 2)) + 0`
- WHEN compiled with opt-in `--opt-egglog`
- THEN `EGG-P2` extracts a reduced equivalent graph (e.g., `x * 4` or `(x + x) + (x + x)` per the declared cost model), emits a `noble-eq-trace/v1` witness that passes independent verification, and produces identical observed outputs across Wasm and `wasmtime-core` differential runs

#### Scenario: EGG-CASE-07 trapping subexpression not eliminated

- GIVEN a module containing a guarded or potentially trapping division expression `(a / b) * 0`
- WHEN compiled with `--opt-egglog`
- THEN `EGG-P2` refuses to apply `x * 0 -> 0` across the trapping subexpression, preserving the exact trap behavior when `b = 0`

#### Scenario: EGG-CASE-08 quota-increasing rewrite refused

- GIVEN a rewrite candidate (such as distributing a shared composite allocation across two branches) whose checked allocation-cost delta is strictly positive
- WHEN `EGG-P2` evaluates the candidate under the monotone quota policy
- THEN the candidate is rejected before extraction and cannot cause an `F1`–`F4` quota regression relative to the unoptimized baseline
