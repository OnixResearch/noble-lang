# Design: Untrusted `egglog` Verified Rewrites (`EGG-P1` Proof Search & `EGG-P2` Pure-IR Optimization)

## 1. Grounded Baseline (`95eac96c`)

This design is grounded on `OnixResearch/noble-lang` `main` at `95eac96c3f76549a41e69f1f8cd96f061853d1b4` (Push D):

- **Intrinsic & reusable-call proofs (`preuse-r3`, `00557938`)**: `crates/noble-contracts/src/intrinsic/named_v3/` lowers explicit rev-3 proof terms (`Eq.subst`, `BitVec.{add,sub,mul}`, `@BitVec.mul_add 64`, `BitVec.add_comm`, `BitVec.add_assoc`, nested `top -> mid -> leaf` composition) and checks them via the pinned Lean 4.35.0 consumer under strict axioms `[propext, Classical.choice, Quot.sound]`.
- **Proof-automation scaffolding (`proof-automation-diagnostics`, `72c2f0c0`)**: Editor-only `(editor-hole LABEL)` transport in `crates/noble-contracts/src/source/declared/state/register/logical.rs`, read-only obligation map (`noble obligations`), goal view (`noble goal-view`), and `verify-module --report-schema v2` outcomes (`proved`, `disproved`, `unknown`, `unsupported`, `error`).
- **Allocation & quota failure split (`allocation-strategy-contract`, `8b5dc6f8`)**: Distinct `F1-logical-quota`, `F2-strategy-exhaustion`, `F3-memory-growth`, and `F4-engine-oom` refusal classes across WAT & JS runtimes (`24/24` cases).
- **Deferred e-graph boundary (`partial-evaluation-v1` archive)**: `.cairn/archive/2026-11-15-partial-evaluation-v1/design.md` deferred e-graphs until a dedicated proof/effect/quota policy was authored.
- **Known-graph flattening (`resource-safe-wiring-laws`)**: `WIRE-GRAPH-01` requires any compose-tree flattening optimization to be validated by artifact correspondence (`ACORR-TB-01`) under the declared quota policy.
- **TCB & build constraints**: `noble-kernel` and `noble-contracts` are `no_std`, Aeneas-extracted (`verification/m4/`), and subject to Octet's deny-all lint + `8,192`-item unit cap (`policy/architecture.json`; `noble_contracts` currently sits at `8,175 / 8,192`).

## 2. Core Architectural Principle: Untrusted Search, Trusted Witness

Proof search (`EGG-P1`) and verified compiler optimization (`EGG-P2`) share a single mechanism:

```text
  Prepared Noble Goal or Pure IR (A)
                 │
                 ▼  (strict JSON / S-expr query; disjoint producer budget)
   ┌──────────────────────────────────────┐
   │  egglog sidecar binary (UNTRUSTED)   │  ← pinned in Nix; bwrap + prlimit;
   │  saturates reviewed rules + costs    │    no network; hard node/iter/RAM caps
   └─────────────────┬────────────────────┘
                     │ returns: candidate B + noble-eq-trace/v1 steps
                     ▼
   ┌──────────────────────────────────────┐
   │  Noble Witness Lowerer (TRUSTED)     │  ← maps each rule_id -> exact Lean lemma
   │  builds explicit Eq.trans/Eq.subst   │    (fail-closed on unknown/ill-typed step)
   └─────────────────┬────────────────────┘
                     │
                     ▼
   ┌──────────────────────────────────────┐
   │  Existing Source Checker + Pinned    │  ← checks exact regenerated claim under
   │  Lean 4.35 Consumer (TRUSTED)        │    [propext, Classical.choice, Quot.sound]
   └──────────────────────────────────────┘
```

### Why an External Sidecar (Not an In-Workspace Rust Dependency)
1. **Zero TCB expansion**: `noble-kernel` and `noble-contracts` never import `egglog`; Aeneas extraction and `no_std` remain completely unaffected.
2. **Zero Octet item-cap pressure**: `noble_contracts` has only 17 items of headroom (`8,175 / 8,192`); keeping the solver out-of-process avoids adding thousands of e-graph items or hundreds of crates to `noble-reviewed-offline-vendor`.
3. **Hard fault & memory isolation**: E-graph saturation can explode exponentially on adversarial inputs. Running `egglog` inside `bwrap` + `prlimit` (identical to how `noble` already isolates `lean`) guarantees clean OOM/timeout termination without risking the host process or checker pool.
4. **Replay independence**: Once a `noble-eq-trace/v1` witness is lowered into an explicit proof term and checked, retained evidence stores only the explicit proof/artifact — never `egglog` invocations.

## 3. Protocol: `noble-eq-trace/v1`

A `noble-eq-trace/v1` payload is a bounded, linear sequence of equational rewrite steps connecting `start_term` to `end_term`:

```json
{
  "schema": "noble-eq-trace/v1",
  "rule_catalog_revision": "<sha256 of pinned catalog>",
  "domain": "bitvec64-pure | ngraph-pure-i64 | wire-compose-pure",
  "start_digest": "sha256:...",
  "end_digest": "sha256:...",
  "steps": [
    {
      "rule_id": "bv64_mul_add",
      "direction": "ltr",
      "path": [0, 1],
      "bindings": { "a": "(var x)", "b": "(var y)", "c": "(lit 2)" }
    }
  ],
  "producer_stats": {
    "eclasses": 142,
    "enodes": 618,
    "iterations": 4,
    "elapsed_ms": 11
  }
}
```

### Checking Rules (Fail-Closed)
- `steps.len() <= MAX_TRACE_STEPS` (initially `128`).
- Every `rule_id` must exist in the pinned `rule_catalog_revision`; unknown IDs fail immediately with `producer-trace-invalid`.
- At step `i`, the subterm at `path` in `current_term` must syntactically match the instantiated LHS (if `ltr`) or RHS (if `rtl`) of `rule_id`, and substituting the opposite side produces `next_term`.
- After the final step, `current_term == end_term` (matching `end_digest`).
- In `EGG-P1`, the validated step list lowers deterministically into nested `Eq.trans` / `Eq.subst` / `congrArg` proof terms using the catalog's Lean lemma name (e.g., `@BitVec.mul_add 64`, `@BitVec.add_comm 64`), then goes through the existing `noble-contracts` checker + pinned Lean 4.35 consumer.
- In `EGG-P2`, every step additionally passes the domain's **totality** and **monotone cost** predicate before the lowered equivalence certificate is bound to the optimized IR artifact.

## 4. Reviewed Rule Catalog (`EGG-P1` Initial Slice)

Every rule in the catalog is a finite, universally quantified equation backed by a strict-axiom Lean lemma already in Lean 4.35 stdlib or `proofs/mc1/NobleContracts/`:

| `rule_id` | Equation (wrapping `BitVec 64` / `Bool` / Pair) | Lean Lemma | Side Condition |
| :--- | :--- | :--- | :--- |
| `bv64_add_comm` | `a + b = b + a` | `@BitVec.add_comm 64` | Total |
| `bv64_add_assoc` | `(a + b) + c = a + (b + c)` | `@BitVec.add_assoc 64` | Total |
| `bv64_add_zero` | `a + 0 = a` | `@BitVec.add_zero 64` | Total |
| `bv64_mul_comm` | `a * b = b * a` | `@BitVec.mul_comm 64` | Total |
| `bv64_mul_assoc` | `(a * b) * c = a * (b * c)` | `@BitVec.mul_assoc 64` | Total |
| `bv64_mul_one` | `a * 1 = a` | `@BitVec.mul_one 64` | Total |
| `bv64_mul_zero` | `a * 0 = 0` | `@BitVec.mul_zero 64` | Pure & trap-free `a` (`EGG-P2` only) |
| `bv64_mul_add` | `a * (b + c) = a * b + a * c` | `@BitVec.mul_add 64` | Total (`EGG-P2`: non-increasing cost only) |
| `bv64_add_mul` | `(a + b) * c = a * c + b * c` | `@BitVec.add_mul 64` | Total (`EGG-P2`: non-increasing cost only) |
| `bv64_sub_self` | `a - a = 0` | `@BitVec.sub_self 64` | Pure & trap-free `a` (`EGG-P2` only) |
| `bv64_add_sub_cancel` | `(a + b) - b = a` | `@BitVec.add_sub_cancel 64` | Pure & trap-free `b` (`EGG-P2` only) |
| `bool_and_comm` | `p && q = q && p` | `Bool.and_comm` | Total |
| `bool_and_assoc` | `(p && q) && r = p && (q && r)` | `Bool.and_assoc` | Total |
| `bool_not_not` | `!!p = p` | `Bool.not_not` | Total |
| `pair_fst` | `fst (pair a b) = a` | `Prod.fst` (definitional) | Pure & trap-free `b` (`EGG-P2` only) |
| `pair_snd` | `snd (pair a b) = b` | `Prod.snd` (definitional) | Pure & trap-free `a` (`EGG-P2` only) |

### Soundness Boundaries for `EGG-P2` (Optimization)
1. **No trap erasure**: Rules that drop a subterm (`bv64_mul_zero`, `bv64_sub_self`, `pair_fst`, `pair_snd`) are strictly forbidden on any subterm not statically proved total and trap-free (`div`/`rem`, unchecked indexing, host calls, or effectful quotations are excluded from `EGG-P2`).
2. **No quota amplification**: `EGG-P2` assigns a conservative cost tuple `(alloc_cost, step_cost)` to each node. Extraction rejects any candidate with `alloc_cost(B) > alloc_cost(A)` or `step_cost(B) > step_cost(A)` so optimization cannot convert an accepted run into an `F1`–`F4` refusal.
3. **No reflection/identity leakage**: Optimization runs strictly behind the artifact-correspondence boundary (`ACORR-TB-01`) and never alters reflected source ASTs (`reflect`) or declared contract proof subjects.

## 5. Failure Modes & Outcome Taxonomy

| Condition | Outcome (`verify-module` v2) | Category | Checker Pool Charged? |
| :--- | :--- | :--- | :--- |
| Valid trace lowered & Lean-proved | `proved` | `checked` | Yes (independent recheck) |
| Sidecar hits node/iter/RAM/time cap | `unknown` | `producer-exhausted` | No |
| Sidecar crashes / malformed JSON | `unknown` | `producer-internal` | No |
| Unknown `rule_id` / broken path / non-matching step | `unknown` | `producer-trace-invalid` | No |
| Lowered term rejected by source/Lean checker | `unknown` | `rejected-term` | Yes |
| Goal contains effects / partial ops / unsupported types | `unsupported` | `outside-profile` | No |
| Sidecar binary not installed / disabled | `unknown` | `producer-unavailable` | No |

## 6. Unexecuted Evaluation Scenarios (`EGG-CASE-01` .. `EGG-CASE-10`)

All scenarios below are **design-only** (`state: absent / not-run / open / unassessed`):

- **`EGG-CASE-01`** (`absent`): Replay independence — `EGG-P1`-synthesized `preuse-r3` evidence replays cleanly with `egglog` absent.
- **`EGG-CASE-02`** (`absent`): Producer exhaustion — tiny node/iteration cap returns `unknown / producer-exhausted` without charging checker pool.
- **`EGG-CASE-03`** (`absent`): Adversarial tampered sidecar — invalid rewrite step (`add_comm` swapped onto `sub`) rejected fail-closed before acceptance.
- **`EGG-CASE-04`** (`absent`): Multi-step `BitVec 64` bridge synthesis (`((a + b) * c) = (c * b + c * a)`) at `(editor-hole bridge_1)` lowered and accepted by Lean 4.35 under `[propext, Classical.choice, Quot.sound]`.
- **`EGG-CASE-05`** (`absent`): Outside-profile refusal — effectful/trapping goal refused as `outside-profile` without invoking `egglog`.
- **`EGG-CASE-06`** (`absent`): `EGG-P2` pure `ngraph-ir` algebraic reduction (`((x * 2) + (x * 2)) + 0`) with checked witness and Wasm/`wasmtime-core` differential parity.
- **`EGG-CASE-07`** (`absent`): Trap preservation — `(a / b) * 0` refuses `mul_zero` erasure and preserves exact trap when `b = 0`.
- **`EGG-CASE-08`** (`absent`): Quota monotonicity — allocation-increasing distribution rewrite rejected under `F1`–`F4` monotone cost policy.
- **`EGG-CASE-09`** (`absent`): `WIRE-GRAPH-01` pure compose-tree flattening (`compose (compose f g) h` -> flattened sequence) with checked witness and `reflect` invariance.
- **`EGG-CASE-10`** (`absent`): Benchmark & overhead gate — measure compile-time overhead, trace check time, and Wasm/`wasmtime-core`/C runtime speedup on representative pure arithmetic and `ngraph` workloads (`GO` requires measurable speedup with bounded compile overhead and zero soundness/quota regressions).

## 7. Phased Roadmap

1. **Phase 1 (This change — Design only)**: Author `proposal.md`, `design.md`, `tasks.md`, and `ADDED` `EGG-*` requirement deltas; validate with pinned `cairn` and `tools/check-specs.mjs`.
2. **Phase 2 (Nix Tool Pin + `noble-eq-trace/v1` Checker)**: Pin an offline `egglog` binary in Nix flake (opt-in, not in default runtime closure), implement the deterministic `noble-eq-trace/v1` checker + Lean-lemma catalog in `noble-cli` (outside `noble-kernel`/`noble-contracts`), and pass negative tamper controls (`EGG-CASE-03`).
3. **Phase 3 (`EGG-P1` Proof Search & Hole Filling)**: Wire `noble verify-module --suggest-egglog` / `--fill-holes-egglog` for `preuse-r3` bridges and `(editor-hole LABEL)` sites; execute `EGG-CASE-01..05` with pinned Lean 4.35 receipts.
4. **Phase 4 (`EGG-P2` Verified Pure-IR Optimization)**: Implement opt-in `--opt-egglog` for pure `ngraph-ir` and `WIRE-GRAPH-01` compose-tree flattening; execute `EGG-CASE-06..10` and benchmark against unoptimized baselines before any promotion decision.
