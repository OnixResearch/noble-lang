# Untrusted egglog equational proof search and witness certificates

## ADDED Requirements

### Requirement: EGG-ORACLE-01
r[EGG-ORACLE-01]

Any `egglog` equality-saturation engine integrated with Noble MUST operate strictly as an opt-in, out-of-TCB, untrusted external sidecar binary (`noble-egglog-worker`, built outside the main Cargo workspace).

- **Zero kernel or contract crate coupling.** `noble-kernel` and `noble-contracts` MUST NOT depend on `egglog` or any e-graph solver crate, preserving `no_std`, Aeneas extraction transparency, and Octet unit-size limits.
- **Process isolation and pinning.** When explicitly enabled by a user-facing authoring or optimization flag, the CLI MUST invoke the sidecar binary inside Noble's Linux process sandbox (`bwrap` + `prlimit` + `systemd-run` cgroup scope, no network, read-only root, bounded memory, wall-clock timeout, e-node cap, and iteration cap) charging all resource use to a producer budget pool disjoint from the checker's budget pool.
- **Non-interference with execution and replay.** Ordinary `noble run`, `noble session`, `quote`, `compose`, runtime admission, and verification replay of retained evidence MUST NOT invoke `egglog` and MUST succeed identically when `egglog` is absent.

#### Scenario: EGG-CASE-01 replay independence without egglog

- GIVEN an accepted `MC1` or `preuse-r3` module whose bridge proof was synthesized by `EGG-P1` and checked by the pinned Lean 4.35.0 consumer
- WHEN `noble verify` or `noble verify-module` replays the retained evidence in an environment where the `noble-egglog-worker` binary is unavailable
- THEN replay succeeds with `outcome: "proved"` and `strict_lean_axioms` subset of `[propext, Classical.choice, Quot.sound]`, with zero references to `egglog` in the retained evidence

#### Scenario: EGG-CASE-02 producer budget exhaustion distinct from checker failure

- GIVEN a pure `BitVec 64` goal whose saturation exceeds the configured `egglog` node or iteration budget
- WHEN `EGG-P1` terminates on producer exhaustion
- THEN the CLI reports `outcome: "unknown"` with category `producer-exhausted`, leaves the checker pool uncharged, and reports neither `checker-timeout` nor `disproved`

### Requirement: EGG-CERT-01
r[EGG-CERT-01]

Every candidate result returned by `noble-egglog-worker` MUST be emitted directly as a native, independently checkable Noble witness artifact—moving witness lowering completely out of the TCB.

- **Native checked witnesses.** `EGG-P2` graph optimizations MUST emit chained `ngraph-cert/2` or `ngraph-cert/3` DAG derivations (backed by strict-axiom Lean theorems in `GraphRewrite.lean` / `GraphRewriteAlgebra.lean`) and/or `ngraph-cert-scoped/0` guard-scoped derivations (`GuardedRewrite.lean`). `EGG-P1` proof searches MUST emit either explicit `preuse-r3` source terms (`subst`, `refl`, `apply`, `use`, `bv-add-assoc`, `bv-add-comm`, `bv-mul-add`, plus reviewed exported lemmas) or closed, tactic-free `MC1Proof.lean` modules (`Eq.refl`, `Eq.symm`, `Eq.trans`, `congrArg`, and reviewed `BitVec` lemmas).
- **Independent verification.** Every emitted witness MUST be checked by Noble's existing independent checker (`noble_ngraph::cert`, `belt::check`, `check_batch_with_budgets`, and/or the pinned Lean 4.35.0 consumer under `[propext, Classical.choice, Quot.sound]` only—zero `sorry`, `admit`, or `native_decide`) against the separately regenerated exact claim or admitted endpoint graphs.
- **Fail-closed on forged or buggy witnesses.** If the sidecar emits an unknown rule identifier, mismatched constant bits, broken digest chain, invalid source term, or a Lean witness rejected by the independent consumer, Noble MUST refuse acceptance (`unknown` with category `producer-trace-invalid` or `rejected-term`, or typed `cert::Refusal`) and MUST NEVER accept the sidecar's claim on trust.

#### Scenario: EGG-CASE-03 corrupted sidecar trace refused fail-closed

- GIVEN a tampered `noble-egglog-worker` fixture that swaps `add_comm` for a non-commutative `sub` step or forges `ngraph-cert/3` rule/constant fields
- WHEN Noble independently checks the returned witness
- THEN the independent checker rejects the candidate witness, acceptance is refused, and no evidence artifact is emitted

### Requirement: EGG-PROOF-01
r[EGG-PROOF-01]

Profile `EGG-P1` MAY synthesize candidate explicit proof terms for MC1 contracts (`noble verify`) and `preuse-r3` `(editor-hole LABEL)` / bridge obligations over the exact `BitVec 64` / `Bool` fragment supported by each target checker, leveraging `egglog` Datalog relations for contextual `facts` (`Eq`, `Lt`, `Le`).

- **Exact goal derivation.** The search query `(lhs, rhs, hypotheses, available_lemmas)` MUST be derived strictly from the trusted claim generator or prepared obligation map, never from producer-supplied statements.
- **Exact `named_v3.rs` scope alignment.** For `preuse-r3`, synthesized terms MUST stay strictly within `Sort3::{I64, Boolean}`, `Term3`, `Rule3::{AddAssoc, AddComm, MulAdd}`, local `facts`, and explicitly imported reviewed lemma modules (such as `bv64-algebra@1`) without introducing new trusted rules into `noble-contracts`.
- **No silent hole filling or assumption injection.** Synthesized candidates MUST NOT introduce axioms, `sorry`, `admit`, unauthorized `use` dependencies, or altered preconditions/postconditions. Any unfilled sibling hole MUST remain visibly `unknown` in the obligation map and goal view.

#### Scenario: EGG-CASE-04 multi-step BitVec bridge synthesis checked by Lean

- GIVEN a `BitVec 64` bridge obligation `((a + b) * c) = (c * b + c * a)` (or a contextual bridge depending on local `facts` `Eq`/`Lt`/`Le`)
- WHEN `EGG-P1` synthesizes a tactic-free `MC1Proof.lean` proof or explicit `preuse-r3` term using reviewed `bv64-algebra@1` lemmas
- THEN the emitted explicit proof passes the existing source checker and the pinned Lean 4.35.0 consumer under `[propext, Classical.choice, Quot.sound]`, with byte-identical claim digest to a hand-written proof

#### Scenario: EGG-CASE-05 effectful or non-fragment hole rejected as outside-profile

- GIVEN an `(editor-hole h1)` or goal whose obligation references a host resource effect, `F32`, `Pair` (under `preuse-r3`), or division-by-zero guarded term outside `EGG-P1`
- WHEN `EGG-P1` inspects the prepared obligation
- THEN it refuses before invoking `egglog`, reports `outside-profile`, and leaves the hole visibly open
