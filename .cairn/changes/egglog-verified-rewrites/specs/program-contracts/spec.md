# Untrusted egglog equational proof search and witness certificates

## ADDED Requirements

### Requirement: EGG-ORACLE-01
r[EGG-ORACLE-01]

Any `egglog` equality-saturation engine integrated with Noble MUST operate strictly as an opt-in, out-of-TCB, untrusted external sidecar binary.

- **Zero kernel or contract crate coupling.** `noble-kernel` and `noble-contracts` MUST NOT depend on `egglog` or any e-graph solver crate, preserving `no_std`, Aeneas extraction transparency, and Octet unit-size limits.
- **Process isolation and pinning.** When explicitly enabled by a user-facing authoring or optimization flag, the CLI MUST invoke a hash-pinned `egglog` binary inside a restricted sandbox (`bwrap` + `prlimit`, no network, read-only root, bounded memory, wall-clock timeout, node cap, and iteration cap) charging all resource use to a producer budget pool disjoint from the checker's budget pool.
- **Non-interference with execution and replay.** Ordinary `noble run`, `noble session`, `quote`, `compose`, runtime admission, and verification replay of retained evidence MUST NOT invoke `egglog` and MUST succeed identically when `egglog` is absent.

#### Scenario: EGG-CASE-01 replay independence without egglog

- GIVEN an accepted `preuse-r3` module whose bridge proof was synthesized by `EGG-P1` and checked by the pinned Lean consumer
- WHEN `noble verify-module` replays the retained evidence in an environment where the `egglog` sidecar binary is unavailable
- THEN replay succeeds with `outcome: "proved"` and `strict_lean_axioms` subset of `[propext, Classical.choice, Quot.sound]`, with zero references to `egglog` in the retained evidence

#### Scenario: EGG-CASE-02 producer budget exhaustion distinct from checker failure

- GIVEN a pure `BitVec 64` goal whose saturation exceeds the configured `egglog` node or iteration budget
- WHEN `EGG-P1` terminates on producer exhaustion
- THEN the CLI reports `outcome: "unknown"` with category `producer-exhausted`, leaves the checker pool uncharged, and reports neither `checker-timeout` nor `disproved`

### Requirement: EGG-CERT-01
r[EGG-CERT-01]

Every candidate result returned by the `egglog` sidecar MUST be accompanied by an explicit, versioned, machine-checkable rewrite trace (`noble-eq-trace/v1`).

- **Reviewed rule correspondence.** Every rule identifier referenced in a `noble-eq-trace/v1` step MUST belong to a finite, version-pinned rule catalog whose every entry has a 1-to-1 reviewed Lean lemma proved under strict axioms (`propext`, `Classical.choice`, `Quot.sound` only — zero `sorry`, `admit`, or `native_decide`).
- **Deterministic witness lowering.** Noble MUST lower each `noble-eq-trace/v1` step deterministically into explicit source/Lean equality combinators (`Eq.refl`, `Eq.symm`, `Eq.trans`, `Eq.subst`, `congrArg`) and submit the resulting explicit term to the existing source checker and independently pinned Lean consumer against the separately regenerated exact claim.
- **Fail-closed on forged or buggy traces.** If the sidecar emits an unknown rule identifier, an ill-typed binding, a broken path, a non-connecting chain, or a witness that fails the independent Lean consumer, Noble MUST refuse acceptance (`unknown` with category `producer-trace-invalid` or `rejected-term`) and MUST NEVER accept the sidecar's claim on trust.

#### Scenario: EGG-CASE-03 corrupted sidecar trace refused fail-closed

- GIVEN a tampered `egglog` sidecar fixture that swaps `BitVec.add_comm` for a non-commutative `BitVec.sub` step
- WHEN Noble lowers and checks the returned `noble-eq-trace/v1` certificate
- THEN the independent checker rejects the candidate witness, acceptance is refused, and no evidence artifact is emitted

### Requirement: EGG-PROOF-01
r[EGG-PROOF-01]

Profile `EGG-P1` MAY synthesize candidate explicit proof terms for `(editor-hole LABEL)` sites and `preuse-r3` equational bridge obligations over the pure, total fragment of wrapping `I64` (`BitVec 64`), booleans, and structural pairs/equalities.

- **Exact goal derivation.** The search query `(lhs, rhs, hypotheses)` MUST be derived strictly from the trusted claim generator or prepared obligation map, never from producer-supplied statements.
- **No silent hole filling or assumption injection.** Synthesized candidates MUST NOT introduce axioms, `sorry`, `admit`, new `use` dependencies, or altered preconditions/postconditions. Any unfilled sibling hole MUST remain visibly `unknown` in the obligation map and goal view.
- **Supported initial lemma slice.** `EGG-P1` MUST start with a small reviewed algebraic slice over `BitVec 64` (add/mul commutativity, associativity, distributivity, zero/one identities, `sub`/`neg` cancellation), boolean identities, and pair projections, explicitly refusing goals outside that slice as `outside-profile` without invoking saturation.

#### Scenario: EGG-CASE-04 multi-step BitVec bridge synthesis checked by Lean

- GIVEN a `preuse-r3` caller whose `requires` bridge needs `((a + b) * c) = (c * b + c * a)` in wrapping `I64` left as `(editor-hole bridge_1)`
- WHEN `EGG-P1` synthesizes a candidate `noble-eq-trace/v1` trace and lowers it to explicit `preuse-r3` proof terms
- THEN the lowered explicit proof passes the existing source checker and the pinned Lean 4.35 consumer under `[propext, Classical.choice, Quot.sound]`, with byte-identical claim digest to a hand-written proof

#### Scenario: EGG-CASE-05 effectful or non-fragment hole rejected as outside-profile

- GIVEN an `(editor-hole h1)` whose obligation references a host resource effect or division-by-zero guarded term outside `EGG-P1`
- WHEN `EGG-P1` inspects the prepared obligation
- THEN it refuses before invoking `egglog`, reports `outside-profile`, and leaves the hole visibly open
