## Phase 1: Design & spec refinement (zero-TCB direct witnesses + Datalog/DAG alignment)

- [x] [serial] Ground the baseline at `95eac96c` (`main` after Push D) covering `preuse-r3` (`named_v3.rs` exact `Sort3`/`Term3`/`Rule3` scope), `proof-automation-diagnostics`, `ngraph-cert/0..2` & `ngraph-cert-scoped/0`, `belt::check`/`schedule::check`, `allocation-strategy-contract`, `partial-evaluation-v1`, and `WIRE-GRAPH-01`. r[EGG-ORACLE-01]
- [x] [serial] Specify the out-of-TCB standalone Rust `noble-egglog-worker` sidecar (`tools/egglog-worker/`), `sandbox.rs` (`bwrap` + `prlimit` + `systemd-run`) isolation, disjoint producer/checker budget pools, and replay independence. r[EGG-ORACLE-01] (related: PAUTO-PRODUCER-01, VC-TOOL-03)
- [x] [serial] Eliminate any new trusted lowerer by specifying direct emission of native Noble witnesses (`ngraph-cert/3` + `ngraph-cert-scoped/0`, `preuse-r3` source terms over `Rule3` + reviewed `bv64-algebra@1` lemmas, and tactic-free `MC1Proof.lean`). r[EGG-CERT-01] (related: PREUSE-CHECK-01, PREUSE-EVID-01)
- [x] [serial] Specify `EGG-P1` contextual proof search (Datalog `facts` + `Lt`/`Le` closure) and `EGG-P2` Datalog/DAG pure-IR optimization (`ngraph-facts/0` + `guard_dominates`, DAG-aware `nodes`/`belt`/`u32-pair` extraction, `reflect_escapes`/`has_effect`/`is_data`-gated `WIRE-GRAPH-01` flattening, strict `F32` exclusion). r[EGG-PROOF-01] r[EGG-OPT-01] (related: ACORR-TB-01, ALLOC-FAIL-01, WIRE-GRAPH-01)
- [x] [serial] Author evaluation scenarios `EGG-CASE-01` through `EGG-CASE-10` in `design.md` and `ADDED` `EGG-*` requirement deltas under `specs/program-contracts/` and `specs/backend-experiments/`. Validate with pinned `cairn` and `tools/check-specs.mjs`. r[EGG-ORACLE-01] r[EGG-CERT-01] r[EGG-PROOF-01] r[EGG-OPT-01]

## Phase 2: `ngraph-cert/3` Lean foundation & Rust DAG checker

- [x] [serial] Prove extended total wrapping `BitVec 64` algebraic DAG rewrite rules in `proofs/foundation/NobleFoundation/GraphRewriteAlgebra.lean` under strict Lean 4.35 axioms (`[propext, Quot.sound]` only — zero `sorry`). r[EGG-CERT-01] r[EGG-OPT-01]
- [x] [serial] Implement `ngraph-cert/3` (`ALGEBRA_REVISION`) codec and independent replay checker in `crates/noble-ngraph/src/cert/algebra.rs` (keeping `ngraph-cert/0..2` unchanged) with negative tamper tests (`EGG-CASE-03`). r[EGG-CERT-01] r[EGG-OPT-01]

## Phase 3: Out-of-workspace `noble-egglog-worker` & Noble CLI / experiment wiring

- [x] [serial] Implement standalone out-of-workspace `tools/egglog-worker/` on `egglog 3.0.0` (`EGraph::new_with_proofs()` + `(prove-exists GoalReached)` + Datalog relations) supporting `ngraph-opt` (algebraic + Datalog `guard_pins`/`dominates` + DAG-aware `nodes`/`belt`/`u32-pair` extraction emitting `ngraph-cert/3` + `ngraph-cert-scoped/0`), `egg-p1` (`mc1` tactic-free `MC1Proof.lean` + `preuse-r3` explicit source terms), and `wire-opt` (Datalog `reflect_escapes`/`has_effect`/`is_data`-gated `WIRE-GRAPH-01` flattening). r[EGG-ORACLE-01] r[EGG-CERT-01] r[EGG-PROOF-01] r[EGG-OPT-01]
- [x] [serial] Author reviewed `fixtures/bv64-algebra.noble` lemma module (independently verified by `noble verify-module` + Lean 4.35.0 without `egglog`) and wire sandboxed (`bwrap` + `prlimit` + `systemd-run`) opt-in `noble-egglog-worker` invocation into `noble-cli` (`noble ngraph optimize`) without modifying `noble-kernel`, `noble-contracts`, `Cargo.lock`, or `policy/tool-selection.json`. r[EGG-ORACLE-01] r[EGG-PROOF-01] r[EGG-OPT-01]

## Phase 4: End-to-end verification (`EGG-CASE-01`..`EGG-CASE-10`) & workspace gates

- [x] [serial] Execute `EGG-CASE-01` through `EGG-CASE-10` end-to-end via `verification/egglog/run.mjs` against pinned Lean 4.35.0, `noble_ngraph::cert_algebra`, `noble_ngraph::cert_scoped`, and `belt::check`, recording benchmark results for `EGG-CASE-10`. r[EGG-ORACLE-01] r[EGG-CERT-01] r[EGG-PROOF-01] r[EGG-OPT-01]
- [x] [serial] Renew `policy/source-inventory.{ncl,json}` and verify workspace gates (`cairn`, `documents`, `format`, `clippy`, `rust-tests`, `shipped-cli`, `octet`, `source-coverage`, `native-assurance`, `policy`). r[EGG-ORACLE-01] r[EGG-CERT-01]
