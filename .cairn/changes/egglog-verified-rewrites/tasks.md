## Phase 1: Design only (this change)

- [x] [serial] Ground the baseline at `95eac96c` (`main` after Push D) covering `preuse-r3`, `proof-automation-diagnostics`, `allocation-strategy-contract`, `partial-evaluation-v1`, and `WIRE-GRAPH-01`. r[EGG-ORACLE-01]
- [x] [serial] Specify the out-of-TCB sandboxed `egglog` sidecar trust boundary, disjoint producer/checker budget pools, and replay independence. r[EGG-ORACLE-01] (related: PAUTO-PRODUCER-01, VC-TOOL-03)
- [x] [serial] Define the versioned `noble-eq-trace/v1` witness format, reviewed Lean lemma catalog, deterministic `Eq.subst`/`Eq.trans`/`congrArg` lowering, and fail-closed refusal taxonomy. r[EGG-CERT-01] (related: PREUSE-CHECK-01, PREUSE-EVID-01)
- [x] [serial] Design `EGG-P1` (pure `BitVec 64`/boolean/pair proof search for `preuse-r3` bridges and `(editor-hole LABEL)`) and `EGG-P2` (pure, total, trap-free, quota-monotone IR equality saturation for `ngraph-ir` and `WIRE-GRAPH-01`). r[EGG-PROOF-01] r[EGG-OPT-01] (related: ACORR-TB-01, ALLOC-FAIL-01, WIRE-GRAPH-01)
- [x] [serial] Author unexecuted evaluation scenarios `EGG-CASE-01` through `EGG-CASE-10` in `design.md` and `ADDED` `EGG-*` requirement deltas under `specs/program-contracts/` and `specs/backend-experiments/`. Validate with pinned `cairn` and `tools/check-specs.mjs`. r[EGG-ORACLE-01] r[EGG-CERT-01] r[EGG-PROOF-01] r[EGG-OPT-01]

## Phase 2: Future implementation — Nix sidecar pin & witness checker (not undertaken by this change)

- [ ] [serial] Obtain owner authorization for pinning an offline `egglog` sidecar derivation in Nix (`policy/tool-selection.{ncl,json}`), keeping it strictly out of `noble-kernel`, `noble-contracts`, and default runtime closures. r[EGG-ORACLE-01]
- [ ] [serial] Implement the `noble-eq-trace/v1` parser, reviewed rule catalog (1-to-1 Lean lemma table), and deterministic `Eq.subst`/`Eq.trans`/`congrArg` witness lowerer inside `noble-cli` (zero new crates, zero Octet lint/cap regressions). r[EGG-CERT-01]
- [ ] [serial] Implement the `bwrap` + `prlimit` sandboxed sidecar runner with disjoint node/iteration/memory/time limits and execute negative tamper/exhaustion controls (`EGG-CASE-02`, `EGG-CASE-03`). r[EGG-ORACLE-01] r[EGG-CERT-01]

## Phase 3: Future implementation — `EGG-P1` proof search & hole filling (not undertaken by this change)

- [ ] [serial] Wire opt-in `EGG-P1` equational bridge synthesis into `preuse-r3` and `(editor-hole LABEL)` workflows, deriving queries strictly from trusted obligation maps and preserving `outside-profile` boundaries. r[EGG-PROOF-01] (related: PAUTO-MAP-01, PAUTO-GOAL-01, DX-HOLE-01)
- [ ] [serial] Execute `EGG-CASE-01`, `EGG-CASE-04`, and `EGG-CASE-05` end-to-end against the pinned Lean 4.35 consumer and retain reviewed evidence receipts. r[EGG-ORACLE-01] r[EGG-PROOF-01]

## Phase 4: Future implementation — `EGG-P2` verified pure-IR optimization (not undertaken by this change)

- [ ] [serial] Implement totality/trap-freedom and monotone `(alloc_cost, step_cost)` guards for `EGG-P2` over pure `ngraph-ir` and `WIRE-GRAPH-01` compose-tree flattening, binding checked witnesses into artifact correspondence. r[EGG-OPT-01] (related: ACORR-TB-01, ALLOC-FAIL-01, WIRE-GRAPH-01)
- [ ] [serial] Execute `EGG-CASE-06` through `EGG-CASE-10` (correctness, trap preservation, quota monotonicity, reflection invariance, and speedup benchmark gate) with independent review before any promotion or archive decision. r[EGG-OPT-01]
