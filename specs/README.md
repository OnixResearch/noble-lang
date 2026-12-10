# Archived pre-NSSA v0 specification family (SUPERSEDED)

> **ARCHIVED / SUPERSEDED (`M6`):** This directory and `.cairn/specs/` document the **archived concatenative Noble v0** specification family (`crates/noble-{kernel,contracts,wasm,cli,syndicate,ngraph*}`, archived at git tag `v0-final` / `bf3f4403`). Do **not** implement active `Noble SSA` (`.nssa`) features from these archived specs.
>
> **Single Canonical Source of Truth:** Use [`README.md`](../README.md), [`AGENTS.md`](../AGENTS.md), and [`docs/vault/`](../docs/vault/) for the active `Noble SSA` PCC system, TCB boundaries, and verified receipts.
>
> **Legacy Proof Exclusion:** Historical v0 milestone proofs under `proofs/m2/`, `proofs/m3/`, `proofs/mc1/`, and `proofs/mc2/` (which use `native_decide`) are archived pre-NSSA history strictly **excluded** from the canonical NSSA proof set (`verification/gpu-lower/proofs/`, where `sorry`, `admit`, `native_decide`, and `bv_decide` are banned and gated by `./scripts/check-tcb-hygiene.sh`).

*Historical v0 specification index retained below for provenance only:*

Revision: 0.1.0-draft.5

*(Historical v0 instruction — superseded:)* Implement from [the Cairn specifications](../.cairn/README.md), not from the archived previews. This is one historical v0 working family with explicit open contracts. It is not a stable language release.

The sixteen normative documents now live under `.cairn/specs/`. Their old paths contain generated compatibility views, not separate authority. This directory retains the scenario designs, proof ledger, roadmap, status, and supporting documents.

The repository now contains the bounded checker, experimental MC1 contract frontend,
M3 compiled-program representation experiment, M4 source-to-Wasm Core-Bootstrap,
MC2 first-class certified companions, the M5 synchronous component subset and
the completed bounded M6 native-async boundary, separately accepted M7
local synchronous service, accepted finite M8 choreography projection, and
separately accepted opt-in bounded DXM1 declared-module and nominal source.
M4 uses the selected managed-linear-memory backend:
source is resolved and inferred, independently accepted by the kernel, rechecked
for lowering, then executed as compiled Wasm. Persistent sessions retain compiled
Programs, captures, stack and immutable resolved bindings rather than replaying
source. Static refusals preserve prior state and make no candidate-body host
requests; runtime traps retain already observed request prefixes.

The archived [live Wasm reload design](../.cairn/archive/2026-11-22-live-wasm-reload/proposal.md)
specifies a separate opt-in in-process Wasm byte emitter and resident Node/V8
REPL/watch transaction, not an implemented interpreter or changed M4 session.
The [C11 backend design](../.cairn/specs/c-backend/spec.md) is a distinct,
nonselected opt-in native AOT target requiring a pinned sandbox and separate
artifact admission. LIVE-01–10 are implemented/passed with proofs open from
the push-B receipt (`verification/live-cases/acceptance-2026-11-23-pb.json`);
all CB scenarios remain absent/not-run with proofs open, and no acceptance
receipt establishes the C11 profile.

The M4 data/control scope includes wrapping `I64`, Bool/Text/Unit,
Pair/Sum/List, quotation/composition/execution, inert exact reflection and
bootstrap branch/stack operations with explicit resource-free test hosts.
MC2 separately adds checked first-class runtime companions to that resource-free
path. M5 supplies a pinned typed WIT component path, move-only resources, protected
host authorization and observation-backed receipts; it does not add general
resource-bearing persistent sessions, arbitrary imports or native async.
M6 separately implements `Component-Async-Bootstrap`: compiled direct-style
native suspension, selected live future/stream operations and bounded task,
ownership and retirement decisions. It does not relax M5's borrow restrictions
or provide a general guest scheduler.
See the [CLI usage](../README.md#try-it) and the [verification boundary](VERIFICATION.md).
[Status](STATUS.json) and the [roadmap](roadmap.json) distinguish implemented
behavior from retained acceptance and open language/proof obligations. M4's
retained runtime acceptance includes the integrated developer workflows;
the [acceptance evidence](../verification/m4/acceptance.json) separately records
the passed extraction, regression and quality gates. The separate
[M5 completion record](../verification/m5/evidence.json) binds the bounded
component/resource/authority acceptance. The retained
[M6 native receipt](../verification/m6/acceptance.json) passes WI-11, WI-12,
WI-16 and the local WORKER-08 slice, with 38 variants, 62 controls and 13 native
kernel tests. The [native-async boundary and compatibility](WIT-WASI.md#selected-native-async-boundary-and-compatibility)
distinguish compiled Noble from peer-only official prerelease WASI clock
compatibility and local lifecycle/schema/progress probes. The pin is
`0.3.0-rc-2025-09-16`, not stable WASI 0.3 or full WASI support.
The [independently checked extraction](../verification/m6/extraction.json)
passed 14 strict actual-Rust roots, all 75 constructor pairs and 176 M6
refusal controls against the then-reviewed M4 lock (since renewed by #97 as
[`extraction-lock.json.gz`](../verification/m4/extraction-lock.json.gz));
its [formal archives](../verification/m6/formal-archives.json) retain the
products. [The completion record](../verification/m6/evidence.json) binds the
full [prior regressions](../verification/m6/regressions.json), all thirteen
[Nix checks](../verification/m6/nix-checks.json) and Cairn lifecycle. Neither
execution nor extraction alone completes the milestone.
The separately accepted [M7 completion record](../verification/m7/evidence.json)
binds S-CASE-09/10/11/12/17 and WI-14/18 with all 16 hostile variants, two
separately compiled Noble participants, independently typed Wasmtime linking
and source-bound formal checks of three pure dataspace Rust functions against
nine strict Lean roots. The scoped [assurance](../verification/m7/assurance.json)
passes sixteen pre-promotion build, execution, prior-regression and quality
commands; the archived-source document/Cairn Nix result is separate at
`verification/m7/nix-checks.json`. This is not general Syndicate, Preserves,
Component-Draft or WASI conformance. At M7 closeout the historical
[source inventory](../verification/source-inventory.md) covered 29 units and
retained 2,006 open authored production body obligations. Historical M4, MC2,
M5 and M6 receipts retain their own source counts and assurance scopes.
The separately accepted [M8 completion record](../verification/m8/evidence.json)
binds the finite one/two-round `Choreography-Service-M8` descriptor projection,
serialized host-owned M7 admission and monitored compiled participant imports.
S-CASE-18/19 and WI-19/20 pass four selected cases, 38 hostile variants, ten
strict JSON edges and three one-round quota reservations; the
[seventeen-command pre-promotion assurance](../verification/m8/assurance.json)
checks eleven source-bound gates including fresh M7 regression. Its
[dated Cairn archive](../.cairn/archive/2026-09-26-m8-choreography-projection/proposal.md)
and separate post-promotion Nix result `verification/m8/nix-checks.json`
bind the later archived specifications. At M8 closeout the then-current
[source inventory](../verification/source-inventory.md) covered 30 units and
retained 2,087 open authored production body obligations. M8 does not
establish universal parser/projector/monitor/host/engine refinement, new WIT,
user-defined choreography or durability.

The opt-in [DXM1 completion record](../verification/declared-modules-v1/evidence.json)
selects only finite versioned session-local source module identities, opaque
types and two-constructor variants, explicit imports/exports and typed
`test.emit` adapters; it does not change ordinary M4–M8 behavior. The
[compiled acceptance](../verification/declared-modules-v1/acceptance.json)
passes all selected DX-03/08/09 variants in 23 canonical result rows: nine
source/static checks, twelve zero-invocation linker checks and two real
Wasm denied-version-A runs after B alias rebind. The
[22-command/14-gate assurance](../verification/declared-modules-v1/assurance.json)
checks source-bound current 32-unit inventory, 630-source whole-crate M4
lock (268 mutation refusals), inherited regressions, published Octet and
complete signed/sandbox Nix. All 2,595 currently inventoried authored
production bodies remain open refinement obligations; nine strict Lean roots
still concern exactly three inherited pure M7 dataspace functions, not
nominal/module code. The separate post-promotion staged-source documents/Cairn
receipt is `verification/declared-modules-v1/nix-checks.json`. General
Result/local bindings, portable package/cache, invariant-bearing constructors,
capability modules and MA/MW entry gates remain open.

Amendment sections below record design adoption,
not automatic completion.

## Core and safety

| Document | Identifier | Role |
|---|---|---|
| [Language](SPEC-0001.md) | SPEC-0001 | Integrated language, safety, verification, and component commitments |
| [Bootstrap scope](CORE-BOOTSTRAP.md) | SPEC-B001 | First finite checker and Wasm acceptance target |
| [Backend experiments](BACKEND-EXPERIMENTS.md) | SPEC-BE001 | M3 comparison; managed linear memory selected for the M4 direction |
| [Safety](SAFETY.md) | SPEC-S001 | Mandatory safety invariants and claim boundaries |
| [WIT/WASI](WIT-WASI.md) | SPEC-W001 | Full target component profile; bounded synchronous and selected native-async implementations |
| [Resource adapters](RESOURCE-ADAPTERS.md) | SPEC-R001 | Bounded synchronous and selected native-async ownership contracts |
| [Developer experience](DEVELOPER-EXPERIENCE.md) | SPEC-DX001 | Scoped language ergonomics, libraries, module boundaries, protocol types, and development tools |
| [Exact calculator](CALCULATOR.md) | SPEC-CALC001 | First reference application: exact arithmetic, lexical functions, and bounded AI-authoring evaluation |
| [Typed-chunk ranking](TYPED-CHUNK-RANKING.md) | SPEC-TCRANK001 | Bounded learned-ranking experiment over checked #73 chunks; the retained [NO-GO decision](../verification/typed-chunk-ranking/decision.md) does not select a production scorer |
| [Learned-procedure library](LEARNED-PROCEDURE-LIBRARY.md) | SPEC-LPL001 | Bounded typed records, composition, retrieval, generation, export and proof-evidence policies; [decision](../verification/procedure-library/decision.md) keeps universal implementation refinement NO-GO |

## Verification and evidence

| Document | Identifier | Role |
|---|---|---|
| [Verification](VERIFICATION.md) | SPEC-V001 | Reference model and proof obligations |
| [Toolchain](VERIFICATION-TOOLCHAIN.md) | IMPL-V001 | Whole-project Aeneas-first Rust, mandatory kernel refinement, and explicit external boundaries |
| [Program contracts](PROGRAM-CONTRACTS.md) | SPEC-V002 | Typed declarations, first-class evidence companions, composition, and verification tooling |
| [Evidence](EVIDENCE.md) | SPEC-EV001 | Fixture schema, independent status, and coverage rules |
| [Obligations](verification/obligations.json) | PO/SO ledger | Per-obligation acceptance, open scope, and evidence |

## Decisions and work

1. [Decisions](DECISIONS.md) record selected changes and open questions.
2. [Roadmap](ROADMAP.md) gives an acyclic implementation order.
3. [Source map](SOURCES.md) records ancestry and missing historical material.
4. [Review resolution](REVIEW-RESOLUTION.md) links each finding to its disposition.
5. [Status](STATUS.json) records implementation, execution, proof, and trust status separately.

## Developer-experience amendment to draft.5

Select the bounded contracts in SPEC-DX001. M2 adds stack diagnostics; holes and
general guest declarations beyond bounded opt-in DXM1 do not expand
Core-Bootstrap. Implementation and execution
status is scenario-specific, not a consequence of adopting this amendment.

The second group selects local names, capability-aware modules, property testing,
resource protocol types, and compiler-backed documentation. General syntax and
later-profile gates remain open outside finite opt-in DXM1. Property and documentation checks accompany
M2/M4 without adding kernel mechanisms.

M4's retained runtime acceptance passed [DX-10's property harness](../verification/m4/property.mjs)
and [DX-12's executable-documentation harness](../verification/m4/documentation.mjs).
DX-10 passed 100 seeded Wasm composition/interface/recipe/effect trials,
100 replay trials and eight hostile controls with 50-step bounded shrinking;
its 200 malformed-kernel cases are a separate checker lane, not Wasm property
coverage. DX-12 passed the two declared examples and six hostile controls with
explicit resource-free hosts;
unrun, unsupported, failed and timed-out examples remain visible. A
whole-command timeout is not proof of guest entry. The same integrated run passed
all 18 CORE cases and 11 controls using a read-only binary snapshot after Cargo
tests, avoiding races with mutable build targets.

The gate emits scoped `property-workflow.json` and `documentation-workflow.json`
receipts alongside `acceptance.json`. The runtime evidence is retained at
`verification/m4/acceptance.json` and `verification/m4/runtime.tar.gz`, with
`verification/m4/evidence.json` recording the complete retained boundary.
The separate actual-source extraction authorities are the reviewed
`verification/m4/extraction-lock.json.gz` and its check receipt
`verification/m4/implementation.json.gz`. #97 renewed both over the
whole-crate subjects, and they are gzip-compressed because each exceeds
GitHub's 100 MiB file limit. `verification/m4/assurance.tar.gz` stays the
historical M4 assurance archive. Discovery produces a review candidate;
independent check mode re-extracts and compares source/generated identities,
inventories, dependencies and axioms against that reviewed lock. Neither
discovery nor runtime acceptance substitutes for that check, and no universal
refinement or all-documentation execution claim follows.

The #97 extraction renewal removes data-bearing `format!` calls from the
contracts subject instead of modelling erased formatter arguments. The Rust
compatibility tests compare the replacement text with the previous formatting
expressions; the generated subjects must still come directly from the selected
extractors. The M4 source policy reviews exactly ten frontend opaque functions,
four frontend host-handle types, one backend debug function and ten excluded
frontend host adapters. Complete annotated-item byte hashes and extents bind
every rename, variant suffix, exclusion and reviewed opaque declaration; these
are not blanket annotations or extracted-body claims. The three private logical
tree `Debug` derives remain test-only. The single out-of-line effect oracle is
accounted separately only under its exact test-only parent-module directive.

The inherited-boundaries inventory remains an immutable historical declaration
preservation baseline, not a current extraction receipt. A current reviewed lock
must be produced by discovery from committed source, reviewed separately, then
checked by an independent extraction. Regenerating subjects or passing an
individual Lean build does not renew the retained historical implementation
receipt, nor cover later changes to the procedure-lineage implementation.

## Calculator amendment to draft.5

Select an exact programmable calculator as the first AI-authoring reference application. Its library uses arbitrary-precision integers and normalized rationals. Decimal input is exact, and division does not truncate. Noble's wrapping `I64` operators and bootstrap scope remain unchanged.

[CALCULATOR.md](CALCULATOR.md) defines expression precedence, numeric errors, lexical definitions, state preservation, budgets, and independent benchmark acceptance. MA1 through MA3 follow M4 and explicit library/tool gates. All [calculator scenarios](conformance/calculator-cases.json) remain unexecuted. Approximation and symbolic mathematics remain later extensions.

## Worker-contract amendment to draft.5

Tighten runtime-selected interfaces, explicit effect widening, recipe round trips, package dependencies, bounded admission, async ownership, and failure observations. These contracts add no agent-specific kernel syntax and do not expand Core-Bootstrap.

[Worker conformance](WORKER-CONFORMANCE.md) defines a generated pure worker plus
an independently authorized shell action. Its
[scenarios](conformance/worker-cases.json) include cancellation races, hostile
packages, and exhausted budgets. M6 retains executed WORKER-08 local task-owner
races; that evidence is not an actual worker/shell service or full MW-WORKER
conformance. MW1/MW2 retain separate open language, service, implementation and
proof gates; neither the native receipt nor the task-core audit closes them.

## Octet contract amendment to draft.5

[OCTET-ADOPTION.md](OCTET-ADOPTION.md) maps inspected Octet contracts to Noble's existing owners. The amendment adds protected witnesses and observation-based receipts, nominal constructor invariants, explicit lifecycle coverage, and resolved effect admission. Rust architecture policy supplements the existing full deny-all lint gate.

[Adoption scenarios](conformance/octet-adoption-cases.json) retain unexecuted status. Octet source-shape checks and fixture-scoped analysis do not replace Charon → Aeneas → Lean or establish Noble runtime correctness. No new kernel syntax, toolchain pin, or implementation dependency is selected.

## Changes in draft.5

1. Select `Contracts-Draft`: typed contracts and first-class evidence companions without changing ordinary `Program<S,T,e>` execution.
2. Define checked composition, runtime family instantiation, and applicability guards. No runtime proof search is required.
3. Specify verification, explanation, and proof-required build operations with distinct claim outcomes and independent admission policy.
4. Add MC1/MC2, PO-19 through PO-21, and [contract scenarios](conformance/contract-cases.json). MC1 now has a bounded experimental implementation; MC2 and universal contract correctness remain open.
5. Keep concrete contract grammar, companion representation, and portable encoding as explicit implementation-entry gates.

## Changes in draft.4

1. Require Charon → Aeneas → Lean for the entire semantic kernel and target the route across all Noble-owned production Rust.
2. Move resource-table decisions to the same route. Keep physical effects and synchronization behind explicit boundary contracts.
3. Replace the mandatory Verus lane with reviewed non-kernel exceptions. No exception is currently selected.
4. Require complete source inventories, extraction/proof coverage, and CI rejection of missing or unsupported required functions.
5. Keep implementation, pins, and proofs separate from specification adoption. This revision alone does not establish Aeneas compatibility or a verified Noble kernel.

## Changes in draft.3

1. Require a WasmGC/managed-linear-memory comparison without selecting either backend.
2. Add native-boundary review, scoped Miri checks, and explicit decoding stages. Zerocopy remains optional.
3. Clarify branch joins, Rust domain types, resource cleanup, contract snapshots, and mandatory admission checks.
4. Add [adaptation scenario designs](conformance/adaptation-cases.json). At draft.3 their ledger recorded the scoped M3 execution of ADAPT-08/09/10/12 and the remaining designs as unexecuted; the current ledger records 14 ADAPT cases `implemented/passed` with proof open or not-applicable (ADAPT-17 with a frozen NO-GO decision), and ADAPT-02, ADAPT-03, ADAPT-16 and ADAPT-18 remain absent or not-run. [Source provenance](SOURCES.md) records the study and adoption boundary.

## Authority rule

Requirements in this family apply only to their declared subsets. A mismatch between two current documents is a defect, not permission to choose the easier rule.

The core owns language semantics. Profile documents add explicit boundary contracts. They cannot weaken core safety or turn a partial implementation into full-profile conformance.

The new revision preserves inherited requirement IDs. Reports must include the document revision, not only the ID. DEC-N001 consolidates decisions previously spread across the core, safety, verification, and WIT registers.

Syndicate/Synit with Preserves remains the selected concurrency direction. Its full normative profile is still open and does not block the core. Finite selected M8 choreography is accepted only in its recorded scope;
general/user-defined choreography and durability remain optional, open work.

## Validation

From the project root:

```sh
bun tools/cairn-specs.mjs --self-test
bun tools/check-specs.mjs --self-test
bun tools/cairn.mjs validate --root .
```

The validators check Cairn structure, compatibility views, document links, requirement preservation, fixture references, status fields, and roadmap dependencies. They do not parse or run Noble source.

[The Cairn workflow](../.cairn/README.md#edit-a-specification) explains how to update canonical documents and refresh the compatibility views.
