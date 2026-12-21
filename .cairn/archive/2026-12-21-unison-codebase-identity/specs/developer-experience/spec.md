# Unison-inspired content-addressed identity, evidence cache, and Aspen-ready codebase database

## ADDED Requirements

### Requirement: UCB-ID-01
r[UCB-ID-01]

Noble codebase identity tooling MUST compute distinct structural, syntactic, nominal, and closure BLAKE3 digests for indexed declarations rather than collapsing all identities into structural-only hashes.

- **Alpha-invariant structural hash.** Pure definitions and contracts MUST normalize bound parameter names before computing `structural_hash` so metadata-only local renames preserve `structural_hash` and `closure_hash`.
- **Nominal type preservation.** Distinct `opaque` and `variant` declarations MUST salt `nominal_hash` with `(module, version, declaration_name, kind)` so distinct nominal types over identical representations (e.g., `UserId` vs `OrderId` over `I64`) NEVER produce identical nominal hashes (`DX-TYPE-01`, `DX-TYPE-03`).
- **`reflect` syntax preservation.** Verbatim `syntax_hash` MUST distinguish behaviorally equivalent but syntactically distinct recipes (e.g., `[ 1 1 + ]` vs `[ 2 ]`, `L14`).

#### Scenario: UCB-CASE-01 dual identity invariants

- GIVEN two opaque declarations `UserId` and `OrderId` over `I64`, two recipes `[ 1 1 + ]` and `[ 2 ]`, and two alpha-equivalent contracts differing only in parameter names
- WHEN dual BLAKE3 identities are computed
- THEN `nominal_hash(UserId) != nominal_hash(OrderId)`, `syntax_hash([ 1 1 + ]) != syntax_hash([ 2 ])`, and the alpha-equivalent contracts share identical `structural_hash` and `closure_hash`

### Requirement: UCB-STORE-01
r[UCB-STORE-01]

Experimental codebase and evidence storage MUST operate behind a pluggable transactional `CodebaseStore` boundary supporting both `redb` and `sqlite` backends on top of Aspen/Molten-compatible BLAKE3 chunk and snapshot envelopes, while keeping Git-tracked `.noble` files bidirectionally exportable and leaving `noble-kernel` and `noble-contracts` untouched.

- **Backend parity.** Both `redb` (pure-Rust ACID) and `sqlite` (WAL relational) backends MUST implement identical definition, name-index, evidence, chunk, and deterministic Aspen snapshot semantics.
- **Tamper-evident Aspen snapshots.** Exported `aspen-codebase-snapshot/v1` envelopes MUST carry a root BLAKE3 digest over all chunks, definitions, and evidence records; importing a tampered snapshot MUST fail closed without mutating the target database.

#### Scenario: UCB-CASE-02 cross-backend redb/sqlite Aspen snapshot parity and tamper refusal

- GIVEN a workspace indexed into a `redb` store and exported as an `aspen-codebase-snapshot/v1` envelope
- WHEN the snapshot is imported into a fresh `sqlite` store and also re-tested with a 1-byte tampered chunk
- THEN the valid import reproduces byte-identical definition/evidence queries across `redb` and `sqlite`, and the tampered snapshot is refused fail-closed

### Requirement: UCB-CACHE-01
r[UCB-CACHE-01]

Content-addressed proof caching and dependency-graph `impact` analysis MUST key cached evidence by `BLAKE3(closure_hash || checker_pin)`, cache ONLY independently rechecked acceptances, and distinguish metadata-only renames from semantic edits.

- **Sound cache boundary.** Failed, unknown, unverified, or non-rechecked runs MUST NEVER populate the evidence cache; a changed `checker_pin` or changed `closure_hash` MUST force a cache miss.
- **Rename-invariant impact.** `impact` MUST report zero stale proofs for metadata-only local renames and MUST enumerate every transitively affected contract/proof on semantic edits, supporting opt-in `--auto-prove` via `noble verify --proof-producer egglog`.

#### Scenario: UCB-CASE-03 content-addressed proof cache and stale-proof impact

- GIVEN a verified contract cached in `redb` and `sqlite`, a metadata-only rename of its parameter names, a semantic edit to its program, and a false contract
- WHEN `verify-cached` and `impact` run
- THEN unchanged and renamed versions hit verified evidence with zero stale proofs, the false contract is never cached, and the semantic edit flags the exact stale contract for targeted re-verification

### Requirement: UCB-FLOW-01
r[UCB-FLOW-01]

Alpha-invariant lemma search, pure closure mobility, one-shot effect-row handler substitution, and runnable doc watches MUST enforce Noble's `Data` eligibility, linear resource safety, and non-executable watch boundaries.

- **Alpha-invariant search.** `find` MUST match stack signatures and proposition patterns modulo bound variable renaming.
- **Safe closure mobility.** `bundle` MUST refuse non-`Data` linear resources and ambient effects; receiver `admit` MUST verify every chunk BLAKE3 digest and run independent admission before caching.
- **One-shot effect rows & non-executable watches.** `effects-test` MUST reject multi-shot handlers and undeclared effects; `watch` MUST bind every doc assertion to the target definition's `closure_hash` without entering executable `.noble` admission.

#### Scenario: UCB-CASE-04 search, closure mobility, one-shot effects, and doc watches

- GIVEN `fixtures/bv64-algebra.noble`, a pure `Data` closure vs a non-`Data` linear closure, one-shot vs multi-shot effect handlers, and a `.noble` file with `> watch` expressions
- WHEN `find`, `bundle`/`admit`, `effects-test`, and `watch` run
- THEN `find` retrieves alpha-matching lemmas, pure closures verify and admit across stores while non-`Data` / tampered bundles fail closed, one-shot handlers run deterministically while multi-shot handlers fail closed, and watches report exact `closure_hash` provenance
