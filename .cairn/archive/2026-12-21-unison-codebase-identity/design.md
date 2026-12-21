## Context

Noble keeps plain Git-tracked `.noble` and `.noble-contract` text files as its reviewable source of truth while exploring Aspen/Molten-backed distributed storage (`redb` + `blake3` + Preserves envelopes + content-addressed chunk stores) and SQLite queryability for codebase/proof indexing. Any Unison-inspired codebase database MUST remain an **untrusted, derived/experimental layer**: independent kernel admission (`noble-kernel`), contract preparation (`noble-contracts`), and pinned Lean 4.35 verification remain the sole acceptance authorities.

## Architecture & Decisions

### 1. Dual Canonical Identity (`UCB-ID-01`)
Every indexed definition, nominal type, contract, or lemma carries four distinct BLAKE3 digests:
- `structural_hash`: computed over alpha-normalized (De Bruijn indexed) AST tokens so pure local variable renames and formatting edits produce the exact same hash.
- `syntax_hash`: computed over verbatim token sequences so `reflect` (`L14`: `[ 1 1 + ]` vs `[ 2 ]`) never collapses distinct syntactic recipes.
- `nominal_hash`: `BLAKE3("noble-nominal/v1" || module || version || decl_name || kind || structural_hash)` so distinct `opaque` / `variant` declarations over identical representations (`UserId` vs `OrderId` over `I64`) NEVER unify (`DX-TYPE-01`/`03`).
- `closure_hash`: `BLAKE3("noble-closure/v1" || structural_hash || sorted_transitive_dep_hashes)` capturing the exact semantic closure.

### 2. Pluggable `CodebaseStore` (`redb` + `sqlite`) on Top of Aspen (`UCB-STORE-01`)
`tools/noble-codebase/src/store.rs` defines a single transactional trait `CodebaseStore` implemented by two experimental backends:
- **`RedbStore`** (`redb`): pure-Rust ACID B-tree tables (`definitions`, `name_index`, `evidence`, `chunks`, `aspen_log`), matching Aspen/Molten's own local durable store with zero C FFI.
- **`SqliteStore`** (`rusqlite` bundled, WAL mode): relational SQLite tables (`definitions`, `name_index`, `evidence`, `chunks`, `aspen_log`) enabling SQL queries over dependency graphs, proof axioms, and cache hit rates.

Both backends speak the exact same **Aspen-compatible deterministic envelope & chunk protocol (`aspen-codebase-snapshot/v1`)**:
- Immutable BLAKE3 chunk store (`put_chunk` / `get_chunk` with read-back hash verification).
- Deterministic append-only mutation log (`aspen_log`) and verifiable full snapshot export/import (`export_snapshot` / `import_snapshot`), enabling lossless, BLAKE3-verified cross-backend migration (`redb -> AspenSnapshot -> sqlite` and vice versa) plus bidirectional `.noble` file sync (`index` / `export-files`).

### 3. Content-Addressed Evidence Cache & Rename-Invariant `impact` (`UCB-CACHE-01`)
- `evidence_key = BLAKE3("noble-evidence/v1" || closure_hash || checker_pin)`.
- `verify-cached` checks the active store (`redb` or `sqlite`) before invoking `noble verify`. On hit, it verifies the stored entry's BLAKE3 integrity digest and returns the cached `MC1Proof.lean` + receipt (`cache_hit: true`). On miss, it invokes `noble verify` (optionally `--proof-producer egglog`) and stores ONLY `outcome == "proved" && independent_recheck == true` results; rejected/unknown/unverified outcomes are NEVER cached.
- `impact` compares a workspace directory against the store:
  - Identical `closure_hash` + changed local identifiers → classified `metadata-rename`, **zero stale proofs**.
  - Changed `closure_hash` → classified `semantic-change`, walks reverse dependency edges to list every impacted downstream definition, contract, and stale proof, and with `--auto-prove` re-verifies ONLY the impacted contracts via `noble verify --proof-producer egglog`.

### 4. Search, Closure Mobility, One-Shot Effect Rows & Runnable Watches (`UCB-FLOW-01`)
- **`find`**: De Bruijn-normalizes stack signatures (`I64 I64 -> I64`) and proposition patterns (`(Eq I64 (add ?0 ?1) (add ?1 ?0))`) to find matching definitions/lemmas (including `fixtures/bv64-algebra.noble`) modulo alpha-renaming.
- **`bundle` / `admit`**: exports a `Data`-only pure definition + its transitive dependency chunks as an `aspen-closure/v1` bundle with a root BLAKE3 digest; refuses any non-`Data` linear resource or ambient host effect (`mobility-ineligible`). Receiver `admit` validates every chunk hash, checks `Data` eligibility, checks cache by `closure_hash`, and runs independent admission before storing.
- **`effects-test`**: enforces **one-shot** typed effect rows (rejecting multi-shot/resume-twice handlers that violate linear resource accounting) and runs deterministic pure handler substitution (`Clock`, `Store`, `Log`).
- **`watch`**: evaluates `> watch` documentation assertions bound to exact definition `closure_hash`es, reporting provenance and staying strictly outside executable `.noble` admission.

## Evaluation Scenarios (`UCB-CASE-01`..`UCB-CASE-08`)

- `UCB-CASE-01`: Dual identity invariants (`UserId != OrderId`, `[ 1 1 + ]` syntax hash != `[ 2 ]`, local variable rename preserves `structural_hash` and `closure_hash`).
- `UCB-CASE-02`: Pluggable `redb` and `sqlite` codebase DB parity + BLAKE3-verified cross-backend Aspen snapshot transfer (`redb -> snapshot -> sqlite` and tampered snapshot refusal).
- `UCB-CASE-03`: Content-addressed proof cache miss -> real `noble verify --proof-producer egglog` -> instant cache hit on both `redb` and `sqlite`, plus refusal to cache false/failed contracts.
- `UCB-CASE-04`: `impact` distinguishes metadata-only local rename (`0` stale proofs) from semantic edit (detects exact stale contract + `--auto-prove` re-verifies affected contract).
- `UCB-CASE-05`: Type/proposition-directed `find` over `fixtures/bv64-algebra.noble` modulo alpha-renaming (`x/y/z` matches `a/b/c`).
- `UCB-CASE-06`: `Data`-only pure closure mobility (`bundle` -> `admit` across separate stores) + fail-closed refusal on non-`Data` linear resource capture and tampered chunk hash.
- `UCB-CASE-07`: One-shot typed effect-row handler substitution (`Clock`/`Store`/`Log` deterministic test handler) + fail-closed refusal on multi-shot handler and undeclared effect.
- `UCB-CASE-08`: Runnable `> watch` documentation expressions bound to exact definition `closure_hash` + bidirectional `.noble` file export parity.
