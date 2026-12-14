# Noble Parallel JS Removal Ledger — Phase 1

> **Baseline Commit:** `dce28382e39112d20ea936eba43fd411dc05cbe4`
> **Phase 1 Scope:** Website BLAKE3 decoupling, Identity Canonicalization Protocol (`docs/identity-canonicalization-protocol.md` + `fixtures/identity-canonicalization-golden.json`), and repo-wide reference-graph deletion of confirmed-unreferenced `.mjs` files.
> **Website Closure Manifest:** [`docs/website-js-closure.json`](website-js-closure.json)

---

## 1. Exact Before / After Summary

| Metric | Baseline (`dce2838`) | Deleted (Phase 1) | Added / Edited (Phase 1) | Remaining (After Phase 1) | Net Delta |
|---|---:|---:|---:|---:|---:|
| **`.mjs` Files** | **662** | **-541** | **+1** (`blake3.mjs`) | **122** | **-540 (-81.6%)** |
| **`.mjs` Lines** | **345,342** | **-245,141** | **+244 / -23** | **100,422** | **-244,920 (-70.9%)** |

### Breakdown of Remaining 122 `.mjs` Files (`100,422` LOC)

| Track / Fate | Files | Lines | Notes |
|---|---:|---:|---|
| **Website JS Closure (Retained Permanently)** | **29** | **20,817** | Self-contained browser WASM Studio, `noble-lang.org` builder/test, Cloudflare Worker relay; **0 imports** from `tools/noble-spec-dossier/`. |
| **Wave 1 Rust Port Targets (CI / Core Tooling / Dossiers / Scripts)** | **43** | **40,538** | `tools/noble-spec-dossier/` (21), `scripts/` (8), `tools/noble-crypto-so/` (4), `tools/noble-release/` (2), `tools/noble-linkset/` (2), `tools/noble-mcp/` (2), `tools/noble-json/` (2), `tools/noble-core/` (2). |
| **Wave 2 Rust Port Targets (Workflow / Rust-Referenced Tools)** | **23** | **12,307** | `tools/noble-rsi-factory/` (16), `tools/noble-proof-oracle/` (2), `tools/noble-smp-crypto-pipeline/` (1), `tools/noble-smp-spsc-bench/` (1), `verification/gpu-lower/` (1), `verification/levenshtein/` (2). |
| **Wave 3 Port-or-Retire Standalone NSSA Tool Subdirs** | **27** | **26,760** | Standalone NSSA prototype/tool dirs with zero CI/workflow/Rust references (except `tools/noble-sandbox/wan-mesh-daemon.mjs` guarded by `scripts/check-tcb-hygiene.sh`). |
| **Total Remaining** | **122** | **100,422** | Exact match (`29 + 43 + 23 + 27 = 122`; `20,817 + 40,538 + 12,307 + 26,760 = 100,422`). |

*(Verification: `20817 + 40538 + 12307 + 26760 = 100422`.)*

---

## 2. Deleted in Phase 1 (`541` Files / `245,141` Lines)

Every deleted file was audited across the entire repository (`.github/workflows/`, `scripts/`, `workflows/*.ncl`, `flake.nix`, `crates/`, `tools/`, `README.md`, `AGENTS.md`, and kept `verification/` files) and confirmed to have **0 exact-path references** and **0 unique-basename references** in any active root.

| Deleted Group | Files Deleted | Lines Deleted | Preserved Live Siblings |
|---|---:|---:|---|
| `verification/gpu-lower/*.mjs` (historical one-off milestone runners) | 111 | 120,568 | Kept `verification/gpu-lower/milestone-nx-w2-regalloc-calls.mjs` (referenced by `crates/noble-lower/src/store_world_regalloc.rs`). |
| Archived pre-NSSA v0 `verification/**/*.mjs` (137 legacy dirs: `calculator-v1`, `ngraph`, `foundation`, `independent-replay`, `intrinsic-proofs`, `scase*`, `wi03*`, `worker*`, `adapt*`, `m4..m8`, `mc1`, `mc2`, etc.) | 415 | 118,884 | Kept `verification/levenshtein/{balls,report}.mjs` (referenced by `workflows/noble-levenshtein.ncl`). |
| Legacy pre-NSSA top-level `tools/*.mjs` (`cairn.mjs`, `cairn-specs*.mjs`, `calculator-headroom*.mjs`, `check-specs*.mjs`, `live-mmap-smoke.mjs`, `live-selected-receipts.mjs`, `m3-wasm*.mjs`, `nickel-ngraph.mjs`, `source-inventory-renew*.mjs`) | 15 | 5,689 | Kept `tools/site.mjs`, `tools/site.test.mjs` (website closure). |
| **Total Deleted** | **541** | **245,141** | |

---

## 3. Remaining `.mjs` Manifest (For Wave 1 / 2 / 3 Workers)

### 3.1 Website JS Closure — Permanent Browser / Pages / Worker JS (`29` Files / `20,817` Lines)

Audited in [`docs/website-js-closure.json`](website-js-closure.json). **Do NOT port or delete**; decoupled from `tools/noble-spec-dossier/` in Phase 1 via `tools/noble-wasm-unikernel/blake3.mjs`.

| Directory / File | Files | Lines | Live Roots |
|---|---:|---:|---|
| `tools/site.mjs`, `tools/site.test.mjs` | 2 | 499 | `.github/workflows/site.yml`, `.github/workflows/site-ci.yml` |
| `tools/noble-wasm-unikernel/**/*.mjs` (incl. new `blake3.mjs`) | 26 | 20,200 | `tools/site.mjs`, browser runtime & studio/join verifiers |
| `tools/noble-mesh-relay/worker.mjs` | 1 | 118 | `.github/workflows/site.yml`, `tools/noble-mesh-relay/wrangler.toml` |

### 3.2 Wave 1 Rust Port Targets (`43` Files / `40,538` Lines)

| Directory | Files | Lines | Live Reference Roots |
|---|---:|---:|---|
| `tools/noble-spec-dossier/` | 21 | 17,448 | `.github/workflows/noble-ci.yml`, `scripts/verify-release-claims.mjs`, `workflows/{generic-synth-spec-breaker,iroh-ai-factory,noble-levenshtein,phase2-gatekeeper-package}.ncl`, `crates/noble-ssa/src/identity.rs` |
| `scripts/` | 8 | 5,117 | `.github/workflows/noble-ci.yml`, `workflows/{noble-cnsa2-suite-ci,noble-proof-boundaries,noble-proof-replay}.ncl` |
| `tools/noble-crypto-so/` | 4 | 3,424 | `crates/noble-pcc/tests/*_byte_proof.rs`, `tools/noble-pack/tests/npkg_integration.rs`, `scripts/check-full-parser-refinement.mjs`, `workflows/{noble-crypto-so-release,noble-compiler-lab-bench}.ncl` |
| `tools/noble-linkset/` | 2 | 5,106 | `.github/workflows/noble-ci.yml`, `crates/noble-ssa/src/identity.rs` |
| `tools/noble-json/` | 2 | 3,642 | `.github/workflows/noble-ci.yml` |
| `tools/noble-core/` | 2 | 2,415 | `.github/workflows/noble-ci.yml` (`noble-core.mjs`); `verify-noble-core-hourglass.mjs` is unreferenced (retire with `.ncore` CI guard) |
| `tools/noble-mcp/` | 2 | 1,807 | `.github/workflows/noble-ci.yml`, `workflows/anneal-certify-pipeline.ncl`, `scripts/noble` |
| `tools/noble-release/` | 2 | 1,579 | `.github/workflows/noble-ci.yml`, `scripts/check-full-parser-refinement.mjs`, `workflows/noble-proof-boundaries.ncl`, `tools/noble-release/*.sh` |

### 3.3 Wave 2 Rust Port Targets (`23` Files / `12,307` Lines)

| Directory / File | Files | Lines | Live Reference Roots |
|---|---:|---:|---|
| `tools/noble-rsi-factory/` | 16 | 7,367 | `workflows/{noble-rsi-campaign,noble-rsi-factory,noble-rsi-multi-kernel-fleet,noble-synth-rsi-fleet}.ncl` (10 workflow-invoked + 6 E2E/freezer scripts) |
| `tools/noble-proof-oracle/` | 2 | 2,878 | Invoked by `tools/noble-rsi-factory/autonomous-campaign.mjs` (`oracle.test.mjs` is its unit test) |
| `verification/gpu-lower/milestone-nx-w2-regalloc-calls.mjs` | 1 | 1,183 | Referenced by `crates/noble-lower/src/store_world_regalloc.rs` |
| `verification/levenshtein/{balls,report}.mjs` | 2 | 400 | `workflows/noble-levenshtein.ncl` |
| `tools/noble-smp-crypto-pipeline/extract_bytes.mjs` | 1 | 323 | `workflows/noble-smp-crypto-pipeline.ncl` |
| `tools/noble-smp-spsc-bench/extract_bytes.mjs` | 1 | 156 | `tools/noble-smp-spsc-bench/run.sh` |

### 3.4 Wave 3 Port-or-Retire Standalone NSSA Tool Subdirectories (`27` Files / `26,760` Lines)

Retained in Phase 1 because they are standalone NSSA feature/tool directories (with receipts cited in `docs/vault/`), not legacy v0 dead code. Wave 3 should decide per directory whether to port to Rust or retire:

| Directory | Files | Lines | Current Live References |
|---|---:|---:|---|
| `tools/noble-sandbox/` | 10 | 9,105 | `wan-mesh-daemon.mjs` checked by `scripts/check-tcb-hygiene.sh`; remaining 9 unreferenced in CI/workflows |
| `tools/noble-rtl/` | 6 | 6,159 | Zero CI/workflow/Rust refs (cited by `verification/gpu-lower/proofs/NobleRtlRecurrenceEquivSem.lean` comment) |
| `tools/noble-ebpf/` | 2 | 4,424 | Zero CI/workflow/Rust refs |
| `tools/noble-specialize/` | 3 | 1,969 | Zero CI/workflow/Rust refs (cited by `verification/gpu-lower/proofs/NobleSpecializerRelSem.lean` comment) |
| `tools/noble-hints/` | 2 | 1,837 | Zero CI/workflow/Rust refs |
| `tools/noble-ship/` | 3 | 1,802 | Zero CI/workflow/Rust refs |
| `tools/noble-pcc-self/` | 1 | 1,464 | Zero CI/workflow/Rust refs |
