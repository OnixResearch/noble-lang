# Twin-Spec & Heuristic-Behind-Checked-Emitter Playbook

Use this playbook whenever authoring a high-performance, SIMD, or superoptimized `.nssa` kernel without letting proof complexity or heuristic bugs cross Noble's Trusted Computing Base (TCB).

> **Core Discipline:** Freeze the behavioral truth **once** (`spec_id` + `contract_id`), prove the simple twin first, isolate untrusted heuristics behind a narrow fail-closed `.nssa` emitter, and treat every incremental `--only` check strictly as a non-admittable `DevDiagnostic`.

---

## 1. Twin-Spec Workflow Under a Frozen `spec_id` + `contract_id`

Redoing proofs after an algorithmic or specification redesign is the single largest avoidable cost in verified systems engineering. Work strictly in three stages:

### Stage 1 — Author the Plain `.nssa` Reference Twin First
- Write a minimal, scalar, directly readable `.nssa` reference implementation that tracks the pure mathematical specification line-by-line (no manual unrolling, no SIMD lane shuffles, no speculative fast paths, no superopt tricks).
- Verify that the plain twin obeys all `.nssa` waist invariants (`AGENTS.md §2`):
  - POD-only index/handle arenas (zero raw pointers stored in memory).
  - Pre-wrap mathematical bounds checks (`@pre writable_const`).
  - Definite assignment (`CheckedDefInit`) and explicit linear `World` state.
  - Zero error-path memory mutations and copy-out → validate → use on volatile/DMA inputs.
- Use the plain twin to shake out missing boundary cases, extract reusable Lean semantic lemmas (`verification/gpu-lower/proofs/`), and serve as an independent executable oracle.

### Stage 2 — Freeze `spec_id` + `contract_id` via 100%-Mutation-Kill Dual-Spec Dossier
- Freeze the 4-layer BLAKE3 identity (`spec_id -> contract_id -> abi_id`) using `tools/noble-spec-dossier/`:
  1. Independent `specA` vs `specB` differential check (`runDualSpecCheck`) across empty, boundary, wraparound, and malformed inputs.
  2. **100% mutation kill rate** (`kill_rate == 1.0`; any surviving mutant fails closed with `E_SPEC_MUTANT_SURVIVED`).
  3. Adversarial red-team pre-gate (`spec-breaker.mjs`) with zero narrow-domain trapdoors or silent error-path mutations.
  4. Detached NIST SP 800-208 LMS human approval (`noble-spec-dossier-lms-approval/v1`).
- Once frozen, `spec_id`, `pure_spec_ast`, and the dossier are **strictly immutable** (`E_SPEC_WRITE_FORBIDDEN`). Implementation agents NEVER modify a frozen spec to make a fast variant easier to prove.

### Stage 3 — Author & Certify Fast / SIMD / Superopt Variants Against the Identical Frozen `spec_id` + `contract_id`
- Keep the **exact same** `spec_id` and `contract_id` across the plain twin and every fast variant (scalar regalloc, AVX2/AVX-512VL SIMD, superoptimized `StoreWorld`, or alternative data layout).
- Measure each optimization in isolation (algorithm/layout → branch elimination → regalloc/superopt → SIMD) using the plain twin as a differential oracle in `noble-synth-check` and live AMD Zen 5 `PROT_NONE` silicon fuzzing (`>= 5,000` runs, `0` mismatches, `0` SIGSEGV, `0` callee-saved clobbers) **before** investing in full Lean proofs.
- Prove refinement of the fast variant directly against the frozen `spec_id` + `contract_id` (or compose the fast-variant-to-plain-twin equivalence with the plain twin's proved refinement of `spec_id`), ensuring every auxiliary speed-only structure (lookup tables, hash chains, staging lanes) is projected away by the spec abstraction and never leaks into `spec_id`.
- Certify the final emitted bytes through consumer-owned Option B (`crates/noble-pcc`: `certify_option_b` with P1-3 `ByteListMatchingBlake3` + P2-2 `CompanionTheoremAst` + triple-kernel Lean 4.35 `nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid --fresh`).

---

## 2. Unproved Heuristic Behind a Narrow Fail-Closed `.nssa` Emitter

Complex search, compression match-finding, scheduling, or hash-probing heuristics are hard to prove optimal and unnecessary to prove sound — **correctness only depends on validating what the heuristic proposes**.

### Architectural Separation Pattern
```text
  [Untrusted Heuristic / Planner]         (outside proof boundary; only needs bounded steps)
        │  candidate (idx, len, dist, tag)
        ▼
  [Narrow Fail-Closed .nssa Emitter]      (verified in Lean 4.35; trusts NOTHING from planner)
        │  1. Pre-wrap mathematical bounds checks
        │  2. Semantic / byte-exact validity check
        │  3. Deterministic fallback or clean error return (0 partial writes)
        ▼
  [Verified Output Buffer / World State]  (refines frozen spec_id + contract_id)
```

### Mandatory Fail-Closed Emitter Rules
1. **Never Trust Heuristic Indices or Lengths:** Treat every index, offset, span length, back-reference distance, and bucket slot from a heuristic as untrusted adversarial input.
2. **Pre-Wrap Mathematical Bounds Checks (Zero `u64` Wraparound):**
   - Never check `off + width <= len` in fixed-width modular arithmetic (which wraps when `off` is near `u64::MAX`).
   - Always check **both** `off <= len` AND `width <= len - off` (or enforce explicit `@pre writable_const` extents with pre-wrap inequalities) before any load/store.
3. **Verify Every Candidate Before Committing:**
   - Before emitting a fast-path copy, match, or rewrite proposed by a heuristic, check the exact semantic precondition (e.g., byte equality across the candidate match window, valid symbol range, canonical frame header, non-overlapping destination).
   - On any rejected candidate, either fall back deterministically to the proved safe slow path (e.g., literal byte emission) or return an error code with **zero writes** to caller-visible buffers.
4. **Keep Proof Burden Small and Local:**
   - The emitter's Lean proof only needs to show: *"for ALL arbitrary `u64` candidate values produced by the heuristic, either the check rejects safely (fallback / zero-mutation error) or the emitted state transition refines `spec_id`."*
   - Because candidates are universally quantified, bugs in the heuristic can degrade throughput but **cannot** cause memory unsafety, wraparound OOB, or specification violations.
5. **Respect Side-Channel & DMA Boundaries:**
   - On cryptographic/secret-bearing paths, do not introduce secret-dependent branches or table indices inside a heuristic fallback; keep the emitted execution trace constant-time (`NobleCtComposition.lean`).
   - On volatile/DMA inputs, copy out into local scalar registers once, validate, then emit (zero double-fetch).

---

## 3. Incremental `--only` Dev Checks Are Strictly Non-Admittable `DevDiagnostic`s

Fast local iteration is essential, but partial checks MUST NEVER masquerade as release verification (Noble TCB Invariants #1, #15, #16):

| Check Mode | Role | Admittable? | Trust Label |
|---|---|---|---|
| `--only <prefix>` / single-kernel `noble-synth-check` | Rapid `1–2 ms` counterexample & goal localization | **NO (`admitted: false`)** | `DevDiagnostic` |
| `noble-witness-check --show` / `cargo xtask check-tcb-hygiene` | Supplementary audit & CI defense-in-depth | **NO (`admitted: false`)** | `DevDiagnostic` / `AuditReport` |
| Full `certify_option_b` + triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid --fresh`) | Consumer-owned statement & byte-list replay | **YES (`admitted: true` iff all gates pass)** | `ReleaseReceipt` / `ReleaseEvidence` |

### Hard Rules for Incremental Dev Workflows
1. **Separate Types at Compile Time (Invariant #16):** Incremental `--only` filters and partial dev checks MUST return a distinct non-admittable `DevDiagnostic` result (never `ReleaseEvidence`, never `ReleaseReceipt`, never `status: "verified"`, never `independent_kernel_verified: true`).
2. **No Partial-Pass Promotion:** Passing `--only foo` proves nothing about whole-module axioms, cross-callee bindings, `peakStackFn`, loader-view ELF coverage, or sibling functions. Always run the full, unfiltered Option B certification suite before claiming completion.
3. **No Dev-Cache Leakage into Receipts (Invariants #2, #3, #12):** Never feed unpinned local `.olean` caches or `--only` summaries into a release store; release certification always compiles from an in-memory pinned `src_snapshot/` with staged `LEAN_PATH = [out_olean, staged_base]`.

---

## 4. Anti-Pattern vs. Required Pattern Quick Reference

| Anti-Pattern (REJECT) | Required Noble Pattern (ADOPT) |
|---|---|
| Writing a clever SIMD/superopt kernel first and tweaking the spec when proofs stall | Freeze 100%-mutation-kill `spec_id` + `contract_id`, prove plain `.nssa` twin first, then prove fast variant against identical frozen `spec_id` |
| Proving complex heuristic search/hash-table internals inside Lean | Keep heuristic outside proof boundary; validate every proposed index/match in a narrow fail-closed `.nssa` emitter with pre-wrap bounds checks |
| Checking `idx + len <= cap` in modular `u64` arithmetic | Check `idx <= cap && len <= cap - idx` before any memory access |
| Treating `--only <fn>` or `noble-synth-check` output as verification authority | Emit strictly typed `DevDiagnostic` (`admitted: false`); require full consumer-owned `certify_option_b` + triple-kernel Lean 4.35 + `>= 5,000` Zen 5 `PROT_NONE` runs for release |
| Relying on `check-tcb-hygiene` static lint alone as proof soundness | Treat `check-tcb-hygiene` (15/15) strictly as supplementary CI defense-in-depth alongside triple-kernel Lean 4.35 replay |
