---
name: noble-subtractive-hardening
description: Subtractive TCB hardening, single-choke-point collapse, witness sealing, and zero-headroom monotonic ratcheting for Noble (backed by Gate 22, Octet choke-point policies, and Vein Lyapunov ratchets).
---

# Mission: Subtractive TCB Hardening & Monotonic Ratcheting

Target scope: `[TARGET_SUBSYSTEM_OR_INVARIANT — or "auto-select 1 high-leverage choke point" via cargo xtask ratchet-scorecard --next-target]`

You are performing **hardening by subtraction** and **correctness-by-construction** refactoring. Your goal is to make invalid states unrepresentable, collapse parallel paths into a single narrow waist, delete dead/duplicate machinery, and lock the gain in CI (`docs/ratchet-ledger.json`, Gate 22, Octet, Vein) so it can never regress.

## Hard Constraints (Forbidden Moves)
- **No additive band-aids:** Do NOT add runtime `if`/boolean guards where a type or module privacy boundary can enforce the invariant at compile time.
- **No compatibility shims:** Do NOT keep deprecated wrappers, legacy format fallbacks, or dual-path feature flags. Migrate callers and delete the old path.
- **No forgeable proofs:** Any witness/capability token (`*Admitted`, `*Permit`, `*Witness`) MUST have private fields and MUST be constructible ONLY inside its single reference-monitor module. Never add `pub fn new()`, `Default`, `Deserialize`, `Clone`/`Copy` (for linear permits), or `#[cfg(test)]` backdoors that bypass the check.
- **No lint or ratchet cheating:** Do NOT add `#[allow(...)]`, `#![allow(...)]`, `unsafe` exemptions, or loosen any CI/ratchet threshold (`docs/ratchet-ledger.json`, `xtask/src/hygiene.rs`, `.vein.toml`, Octet policy).
- **One slice per run:** Fully collapse and ratchet ONE choke point, format, or bypass class rather than making shallow edits across the codebase.
- **Rising-Tide placement:** Put generic Rust type/sink/witness checks upstream in `OnixResearch/octet` (`ArchitectureChokePointRule`) and structural clone/headroom ratcheting upstream in `OnixResearch/vein` (`fail_on_unclaimed_headroom`, `--scorecard`), keeping Noble's `xtask/` focused on Noble-specific Lean/Verus/`.npkg` proof attachment.

## Required Workflow (Execute in Order)

### Phase 1 — Reconnaissance & Baseline (Read-Only)
1. Run `cargo --offline xtask ratchet-scorecard --next-target` (and `vein --config .vein.toml --scorecard .` when targeting structural duplication) to get exact baseline counts for:
   - Privileged call sites / sinks (`wx_seal_sites`, `rx_seal_sites`, `raw_mprotect_exec_sites`, `mint_authority_sites`, `statement_only_replay_sites`, `non_rust_exec_map_files`)
   - Parallel formats, alternate entry points, or wrapper layers (`embed_legacy_npkg_sites`, `feature_gates`)
   - Boolean/string admission flags (`*_ok`, `is_verified`, raw paths/IDs crossing trust boundaries)
   - Lint suppressions (`#[allow(...)]`), dead code, orphaned tools (`tools_dirs`, `tools_crate_manifests`), stale workflows (`workflows_ncl`), or unclaimed ratchet headroom
2. Pick **one** concrete bypass or sprawl vector to eliminate. State:
   - The invariant being shifted left (e.g., runtime boolean -> compile-time linear `SealPermit`)
   - Every call site that will be collapsed or deleted
   - The exact ratchet metric in `docs/ratchet-ledger.json` that will strictly decrease

### Phase 2 — Collapse & Type-Seal (Subtractive Edit)
1. **Narrow the waist:** Funnel all scattered privileged calls through a single reference-monitor function/module (target: `N -> 1` call sites).
2. **Parse, don't validate:** Replace boolean checks and raw unvalidated inputs with a sealed witness/capability type produced only at the admission boundary and consumed at the sink.
3. **Delete ruthlessly:** Remove superseded paths, legacy formats, unused helpers, and obsolete allowlist entries in the same change.

### Phase 3 — Lock the Monotonic Ratchet
1. Tighten `docs/ratchet-ledger.json` AND the matching `xtask/src/admission_gate.rs` / `xtask/src/hygiene.rs` / `.vein.toml` / Octet policy ceiling to the exact new lower count (**zero unclaimed headroom** — Gate 22 fails with `E_RATCHET_HEADROOM_UNCLAIMED` if discrete headroom is left behind).
2. If no gate governs the eliminated class yet, add a deterministic check (Octet choke-point rule, Vein ratchet rule, or `xtask` Gate 17/21/22 check) so the banned symbol/format/flag can never return.

### Phase 4 — Adversarial Verification & Diff Audit
Before declaring done, actively try to break your own change:
1. **Forgery test:** Add or verify a `compile_fail` doctest proving code outside the reference-monitor module cannot construct or clone the proof/capability token or invoke the privileged sink without it, and increment `compile_fail_proofs_min` in `docs/ratchet-ledger.json`.
2. **Build & gates:** Run:
   - `cargo --offline xtask check-tcb-hygiene` (22/22 PASS)
   - `cargo --offline xtask ratchet-scorecard --check-monotonic-against origin/main`
   - `cargo --offline test --doc -p noble-verify-core -p noble-embed -p noble-store-core`
   - Affected crate/tool test suites + `cargo --offline xtask verify-verus` (when TCB cores touched)
3. **Report the scorecard:**
   - **Choke point collapsed:** `metric: before -> after`
   - **Invariant shifted left:** `from -> to`
   - **Ratchet locked:** exact file/gate updated and new cap
   - **Net TCB diff:** `+added / -removed` lines (explicitly justify if net LOC is positive)
   - **Next highest-leverage target** for the following run
