# Later Spike: Optional `@post` Postconditions & `@inv` Loop Invariants on NSSA

## 1. Objective & Experiment Design

This spike evaluates whether adding strictly optional, first-order `@post` (function postcondition) and `@inv` (loop invariant on `for` headers) annotations directly onto Noble SSA (`.nssa`) — paired with a reusable, kernel-checked Lean 4.35 Verification Condition Generator (`vcGen`) — eliminates per-function proof burden while preserving Noble's minimal first-order waist (`AGENTS.md §2`) and pure-Lean trust boundary (zero SMT solvers, zero `bv_decide`/`native_decide`, zero new surface frontend).

### Matched Before / After Experimental Controls
All measurements hold the following variables **strictly identical** between Before and After:

| Controlled Variable | Value (Identical in Before & After) |
|---|---|
| **Kernel** | `mem_fill` (`fixtures/pilot/mem_fill.nssa` vs `fixtures/pilot/mem_fill_annotated.nssa`, 47 B regalloc x86-64 build, 13 instructions, 5 fragments) |
| **Executable SSA identity (`ssa_blake3`)** | Identical bit-for-bit across both files (`body()` and `ssa_blake3()` unchanged; all 46 golden production kernels unchanged) |
| **Behavioral specification** | `NoblePilot.MemFill.memFillSpec` (filled range `[outBase, outBase + len)` equals `some (val & 0xff)`, writable tail `[outBase + len, outBase + outSize)` preserved, read-only guard `[roBase, roBase + roSize)` preserved) |
| **Input domain** | Every valid `memFillCall regs stk ro out0` (`valid layout a = true`) with arbitrary initial stack `stk : Mem` and `(regs .rdx).toNat ≤ out0.size` |
| **Certified guarantees (Tier A: RegionMachine)** | `ImageBound = true`, `execRegionInsns`, `runMachine`, `insns ≤ insnBound layout (len + 3)`, `u.ok = true`, `u.returned = some (readMem64Le stk (regs .rsp))`, `u.r .rax = regs .rdx`, `u.r .rsp = regs .rsp + 8`, `memFillSpec` |
| **Certified guarantees (Tier B: Linked `spec_verified`)** | All Tier A guarantees promoted into BOTH `ExecRALinkedStrictFlags` AND `ExecRALinked` via `NobleRegionBridge.bridge_transfer`: `halted = true`, `retPc`, `rax = len`, `rsp = rsp + 8`, callee-saved `rbx`/`rbp`/`r12`..`r15`, `peakStack ≤ L.frame`, `unifiedToHeapMem` agreement with `memFillSpec`, `memFramePreserved` outside writable regions, inclusive `insns ≤ insnBound layout (len + 3)` |
| **Independence of After proof** | `NobleNssaVcGen.lean` NEVER invokes `NoblePilot.MemFill.mem_fill_run` or `loop0_inv`; it derives source safety + `memFillPost` purely from `vcGen_sound_entry` + `mem_fill_vcs_hold`, then connects directly to `NoblePilot.MemFill.validated`, `validate_run_bound`, `source_measure_bound`, and `NobleRegionBridge.bridge_transfer` |

---

## 2. Implementation Summary

### 2.1 Strictly Optional `@post` & `@inv` on NSSA (`crates/noble-ssa-ast`, `crates/noble-ssa`)
- **Zero new frontend & zero breaking AST changes:** Added first-order typed AST types (`SpecScopeMode`, `SpecArithOp`, `SpecCmpOp`, `SpecMemSnapshot`, `SpecExpr`, `SpecPred`, `PostAnnotation`, `LoopInvariant`) and a deterministic `#![no_std]` recursive-descent parser (`parse_spec_pred`) in `crates/noble-ssa-ast`, reused directly by `crates/noble-ssa`.
- **Preserves existing kernels & hashes 100%:** `StoreWorldStmt` and `StoreWorldEntryPre` are untouched; `postconditions` and `loop_invariants` are stored on private-field `StoreWorldSsaProgram` alongside a dedicated alpha-normalized digest `compute_spec_annotations_blake3` (`noble-spec-annotations/v1`). All 46 golden crypto/OS kernels hash bit-for-bit identically (`golden_parity_all_46_crypto_and_os_kernels`: PASS), and `fixtures/pilot/mem_fill_annotated.nssa` produces the exact same `ssa_blake3` and `body()` as `fixtures/pilot/mem_fill.nssa`.
- **Fail-closed parser validation:** Rejects empty/trailing syntax (`E_SW_SPEC_PARSE`), `ret` inside `@inv` (`E_SW_SPEC_INVALID_RET`), out-of-scope or unassigned variables (`E_SW_SPEC_UNKNOWN_VAR`), `forall` shadowing (`E_SW_SPEC_SHADOW_VAR`), `@post` inside function body (`E_SW_SPEC_MISPLACED`), `@inv` not immediately preceding a `for` loop (`E_SW_ORPHAN_INV`), and nesting above `MAX_SPEC_DEPTH = 32` (`E_SW_SPEC_TOO_DEEP`).

### 2.2 Sound Lean 4.35 VC Generator & Pure-Lean Discharge (`verification/gpu-lower/proofs/NobleNssaVcGen.lean`)
- **`AnnStmt` / `AnnProg` / `eraseAnn`:** Mirrors `NobleBoundedBreakSem.SWBreakStmt` with explicit loop invariants `@inv : Nat → SEnv → World → Gh → Prop` on `.forLoop`. `memFillAnnProg_erase_eq : (memFillAnnProg regs roSize).erase = NoblePilot.MemFill.source := rfl`.
- **`wpStmt` / `vcStmt` / `vcGen`:** Backward weakest-precondition + loop-VC generator handling assignments, loads/stores, conditionals, `forLoop`, `breakIf`, nested loops, and access safety (`g.ok = true`).
- **`vcGen_sound` & `vcGen_sound_entry`:** Proved ONCE for all annotated NSSA programs using only `[propext, Quot.sound]`.
- **Reusable bridge connectors (`vcGen_to_region_run`, `vcGen_to_bridge_spec_verified`):** Lift any `vcGen`-certified program + `validateBound` + `BridgeProgramClass` directly to `NobleRegionMachine` and `X86_64RegAllocLinkedSem` / `X86_64FlagSafety.RegAllocLinked`.
- **Fail-closed negative controls:**
  - `neg_wrong_invariant_vc_unprovable`: weakening `memFillInv` by dropping the filled-byte clause produces a concrete counterexample state falsifying the generated exit VC (`∃ e mw g, ...` and `¬ AllVCs (vcGen ...)`).
  - `neg_wrong_post_vc_unprovable`: supplying a false postcondition (`0x00` instead of `0x42` on `probeCall`) makes `AllVCs (vcGen ...)` provably false even under the full valid loop invariant.

---

## 3. Matched Before / After Measurements

All line counts below are reported as **non-blank, non-comment code lines** (with raw line counts in parentheses) so comment formatting does not skew comparisons.

### 3.1 Annotation Lines (`@pre` / `@post` / `@inv`)
| Artifact | Before (`mem_fill.nssa`) | After (`mem_fill_annotated.nssa`) | Delta |
|---|---:|---:|---:|
| `.nssa` `@pre` directives | 1 | 1 | `0` |
| `.nssa` `@post` directives | 0 | 3 | `+3` |
| `.nssa` `@inv` directives | 0 | 3 | `+3` |
| **Total `.nssa` annotation lines** | **1** | **7** | **`+6`** |
| Lean annotation definitions (`memFillInv`, `memFillAnnProg`, `memFillPre`, `memFillPost`) | 0 (inlined inside `loop0_inv`) | 27 (39 raw) | `+27` |

*(Note: Currently `memFillInv`/`memFillAnnProg`/`memFillPre`/`memFillPost` are transcribed manually into Lean from `mem_fill_annotated.nssa`. Automatic AST-to-Lean emission of `@post`/`@inv` is out of scope for this spike and is counted honestly above.)*

### 3.2 Hand-Written Kernel-Specific Lemmas (Before vs After)
| Scope | Component | Before (Manual) | After (`vcGen`) | Delta |
|---|---|---:|---:|---:|
| **Tier A: RegionMachine (`mem_fill_run` vs `mem_fill_vcgen_run`)** | Region helpers (`call_parts`, `locate_*`, `storeFits_out`) | 41 (46 raw) | 0 (reused from shared Sec. 2) | `-41` |
| | Manual loop induction (`loop0_inv`) vs VC discharge (`mem_fill_vcs_hold`) | 77 (77 raw) | 48 (50 raw) | `-29` (`-37.7%`) |
| | `evalG` / `evalG_agree` / `FinalMem` wiring (`mem_fill_run` vs `mem_fill_vcgen_run`) | 120 (129 raw) | 36 (45 raw) | `-84` (`-70.0%`) |
| | **Tier A kernel-specific proof total (excl. Lean annotation defs)** | **238 (252 raw)** | **84 (95 raw)** | **`-154` (`-64.7%`)** |
| | **Tier A kernel-specific total (incl. 27 Lean annotation defs)** | **238 (252 raw)** | **111 (134 raw)** | **`-127` (`-53.4%`)** |
| | *Tier A proof bodies only (excluding identical theorem signatures)* | *209* | *56* | **`-153` (`-73.2%`)** |
| **Tier B: Linked `spec_verified` (`bridge_promote_mem_fill` vs `mem_fill_vcgen_spec_verified`)** | Region + source proof | 238 (252 raw) | 48 (`mem_fill_vcs_hold`) | `-190` |
| | Linked bridge promotion (`bridge_promote_mem_fill` + `mem_fill_preserves_callee_saved` vs `mem_fill_vcgen_spec_verified`) | 75 (86 raw) | 66 (67 raw; 42-line sig + 24-line body) | `-9` |
| | **Tier B kernel-specific proof total (excl. Lean annotation defs)** | **313 (338 raw)** | **114 (117 raw)** | **`-199` (`-63.6%`)** |
| | **Tier B kernel-specific total (incl. 27 Lean annotation defs)** | **313 (338 raw)** | **141 (156 raw)** | **`-172` (`-55.0%`)** |
| | *Tier B proof bodies only (excluding identical theorem signatures)* | *261* | *64* | **`-197` (`-75.5%`)** |

*(Both Before and After share `NoblePilot.MemFill.validated` (4 lines), `NoblePilot.MemFill.source_measure_bound` (14 lines), and `NobleRegionBridge.mem_fill_in_bridge_class` (4 lines) identically.)*

### 3.3 Generated Proof / VC Terms
- **Checked-in generated proof files:** `0` lines (VCs are computed structurally inside Lean by `vcGen` during typechecking — no untrusted external VC emitter or generated `.lean` proof file).
- **Generated VCs on `mem_fill`:** Exactly **3** `Prop` obligations:
  1. Entry VC (`pre → wp(setConst; binOp; forLoop_entry)`)
  2. Loop preservation + access-safety VC (`k < (e 2).toNat → Inv k → wp(store; iter_inc) (Inv (k + 1))`)
  3. Loop exit VC (`Inv (e 2).toNat → g.ok = true ∧ post`)

### 3.4 Shared Automation & Infrastructure (One-Time Amortized Cost)
| Component | Location | Code Lines (Raw) |
|---|---|---:|
| Core VC generator + soundness (`AnnStmt`, `wpStmt`, `vcStmt`, `vcGen`, `wpStmt_sound`, `vcGen_sound`, `vcGen_sound_entry`) | `NobleNssaVcGen.lean` §1 | 257 (304 raw) |
| Reusable byte-store, `(ro, out)` region, and `spec_verified` bridge connectors | `NobleNssaVcGen.lean` §2 | 150 (175 raw) |
| **Total shared Lean infrastructure** | `NobleNssaVcGen.lean` §1–2 | **407 (479 raw)** |
| Optional `@post`/`@inv` typed AST, `#![no_std]` parser, alpha-normalized digest, and unit tests | `crates/noble-ssa-ast/src/*`, `crates/noble-ssa/src/nssa_store_world_ir.rs` | `+1,325 / -23` diff lines (incl. 238 test lines) |

### 3.5 Checking Cost (Cold Triple-Kernel Verification)
Measured on the same machine with pinned Lean 4.35.0, `nanoda_bin` under strict `ulimit -s 8192` (`stack_size_bytes: 8388608`, `unpermitted_axiom_hard_error: true`), `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh --verbose`:

#### Matched Single-Theorem Exports (Exact Apples-to-Apples)
| Benchmark | `leanexport` (ms / bytes) | `nanoda_bin` 8 MiB (decls / ms) | `con-ron --verified` (decls / ms) |
|---|---:|---:|---:|
| **Tier A Before:** `NoblePilot.MemFill.mem_fill_run` | `1,628 ms` (`33,333,981 B`) | `5,606` decls / `1,860 ms` | `5,029` decls / `2,239 ms` |
| **Tier A After:** `NobleNssaVcGen.mem_fill_vcgen_run` | `1,646 ms` (`34,094,243 B`) | `5,681` decls / `2,002 ms` (**`+75` decls, `+1.34%`**) | `5,091` decls / `2,229 ms` (**`+62` decls, `+1.23%`**) |
| **Tier B Before:** `NobleRegionBridge.bridge_promote_mem_fill` | `2,075 ms` (`48,974,911 B`) | `6,495` decls / `4,454 ms` | `5,868` decls / `4,166 ms` |
| **Tier B After:** `NobleNssaVcGen.mem_fill_vcgen_spec_verified` | `2,108 ms` (`49,566,043 B`) | `6,562` decls / `4,578 ms` (**`+67` decls, `+1.03%`**) | `5,922` decls / `4,125 ms` (**`+54` decls, `+0.92%`**) |

#### Whole-Module Verification (Including Soundness + Negative Controls)
| Module | `lean 4.35` | `leanexport` | `nanoda_bin` 8 MiB | `con-ron --verified` | `leanchecker-paranoid --fresh` | Axioms |
|---|---:|---:|---:|---:|---:|---|
| `NobleMemFillComplete` (3 roots) | `2,065 ms` (0 err / 0 warn) | `3,239 ms` (`33.34 MB`) | `5,606` decls / `2,721 ms` | `5,029` decls / `3,459 ms` | `308,038 ms` (PASS) | `⊆ [propext, Classical.choice, Quot.sound]` |
| `NobleNssaVcGen` (11 roots) | `1,649 ms` (0 err / 0 warn) | `2,200 ms` (`49.80 MB`) | `6,584` decls / `4,045 ms` | `5,944` decls / `4,158 ms` | `268,209 ms` (PASS) | `⊆ [propext, Classical.choice, Quot.sound]` (`wpStmt_sound`/`vcGen_sound`: `[propext, Quot.sound]` only) |

---

## 4. Honest Conclusion Against `AGENTS.md §2` Admission Rule

> **Admission Rule (`AGENTS.md §2`):** *Add a feature to `Noble SSA` only if it eliminates per-function proof burden or unlocks real verified systems code while preserving the minimal first-order waist.*

**Verdict: ADMIT (with one concrete follow-up boundary).**

1. **Per-function proof burden drops substantially on real looping kernels:** On the matched `mem_fill` benchmark, hand-written kernel proof bodies drop by **`-73.2%`** (Tier A: `209 -> 56` lines) and **`-75.5%`** (Tier B full `spec_verified`: `261 -> 64` lines), and total kernel-specific Lean code drops by **`-53.4%` to `-64.7%`** even counting manual transcription of the `@post`/`@inv` predicates into Lean. All repetitive `evalG` unfolding, `evalG_agree` plumbing, `loop_inv` boilerplate, and `validate_run_bound` / `bridge_transfer` monotonicity wiring disappears behind `vcGen_sound` and `vcGen_to_bridge_spec_verified`.
2. **Negligible checking-cost overhead:** Adding `vcGen` costs only **`+54` to `+75` declarations (`~1.0%–1.3%`)** in `nanoda_bin` (8 MiB stack) and `con-ron --verified`, with zero measurable slowdown in `con-ron` (`-10 ms` / `-41 ms`) and zero additional axioms (`wpStmt_sound` and `vcGen_sound` do not even require `Classical.choice`).
3. **Minimal first-order waist is strictly preserved:** `@post` and `@inv` are strictly optional first-order annotations (bounded `forall`, scalar/memory comparisons, `writes_only`/`preserved` frame predicates) that leave executable NSSA semantics (`StoreWorldStmt`), `ssa_blake3`, and all 46 existing production kernels 100% untouched. Zero SMT solvers, zero surface frontend, zero closures, zero higher-order polymorphism.
4. **Honest remaining boundary (what is NOT yet automated):**
   - The `407`-line shared VC-gen + connector investment breaks even after **~2–3 looping kernels**.
   - In this spike, Rust parses `@post`/`@inv` into a typed, alpha-normalized AST, while the Lean `memFillInv`/`memFillPost` predicates are written directly in Lean (27 lines) rather than mechanically translated from Rust `SpecPred` to Lean `StatePred`. Adding a deterministic consumer-side `SpecPred → Lean StatePred` renderer (owned by `noble-pcc` / `noble-ssa-ast`, never untrusted `noble-lower`) is the natural next step before scaling `@post`/`@inv` across all looping OS/crypto kernels.
   - Loop termination bounds (`source_measure_bound`, 14 lines) remain separate from functional `@inv` VCs; unifying them with `@bound` annotations is optional future work.

Upstream Friction: none
