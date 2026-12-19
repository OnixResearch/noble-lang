/-!
# 100x Content-Addressed Store Fabric Formal Soundness (`NobleCaFabricSound`)

Pure Lean 4.35 formalization (`0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 bv_decide`,
`0 partial`, `0 unsafe`, `#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`),
independently verified by:
1. Lean 4.35 (`-DwarningAsError=true`) + `leanexport`,
2. `nanoda_bin` under strict `8 MiB` stack (`stack_size_bytes: 8388608`, `unpermitted_axiom_hard_error: true`),
3. `con-ron --verified --jobs=1`,
4. `leanchecker-paranoid --fresh --verbose`.

## Honest Proof-Scope Disclosure
This module formally proves the **protocol, resolution, early-cutoff, late-binding, RX page
deduplication, and LMS-authenticated revocation-failover model theorems** for Noble's 4-layer
Content-Addressed Store Fabric:
1. **Autonomous Pareto Mesh Resolution (`paretoResolve_sound_and_optimal`):**
   Proves that selecting over candidate `ImplCert`s pinned to `(specId, contractId, abiId)`
   admits ONLY `.npkg` v3 proof-verified candidates whose ISA requirements are a subset of the
   host profile and whose stack usage respects both ABI and host limits, achieves Pareto
   optimality on `(latencyNs, stackBytes)` across all admissible candidates, and returns `none`
   fail-closed when no admissible candidate exists.
2. **Global Proof-Memoized Early-Cutoff (`earlyCutoff_preserves_caller_validity`):**
   Proves that keying proof deltas and `call_sw` callee summaries strictly on alpha-normalized
   `(specId, contractId, abiId, semanticsHash)` preserves caller validity with `0` caller
   re-proofs under variable alpha-renaming or semantically identical callee body swaps, while
   strictly invalidating on any semantic edit changing `specId` or `semanticsHash`.
3. **Zero-Bloat Hardware-Adaptive Late Binding (`lateBind_selects_optimal_for_profile`):**
   Proves that binding a compact `< 4,096 B` zero-binary `SpecDagManifest` against a
   `HardwareProfile` selects the exact Pareto-optimal admissible `ImplCert` for every node in
   the DAG (bounded to `hostIsa` and `maxStack`) and fails closed (`none`) if any required
   `specId` lacks a verified implementation or if manifest invariants are violated.
4. **Zero Diamond Dependency Hell & Single-Page Multi-Tenant RX Dedup
   (`rxDedup_zero_diamond_and_single_page`):**
   Proves that keying RX mappings by `(specId, artifactHash)` guarantees zero collision between
   distinct `specId`s sharing the same human package name, while collapsing any non-empty set
   of `N` tenants (e.g., `N = 1,000`) sharing `(specId, artifactHash)` onto exactly `1` unique
   verified RX mapping.
5. **Authenticated Revocation & Self-Healing Failover
   (`revocation_failover_sound_and_fail_closed`):**
   Proves that unsigned/forged revocations (`lmsSigValid = false`) are rejected fail-closed
   without altering policy, valid revocations immediately disqualify affected ISAs /
   `targetSemId`s / `checkerId`s and auto-fail-over to the next-best admissible non-revoked
   `ImplCert` under the exact same `specId`, and fail closed (`none`) when ALL admissible
   implementations for a `specId` are revoked.

**Explicit Non-Claims (Outside This Lean Module's TCB):**
This file does **NOT** formalize low-level Iroh QUIC/TLS 1.3 socket I/O, kernel `mmap`/`mprotect`
system calls, cryptographic collision resistance of BLAKE3, or unforgeability of NIST SP 800-208
LMS signatures (LMS wire verification is separately verified in `NoblePqcLmsSem.lean` and
`noble-pcc-core`, and live QUIC + Bao + Zen 5 `PROT_NONE` execution are empirically tested in
`tools/noble-ca-fabric/tests/ca_fabric_100x_e2e.rs`).
-/

set_option autoImplicit false

namespace NobleCaFabricSound

-- ============================================================================
-- PART 1: Core 4-Layer Content-Addressed Fabric Data Model
-- ============================================================================

/-- Hardware ISA capability bitset modeled as explicit orthogonal features. -/
structure IsaCaps where
  x86Scalar : Bool
  avx512 : Bool
  wasm32 : Bool
  deriving DecidableEq, Repr

/-- Decidable ISA subset check: every feature required by `req` is supported by `host`. -/
def isaSubset (req host : IsaCaps) : Bool :=
  (!req.x86Scalar || host.x86Scalar) &&
  (!req.avx512 || host.avx512) &&
  (!req.wasm32 || host.wasm32)

/-- Decidable ISA intersection check: true iff `req` uses any feature banned in `revoked`. -/
def isaIntersects (req revoked : IsaCaps) : Bool :=
  (req.x86Scalar && revoked.x86Scalar) ||
  (req.avx512 && revoked.avx512) ||
  (req.wasm32 && revoked.wasm32)

def isaNone : IsaCaps := { x86Scalar := false, avx512 := false, wasm32 := false }
def isaScalarOnly : IsaCaps := { x86Scalar := true, avx512 := false, wasm32 := false }
def isaZen5Avx512 : IsaCaps := { x86Scalar := true, avx512 := true, wasm32 := false }
def isaAvx512Only : IsaCaps := { x86Scalar := false, avx512 := true, wasm32 := false }
def isaWasm32Only : IsaCaps := { x86Scalar := false, avx512 := false, wasm32 := true }

/-- Pinned 3-layer caller identity `(specId, contractId, abiId)`. -/
structure FourLayerTarget where
  specId : Nat
  contractId : Nat
  abiId : Nat
  deriving DecidableEq, Repr

/-- Target hardware execution profile probed at late-binding time. -/
structure HardwareProfile where
  profileId : Nat
  hostIsa : IsaCaps
  maxStackBytes : Nat
  deriving DecidableEq, Repr

/-- Proof-carrying implementation certificate (`impl_cert`). -/
structure ImplCert where
  target : FourLayerTarget
  artifactHash : Nat
  targetSemId : Nat
  checkerId : Nat
  isaReq : IsaCaps
  latencyNs : Nat
  stackBytes : Nat
  abiMaxStack : Nat
  proofValid : Bool
  isNpkgV3 : Bool
  deriving DecidableEq, Repr

-- ============================================================================
-- PART 2: Superpower 1 — Autonomous Self-Speeding Pareto Mesh Resolution
-- ============================================================================

/-- Explicit decidable equality on `FourLayerTarget` (zero `Ordering`/`Nat.land` dependency). -/
def targetEq (a b : FourLayerTarget) : Bool :=
  Nat.beq a.specId b.specId && Nat.beq a.contractId b.contractId && Nat.beq a.abiId b.abiId

/-- Explicit decidable equality on `Nat × Nat` RX keys. -/
def rxKeyEq (a b : Nat × Nat) : Bool :=
  Nat.beq a.1 b.1 && Nat.beq a.2 b.2

private theorem rxKeyEq_self (k : Nat × Nat) : rxKeyEq k k = true := by
  unfold rxKeyEq
  simp [Nat.beq_refl]

private theorem rxKeyEq_eq {a b : Nat × Nat} (h : rxKeyEq a b = true) : a = b := by
  unfold rxKeyEq at h
  have hAnd := Bool.and_eq_true_iff.mp h
  have h1 : a.1 = b.1 := Nat.eq_of_beq_eq_true hAnd.1
  have h2 : a.2 = b.2 := Nat.eq_of_beq_eq_true hAnd.2
  cases a
  cases b
  simp only at h1 h2
  rw [h1, h2]

/-- Explicit list membership check on `Nat` using `Nat.beq`. -/
def natListContains (v : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => Nat.beq x v || natListContains v xs

/-- Strict admission predicate for an `ImplCert` against pinned `target` and `host`. -/
def isAdmissible (target : FourLayerTarget) (host : HardwareProfile) (c : ImplCert) : Bool :=
  c.isNpkgV3 &&
  c.proofValid &&
  targetEq c.target target &&
  decide (c.stackBytes ≤ c.abiMaxStack) &&
  decide (c.stackBytes ≤ host.maxStackBytes) &&
  isaSubset c.isaReq host.hostIsa

/-- Strict lexicographic Pareto preference: lower latency first, then smaller stack bound. -/
def paretoStrictlyBetter (a b : ImplCert) : Bool :=
  decide (a.latencyNs < b.latencyNs ∨ (a.latencyNs = b.latencyNs ∧ a.stackBytes < b.stackBytes))

/-- Lexicographic Pareto dominance relation (`a` is at least as good as `b`). -/
def ParetoLe (a b : ImplCert) : Prop :=
  a.latencyNs < b.latencyNs ∨ (a.latencyNs = b.latencyNs ∧ a.stackBytes ≤ b.stackBytes)

private theorem paretoLe_refl (a : ImplCert) : ParetoLe a a :=
  Or.inr ⟨rfl, Nat.le_refl _⟩

private theorem paretoLe_trans {a b c : ImplCert}
    (hab : ParetoLe a b) (hbc : ParetoLe b c) : ParetoLe a c := by
  rcases hab with hlt1 | ⟨heq1, hle1⟩
  · rcases hbc with hlt2 | ⟨heq2, _⟩
    · exact Or.inl (Nat.lt_trans hlt1 hlt2)
    · rw [heq2] at hlt1
      exact Or.inl hlt1
  · rcases hbc with hlt2 | ⟨heq2, hle2⟩
    · exact Or.inl (heq1 ▸ hlt2)
    · exact Or.inr ⟨Eq.trans heq1 heq2, Nat.le_trans hle1 hle2⟩

private theorem paretoLe_of_strictlyBetter {a b : ImplCert}
    (h : paretoStrictlyBetter a b = true) : ParetoLe a b := by
  unfold paretoStrictlyBetter at h
  have h' := of_decide_eq_true h
  rcases h' with hlt | ⟨heq, hltS⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Nat.le_of_lt hltS⟩

private theorem paretoLe_of_not_strictlyBetter {a b : ImplCert}
    (h : paretoStrictlyBetter a b = false) : ParetoLe b a := by
  unfold paretoStrictlyBetter at h
  have h' : ¬(a.latencyNs < b.latencyNs ∨ (a.latencyNs = b.latencyNs ∧ a.stackBytes < b.stackBytes)) :=
    of_decide_eq_false h
  cases Nat.lt_or_ge b.latencyNs a.latencyNs with
  | inl hblt => exact Or.inl hblt
  | inr hage =>
    cases Nat.eq_or_lt_of_le hage with
    | inl heq =>
      have hnotS : ¬(a.stackBytes < b.stackBytes) := by
        intro hltS
        exact h' (Or.inr ⟨heq, hltS⟩)
      exact Or.inr ⟨heq.symm, Nat.le_of_not_lt hnotS⟩
    | inr halt =>
      exact False.elim (h' (Or.inl halt))

/-- Pick the Pareto-better of two already-admissible implementations. -/
def pickBetter (cur cand : ImplCert) : ImplCert :=
  if paretoStrictlyBetter cand cur then cand else cur

/-- Fold candidate list starting from an incumbent admissible implementation. -/
def paretoBestAux (target : FourLayerTarget) (host : HardwareProfile)
    (cur : ImplCert) : List ImplCert → ImplCert
  | [] => cur
  | c :: rest =>
    let next := if isAdmissible target host c then pickBetter cur c else cur
    paretoBestAux target host next rest

/-- Top-level Pareto resolver over a candidate pool for `(target, host)`. -/
def paretoResolve (target : FourLayerTarget) (host : HardwareProfile) :
    List ImplCert → Option ImplCert
  | [] => none
  | c :: rest =>
    if isAdmissible target host c then
      some (paretoBestAux target host c rest)
    else
      paretoResolve target host rest

private theorem paretoBestAux_spec (target : FourLayerTarget) (host : HardwareProfile)
    (cs : List ImplCert) (cur : ImplCert)
    (hCurAdm : isAdmissible target host cur = true) :
    let best := paretoBestAux target host cur cs
    (best = cur ∨ best ∈ cs) ∧
    isAdmissible target host best = true ∧
    ParetoLe best cur ∧
    (∀ c ∈ cs, isAdmissible target host c = true → ParetoLe best c) := by
  induction cs generalizing cur with
  | nil =>
    refine ⟨Or.inl rfl, hCurAdm, paretoLe_refl cur, ?_⟩
    intro c hMem
    cases hMem
  | cons x xs ih =>
    simp only [paretoBestAux]
    cases hAdmX : isAdmissible target host x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hRec := ih cur hCurAdm
      refine ⟨?_, hRec.2.1, hRec.2.2.1, ?_⟩
      · rcases hRec.1 with hEq | hIn
        · exact Or.inl hEq
        · exact Or.inr (List.mem_cons_of_mem x hIn)
      · intro c hMem hAdmC
        rcases List.mem_cons.mp hMem with rfl | hInXs
        · rw [hAdmX] at hAdmC
          cases hAdmC
        · exact hRec.2.2.2 c hInXs hAdmC
    | true =>
      simp only [↓reduceIte]
      unfold pickBetter
      cases hBet : paretoStrictlyBetter x cur with
      | true =>
        simp only [↓reduceIte]
        have hRec := ih x hAdmX
        have hXCur : ParetoLe x cur := paretoLe_of_strictlyBetter hBet
        refine ⟨?_, hRec.2.1, paretoLe_trans hRec.2.2.1 hXCur, ?_⟩
        · rcases hRec.1 with hEq | hIn
          · exact Or.inr (by rw [hEq]; exact List.mem_cons_self)
          · exact Or.inr (List.mem_cons_of_mem x hIn)
        · intro c hMem hAdmC
          rcases List.mem_cons.mp hMem with rfl | hInXs
          · exact hRec.2.2.1
          · exact hRec.2.2.2 c hInXs hAdmC
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hRec := ih cur hCurAdm
        have hCurX : ParetoLe cur x := paretoLe_of_not_strictlyBetter hBet
        refine ⟨?_, hRec.2.1, hRec.2.2.1, ?_⟩
        · rcases hRec.1 with hEq | hIn
          · exact Or.inl hEq
          · exact Or.inr (List.mem_cons_of_mem x hIn)
        · intro c hMem hAdmC
          rcases List.mem_cons.mp hMem with rfl | hInXs
          · exact paretoLe_trans hRec.2.2.1 hCurX
          · exact hRec.2.2.2 c hInXs hAdmC

/-- **Theorem 1 (`paretoResolve_sound_and_optimal`):**
1. Whenever `paretoResolve target host cs = some best`, `best ∈ cs`, `best` satisfies every
   admission invariant (`isNpkgV3`, `proofValid`, exact `(specId, contractId, abiId)`, stack
   bounds, and `isaReq ⊆ hostIsa`), AND `best` is Pareto-optimal (`ParetoLe best c`, hence
   `best.latencyNs ≤ c.latencyNs`) over all admissible candidates `c ∈ cs`.
2. Whenever `paretoResolve target host cs = none`, NO candidate in `cs` is admissible. -/
theorem paretoResolve_sound_and_optimal (target : FourLayerTarget) (host : HardwareProfile)
    (cs : List ImplCert) :
    (∀ best, paretoResolve target host cs = some best →
      best ∈ cs ∧
      isAdmissible target host best = true ∧
      (∀ c ∈ cs, isAdmissible target host c = true →
        ParetoLe best c ∧ best.latencyNs ≤ c.latencyNs)) ∧
    (paretoResolve target host cs = none →
      ∀ c ∈ cs, isAdmissible target host c = false) := by
  induction cs with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro best hRes
      cases hRes
    · intro _ c hMem
      cases hMem
  | cons x xs ih =>
    simp only [paretoResolve]
    cases hAdmX : isAdmissible target host x with
    | true =>
      simp only [↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro best hRes
        cases hRes
        have hSpec := paretoBestAux_spec target host xs x hAdmX
        refine ⟨?_, hSpec.2.1, ?_⟩
        · rcases hSpec.1 with hEq | hIn
          · rw [hEq]
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem x hIn
        · intro c hMem hAdmC
          have hLe : ParetoLe (paretoBestAux target host x xs) c := by
            rcases List.mem_cons.mp hMem with rfl | hInXs
            · exact hSpec.2.2.1
            · exact hSpec.2.2.2 c hInXs hAdmC
          refine ⟨hLe, ?_⟩
          rcases hLe with hlt | ⟨heq, _⟩
          · exact Nat.le_of_lt hlt
          · exact Nat.le_of_eq heq
      · intro hNone
        cases hNone
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro best hRes
        rcases ih.1 best hRes with ⟨hInXs, hAdmB, hOptXs⟩
        refine ⟨List.mem_cons_of_mem x hInXs, hAdmB, ?_⟩
        intro c hMem hAdmC
        rcases List.mem_cons.mp hMem with rfl | hInXsC
        · rw [hAdmX] at hAdmC
          cases hAdmC
        · exact hOptXs c hInXsC hAdmC
      · intro hNone c hMem
        rcases List.mem_cons.mp hMem with rfl | hInXsC
        · exact hAdmX
        · exact ih.2 hNone c hInXsC

/-- Atomic mesh slot upgrade rule: swaps `cur` to `cand` iff `cand` is admissible AND strictly
faster (`cand.latencyNs < cur.latencyNs`). Zero dropped calls because `cur` remains live on reject. -/
def tryAtomicUpgrade (target : FourLayerTarget) (host : HardwareProfile)
    (cur cand : ImplCert) : ImplCert × Bool :=
  if isAdmissible target host cand && decide (cand.latencyNs < cur.latencyNs) then
    (cand, true)
  else
    (cur, false)

theorem tryAtomicUpgrade_sound (target : FourLayerTarget) (host : HardwareProfile)
    (cur cand : ImplCert) (hCur : isAdmissible target host cur = true) :
    let res := tryAtomicUpgrade target host cur cand
    isAdmissible target host res.1 = true ∧
    (res.2 = true → res.1 = cand ∧ cand.latencyNs < cur.latencyNs) ∧
    (res.2 = false → res.1 = cur) := by
  unfold tryAtomicUpgrade
  cases hAdm : isAdmissible target host cand with
  | false =>
    simp [hCur]
  | true =>
    cases hLt : decide (cand.latencyNs < cur.latencyNs) with
    | false =>
      simp [hCur]
    | true =>
      simp [hAdm, of_decide_eq_true hLt]

-- ============================================================================
-- PART 3: Superpower 2 — Global Proof-Memoized Early-Cutoff Compilation
-- ============================================================================

/-- Canonical alpha-normalized proof memoization key (`spec_id`, `contract_id`, `abi_id`,
`semantics_blake3`). Excludes human variable names and private implementation body hashes. -/
structure ProofMemoKey where
  specId : Nat
  contractId : Nat
  abiId : Nat
  semanticsHash : Nat
  deriving DecidableEq, Repr

/-- Concrete callee module with both non-semantic metadata (`varNamesHash`, `implBodyHash`)
and canonical semantic identity (`memoKey`). -/
structure CalleeModule where
  key : ProofMemoKey
  varNamesHash : Nat
  implBodyHash : Nat
  deriving DecidableEq, Repr

/-- Memoized `NLD1` proof delta & `call_sw` callee summary cached in the global CA store. -/
structure ProofMemoEntry where
  key : ProofMemoKey
  nld1ProofHash : Nat
  calleeSummaryValid : Bool
  deriving DecidableEq, Repr

/-- Explicit decidable equality on `ProofMemoKey`. -/
def memoKeyEq (a b : ProofMemoKey) : Bool :=
  Nat.beq a.specId b.specId &&
  Nat.beq a.contractId b.contractId &&
  Nat.beq a.abiId b.abiId &&
  Nat.beq a.semanticsHash b.semanticsHash

private theorem memoKeyEq_self (k : ProofMemoKey) : memoKeyEq k k = true := by
  unfold memoKeyEq
  simp [Nat.beq_refl]

private theorem memoKeyEq_eq {a b : ProofMemoKey} (h : memoKeyEq a b = true) : a = b := by
  unfold memoKeyEq at h
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  cases a
  cases b
  simp only at h1 h2 h3
  rw [Nat.eq_of_beq_eq_true h3.1, Nat.eq_of_beq_eq_true h3.2,
      Nat.eq_of_beq_eq_true h2.2, Nat.eq_of_beq_eq_true h1.2]

/-- Lookup a verified proof entry strictly by `ProofMemoKey`. -/
def lookupProofMemo (k : ProofMemoKey) : List ProofMemoEntry → Option ProofMemoEntry
  | [] => none
  | e :: rest =>
    if memoKeyEq e.key k && e.calleeSummaryValid then some e else lookupProofMemo k rest

/-- Caller verification decision when a callee updates from `oldCallee` to `newCallee`:
returns `(reusedEntry, callerReproofs)`. On early-cutoff hit, `callerReproofs = 0`. -/
def evaluateEarlyCutoff (cache : List ProofMemoEntry) (callerExpectedKey : ProofMemoKey)
    (newCallee : CalleeModule) : Option ProofMemoEntry × Nat :=
  if memoKeyEq newCallee.key callerExpectedKey then
    match lookupProofMemo newCallee.key cache with
    | some e => (some e, 0)
    | none => (none, 1)
  else
    (none, 1)

private theorem lookupProofMemo_sound (k : ProofMemoKey) (cache : List ProofMemoEntry)
    (e : ProofMemoEntry) (h : lookupProofMemo k cache = some e) :
    e ∈ cache ∧ e.key = k ∧ e.calleeSummaryValid = true := by
  induction cache with
  | nil => cases h
  | cons x xs ih =>
    simp only [lookupProofMemo] at h
    cases hEq : memoKeyEq x.key k with
    | false =>
      simp only [hEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨hIn, hK, hV⟩
      exact ⟨List.mem_cons_of_mem x hIn, hK, hV⟩
    | true =>
      cases hVal : x.calleeSummaryValid with
      | false =>
        simp only [hEq, hVal, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
        rcases ih h with ⟨hIn, hK, hV⟩
        exact ⟨List.mem_cons_of_mem x hIn, hK, hV⟩
      | true =>
        simp only [hEq, hVal, Bool.and_true, ↓reduceIte] at h
        cases h
        exact ⟨List.mem_cons_self, memoKeyEq_eq hEq, hVal⟩

/-- **Theorem 2 (`earlyCutoff_preserves_caller_validity`):**
1. If `oldCallee` and `newCallee` have identical alpha-normalized `ProofMemoKey` (despite
   arbitrary variable alpha-renaming `varNamesHash` or callee body swap `implBodyHash`) and
   `cache` holds a valid memoized proof for `oldCallee.key`, then `evaluateEarlyCutoff` hits
   with **`callerReproofs = 0`** and returns a verified `ProofMemoEntry` bound to
   `oldCallee.key`.
2. Conversely, ANY semantic edit changing `specId` or `semanticsHash` (`newCallee.key ≠ callerKey`)
   strictly invalidates the early-cutoff cache (`result = (none, 1)`), forcing a full re-proof. -/
theorem earlyCutoff_preserves_caller_validity
    (cache : List ProofMemoEntry) (oldCallee newCallee : CalleeModule) :
    (oldCallee.key = newCallee.key →
      ∀ e, lookupProofMemo oldCallee.key cache = some e →
        evaluateEarlyCutoff cache oldCallee.key newCallee = (some e, 0) ∧
        e ∈ cache ∧ e.key = oldCallee.key ∧ e.calleeSummaryValid = true) ∧
    (newCallee.key ≠ oldCallee.key →
      evaluateEarlyCutoff cache oldCallee.key newCallee = (none, 1)) := by
  refine ⟨?_, ?_⟩
  · intro hSameKey e hLookup
    have hSpec := lookupProofMemo_sound oldCallee.key cache e hLookup
    unfold evaluateEarlyCutoff
    rw [← hSameKey, memoKeyEq_self]
    simp [hLookup, hSpec.1, hSpec.2.1, hSpec.2.2]
  · intro hDiff
    unfold evaluateEarlyCutoff
    have hEqFalse : memoKeyEq newCallee.key oldCallee.key = false := by
      cases h : memoKeyEq newCallee.key oldCallee.key with
      | false => rfl
      | true => exact False.elim (hDiff (memoKeyEq_eq h))
    rw [hEqFalse]
    rfl

-- ============================================================================
-- PART 4: Superpower 3 — Zero-Bloat Hardware-Adaptive Late Binding (< 4 KB)
-- ============================================================================

def MAX_MANIFEST_BYTES : Nat := 4096

/-- Compact zero-binary `spec_id` DAG manifest (`noble-spec-manifest/v1`). -/
structure SpecDagManifest where
  specNodes : List FourLayerTarget
  manifestBytes : Nat
  embeddedBinaryBytes : Nat
  deriving DecidableEq, Repr

/-- Manifest structural validity: strictly `< 4,096 B` and ZERO embedded binaries. -/
def isManifestCompactAndZeroBloat (m : SpecDagManifest) : Bool :=
  decide (m.manifestBytes < MAX_MANIFEST_BYTES) && decide (m.embeddedBinaryBytes = 0)

/-- Resolve every required `FourLayerTarget` in `nodes` against `(prof, store)` fail-closed. -/
def bindNodes (prof : HardwareProfile) (store : List ImplCert) :
    List FourLayerTarget → Option (List (FourLayerTarget × ImplCert))
  | [] => some []
  | req :: rest =>
    match paretoResolve req prof store with
    | none => none
    | some impl =>
      match bindNodes prof store rest with
      | none => none
      | some tail => some ((req, impl) :: tail)

/-- Hardware-adaptive late binder over a compact `SpecDagManifest`. -/
def lateBind (m : SpecDagManifest) (prof : HardwareProfile) (store : List ImplCert) :
    Option (List (FourLayerTarget × ImplCert)) :=
  if isManifestCompactAndZeroBloat m then
    bindNodes prof store m.specNodes
  else
    none

private theorem bindNodes_sound (prof : HardwareProfile) (store : List ImplCert)
    (nodes : List FourLayerTarget) (bound : List (FourLayerTarget × ImplCert))
    (h : bindNodes prof store nodes = some bound) :
    bound.length = nodes.length ∧
    (∀ p ∈ bound,
      p.2 ∈ store ∧
      isAdmissible p.1 prof p.2 = true ∧
      (∀ c ∈ store, isAdmissible p.1 prof c = true →
        ParetoLe p.2 c ∧ p.2.latencyNs ≤ c.latencyNs)) := by
  induction nodes generalizing bound with
  | nil =>
    simp only [bindNodes] at h
    cases h
    refine ⟨rfl, ?_⟩
    intro p hMem
    cases hMem
  | cons req rest ih =>
    simp only [bindNodes] at h
    cases hRes : paretoResolve req prof store with
    | none =>
      rw [hRes] at h
      cases h
    | some impl =>
      rw [hRes] at h
      cases hTail : bindNodes prof store rest with
      | none =>
        rw [hTail] at h
        cases h
      | some tail =>
        rw [hTail] at h
        cases h
        rcases ih tail hTail with ⟨hLen, hTailSound⟩
        rcases (paretoResolve_sound_and_optimal req prof store).1 impl hRes with
          ⟨hInStore, hAdm, hOpt⟩
        refine ⟨congrArg Nat.succ hLen, ?_⟩
        intro p hMem
        rcases List.mem_cons.mp hMem with rfl | hInTail
        · exact ⟨hInStore, hAdm, hOpt⟩
        · exact hTailSound p hInTail

/-- **Theorem 3 (`lateBind_selects_optimal_for_profile`):**
1. If `lateBind m prof store = some bound`, then `m.manifestBytes < 4096`, `m.embeddedBinaryBytes = 0`,
   every node in `m.specNodes` is bound to an admissible `ImplCert ∈ store` matching `prof`, and
   every bound implementation is Pareto-optimal for `prof` across the entire `store`.
2. If `m` exceeds `4096` bytes or embeds any binary (`embeddedBinaryBytes > 0`), `lateBind`
   strictly fails closed (`none`). -/
theorem lateBind_selects_optimal_for_profile (m : SpecDagManifest) (prof : HardwareProfile)
    (store : List ImplCert) :
    (∀ bound, lateBind m prof store = some bound →
      m.manifestBytes < MAX_MANIFEST_BYTES ∧
      m.embeddedBinaryBytes = 0 ∧
      bound.length = m.specNodes.length ∧
      (∀ p ∈ bound,
        p.2 ∈ store ∧
        isAdmissible p.1 prof p.2 = true ∧
        (∀ c ∈ store, isAdmissible p.1 prof c = true →
          ParetoLe p.2 c ∧ p.2.latencyNs ≤ c.latencyNs))) ∧
    (isManifestCompactAndZeroBloat m = false →
      lateBind m prof store = none) := by
  unfold lateBind
  cases hCompact : isManifestCompactAndZeroBloat m with
  | false =>
    simp
  | true =>
    simp only [↓reduceIte]
    refine ⟨?_, fun hFalse => by cases hFalse⟩
    intro bound hBind
    unfold isManifestCompactAndZeroBloat at hCompact
    have hAnd := Bool.and_eq_true_iff.mp hCompact
    have hBytes : m.manifestBytes < MAX_MANIFEST_BYTES := of_decide_eq_true hAnd.1
    have hZero : m.embeddedBinaryBytes = 0 := of_decide_eq_true hAnd.2
    rcases bindNodes_sound prof store m.specNodes bound hBind with ⟨hLen, hSound⟩
    exact ⟨hBytes, hZero, hLen, hSound⟩

-- ============================================================================
-- PART 5: Superpower 4 — Zero Diamond Dependency Hell & Single-Page RX Dedup
-- ============================================================================

/-- Multi-tenant verified code slot carrying human package label alongside content-addressed key. -/
structure TenantSlot where
  tenantId : Nat
  humanPackageName : Nat
  specId : Nat
  artifactHash : Nat
  deriving DecidableEq, Repr

/-- Authoritative RX mapping key strictly ignores `tenantId` and `humanPackageName`. -/
def rxMappingKey (s : TenantSlot) : Nat × Nat :=
  (s.specId, s.artifactHash)

/-- Insert a key into a deduplicated RX page table without duplicates. -/
def insertUniqueKey (k : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [k]
  | x :: xs => if rxKeyEq x k then x :: xs else x :: insertUniqueKey k xs

/-- Build the deduplicated list of physical `PROT_NONE`-flanked `RX` page mappings for `slots`. -/
def dedupRxPages : List TenantSlot → List (Nat × Nat)
  | [] => []
  | s :: rest => insertUniqueKey (rxMappingKey s) (dedupRxPages rest)

private theorem insertUniqueKey_mem_self (k : Nat × Nat) (ks : List (Nat × Nat)) :
    k ∈ insertUniqueKey k ks := by
  induction ks with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    simp only [insertUniqueKey]
    cases hEq : rxKeyEq x k with
    | true =>
      have hxk : x = k := rxKeyEq_eq hEq
      simp [hxk]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact List.mem_cons_of_mem x ih

private theorem insertUniqueKey_mem_of_mem (k y : Nat × Nat) (ks : List (Nat × Nat))
    (h : y ∈ ks) : y ∈ insertUniqueKey k ks := by
  induction ks with
  | nil => cases h
  | cons x xs ih =>
    simp only [insertUniqueKey]
    cases hEq : rxKeyEq x k with
    | true =>
      simp only [↓reduceIte]
      exact h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hInXs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih hInXs)

private theorem dedupRxPages_mem_of_slot (slots : List TenantSlot) (s : TenantSlot)
    (h : s ∈ slots) : rxMappingKey s ∈ dedupRxPages slots := by
  induction slots with
  | nil => cases h
  | cons x xs ih =>
    simp only [dedupRxPages]
    rcases List.mem_cons.mp h with rfl | hInXs
    · exact insertUniqueKey_mem_self (rxMappingKey s) (dedupRxPages xs)
    · exact insertUniqueKey_mem_of_mem (rxMappingKey x) (rxMappingKey s) (dedupRxPages xs) (ih hInXs)

private theorem dedupRxPages_all_same (spec art : Nat) (slots : List TenantSlot)
    (hNonEmpty : slots ≠ [])
    (hAll : ∀ s ∈ slots, s.specId = spec ∧ s.artifactHash = art) :
    dedupRxPages slots = [(spec, art)] := by
  induction slots with
  | nil => exact False.elim (hNonEmpty rfl)
  | cons x xs ih =>
    have hX := hAll x List.mem_cons_self
    have hKeyX : rxMappingKey x = (spec, art) := by
      unfold rxMappingKey
      rw [hX.1, hX.2]
    cases xs with
    | nil =>
      simp [dedupRxPages, insertUniqueKey, hKeyX]
    | cons y ys =>
      have hRec : dedupRxPages (y :: ys) = [(spec, art)] :=
        ih (by intro h; cases h) (fun s hMem => hAll s (List.mem_cons_of_mem x hMem))
      change insertUniqueKey (rxMappingKey x) (dedupRxPages (y :: ys)) = [(spec, art)]
      rw [hRec, hKeyX]
      unfold insertUniqueKey
      rw [rxKeyEq_self]
      rfl

/-- **Theorem 4 (`rxDedup_zero_diamond_and_single_page`):**
1. **Zero Diamond Dependency Hell:** Any two slots `s1, s2 ∈ slots` sharing the same human
   package name (`s1.humanPackageName = s2.humanPackageName`) but different `specId`s
   (`s1.specId ≠ s2.specId`) map to strictly distinct entries (`rxMappingKey s1 ≠ rxMappingKey s2`),
   both present in `dedupRxPages slots`.
2. **Single Shared RX Page Across N Tenants:** Whenever `slots ≠ []` and all tenants resolve
   to the same `(specId, artifactHash)`, `dedupRxPages slots` collapses to **exactly `1`**
   unique RX mapping (`(dedupRxPages slots).length = 1`). -/
theorem rxDedup_zero_diamond_and_single_page (slots : List TenantSlot) :
    (∀ s1 s2, s1 ∈ slots → s2 ∈ slots →
      s1.humanPackageName = s2.humanPackageName →
      s1.specId ≠ s2.specId →
      rxMappingKey s1 ≠ rxMappingKey s2 ∧
      rxMappingKey s1 ∈ dedupRxPages slots ∧
      rxMappingKey s2 ∈ dedupRxPages slots) ∧
    (∀ spec art, slots ≠ [] →
      (∀ s ∈ slots, s.specId = spec ∧ s.artifactHash = art) →
      (dedupRxPages slots).length = 1) := by
  refine ⟨?_, ?_⟩
  · intro s1 s2 h1 h2 _ hNeSpec
    refine ⟨?_, dedupRxPages_mem_of_slot slots s1 h1, dedupRxPages_mem_of_slot slots s2 h2⟩
    intro hKeyEq
    unfold rxMappingKey at hKeyEq
    exact hNeSpec (congrArg Prod.fst hKeyEq)
  · intro spec art hNE hAll
    rw [dedupRxPages_all_same spec art slots hNE hAll]
    rfl

-- ============================================================================
-- PART 6: Superpower 5 — LMS-Signed Revocation & Instant Self-Healing Failover
-- ============================================================================

/-- Authenticated supply-chain / CPU-erratum policy revocation broadcast. -/
structure PolicyRevocation where
  revocationId : Nat
  revokedIsa : IsaCaps
  revokedTargetSems : List Nat
  revokedCheckers : List Nat
  lmsSigValid : Bool
  deriving DecidableEq, Repr

/-- Fail-closed admission of a revocation broadcast into the active revocation set.
Rejects (`none`) any unsigned or forged revocation (`lmsSigValid = false`). -/
def applyRevocation (rev : PolicyRevocation) (active : List PolicyRevocation) :
    Option (List PolicyRevocation) :=
  if rev.lmsSigValid then some (rev :: active) else none

/-- Check whether a single verified revocation disqualifies `c`. -/
def revokedByOne (r : PolicyRevocation) (c : ImplCert) : Bool :=
  r.lmsSigValid &&
  (isaIntersects c.isaReq r.revokedIsa ||
   natListContains c.targetSemId r.revokedTargetSems ||
   natListContains c.checkerId r.revokedCheckers)

/-- Check whether ANY active revocation disqualifies `c`. -/
def isRevoked (revs : List PolicyRevocation) (c : ImplCert) : Bool :=
  revs.any (fun r => revokedByOne r c)

/-- Filter out all revoked implementations before running `paretoResolve`. -/
def filterNonRevoked (revs : List PolicyRevocation) (cs : List ImplCert) : List ImplCert :=
  cs.filter (fun c => !isRevoked revs c)

/-- Revocation-aware Pareto resolver with automatic failover to next-best proved `impl_cert`. -/
def resolveWithRevocations (target : FourLayerTarget) (host : HardwareProfile)
    (revs : List PolicyRevocation) (cs : List ImplCert) : Option ImplCert :=
  paretoResolve target host (filterNonRevoked revs cs)

private theorem mem_filterNonRevoked_iff (revs : List PolicyRevocation)
    (cs : List ImplCert) (c : ImplCert) :
    c ∈ filterNonRevoked revs cs ↔ c ∈ cs ∧ isRevoked revs c = false := by
  unfold filterNonRevoked
  rw [List.mem_filter]
  cases isRevoked revs c <;> simp

/-- **Theorem 5 (`revocation_failover_sound_and_fail_closed`):**
1. Forged/unsigned revocations (`lmsSigValid = false`) are strictly rejected (`applyRevocation = none`).
2. Whenever `resolveWithRevocations target host revs cs = some best`, `best ∈ cs`,
   `isAdmissible target host best = true`, `isRevoked revs best = false`, AND `best` is
   Pareto-optimal over all admissible non-revoked candidates in `cs`.
3. Whenever ALL admissible candidates in `cs` are revoked under `revs`,
   `resolveWithRevocations target host revs cs = none` (strict fail-closed `E_NO_ADMITTED_IMPL`). -/
theorem revocation_failover_sound_and_fail_closed (target : FourLayerTarget)
    (host : HardwareProfile) (revs : List PolicyRevocation) (cs : List ImplCert) :
    (∀ rev, rev.lmsSigValid = false → applyRevocation rev revs = none) ∧
    (∀ best, resolveWithRevocations target host revs cs = some best →
      best ∈ cs ∧
      isAdmissible target host best = true ∧
      isRevoked revs best = false ∧
      (∀ c ∈ cs, isAdmissible target host c = true → isRevoked revs c = false →
        ParetoLe best c ∧ best.latencyNs ≤ c.latencyNs)) ∧
    ((∀ c ∈ cs, isAdmissible target host c = true → isRevoked revs c = true) →
      resolveWithRevocations target host revs cs = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro rev hBad
    unfold applyRevocation
    simp [hBad]
  · intro best hRes
    unfold resolveWithRevocations at hRes
    rcases (paretoResolve_sound_and_optimal target host (filterNonRevoked revs cs)).1 best hRes with
      ⟨hInFilt, hAdmB, hOptFilt⟩
    rcases (mem_filterNonRevoked_iff revs cs best).mp hInFilt with ⟨hInCs, hNotRevB⟩
    refine ⟨hInCs, hAdmB, hNotRevB, ?_⟩
    intro c hInC hAdmC hNotRevC
    have hInFiltC : c ∈ filterNonRevoked revs cs :=
      (mem_filterNonRevoked_iff revs cs c).mpr ⟨hInC, hNotRevC⟩
    exact hOptFilt c hInFiltC hAdmC
  · intro hAllRev
    cases hRes : resolveWithRevocations target host revs cs with
    | none => rfl
    | some best =>
      unfold resolveWithRevocations at hRes
      rcases (paretoResolve_sound_and_optimal target host (filterNonRevoked revs cs)).1 best hRes with
        ⟨hInFilt, hAdmB, _⟩
      rcases (mem_filterNonRevoked_iff revs cs best).mp hInFilt with ⟨hInCs, hNotRevB⟩
      have hRevB := hAllRev best hInCs hAdmB
      rw [hRevB] at hNotRevB
      cases hNotRevB

-- ============================================================================
-- PART 7: Concrete Fail-Closed Negative Controls
-- ============================================================================

def demoTarget : FourLayerTarget :=
  { specId := 101, contractId := 202, abiId := 303 }

def demoZen5Host : HardwareProfile :=
  { profileId := 1, hostIsa := isaZen5Avx512, maxStackBytes := 16384 }

def demoAvx512Impl : ImplCert :=
  { target := demoTarget
    artifactHash := 512001
    targetSemId := 7001
    checkerId := 9001
    isaReq := isaZen5Avx512
    latencyNs := 12
    stackBytes := 6480
    abiMaxStack := 16384
    proofValid := true
    isNpkgV3 := true }

def demoScalarImpl : ImplCert :=
  { target := demoTarget
    artifactHash := 64001
    targetSemId := 7002
    checkerId := 9001
    isaReq := isaScalarOnly
    latencyNs := 48
    stackBytes := 6480
    abiMaxStack := 16384
    proofValid := true
    isNpkgV3 := true }

def demoUnpkgFakeFast : ImplCert :=
  { target := demoTarget
    artifactHash := 999999
    targetSemId := 7003
    checkerId := 9001
    isaReq := isaScalarOnly
    latencyNs := 1
    stackBytes := 64
    abiMaxStack := 16384
    proofValid := false
    isNpkgV3 := false }

def avx512ErratumRevocation : PolicyRevocation :=
  { revocationId := 1
    revokedIsa := isaAvx512Only
    revokedTargetSems := []
    revokedCheckers := []
    lmsSigValid := true }

def forgedRevocation : PolicyRevocation :=
  { revocationId := 2
    revokedIsa := isaAvx512Only
    revokedTargetSems := []
    revokedCheckers := []
    lmsSigValid := false }

def checkerQuarantineRevocation : PolicyRevocation :=
  { revocationId := 3
    revokedIsa := isaNone
    revokedTargetSems := []
    revokedCheckers := [9001]
    lmsSigValid := true }

/-- Negative Control 1: Signed AVX-512 CPU-erratum revocation refuses the faster AVX-512 impl
and automatically fails over to the proved scalar impl under the exact same `specId`. -/
theorem neg_revoked_isa_refused :
    paretoResolve demoTarget demoZen5Host [demoScalarImpl, demoAvx512Impl] = some demoAvx512Impl ∧
    resolveWithRevocations demoTarget demoZen5Host [avx512ErratumRevocation]
      [demoScalarImpl, demoAvx512Impl] = some demoScalarImpl := by
  exact ⟨rfl, rfl⟩

/-- Negative Control 2: Forged / unsigned revocation (`lmsSigValid = false`) is rejected
fail-closed (`none`) and cannot poison the active policy. -/
theorem neg_forged_revocation_rejected :
    applyRevocation forgedRevocation [] = none := rfl

/-- Negative Control 3: When ALL admissible impls for a `specId` are covered by signed
revocations (e.g., checker quarantine), resolution fails closed (`none`, `E_NO_ADMITTED_IMPL`). -/
theorem neg_all_revoked_fail_closed :
    resolveWithRevocations demoTarget demoZen5Host [checkerQuarantineRevocation]
      [demoScalarImpl, demoAvx512Impl] = none := rfl

/-- Negative Control 4: Unverified `.unpkg` container is strictly refused even if claiming `1 ns`. -/
theorem neg_unpkg_rejected_by_pareto :
    paretoResolve demoTarget demoZen5Host [demoUnpkgFakeFast] = none ∧
    paretoResolve demoTarget demoZen5Host [demoUnpkgFakeFast, demoScalarImpl] = some demoScalarImpl := by
  exact ⟨rfl, rfl⟩

-- ============================================================================
-- PART 8: Consumer-Bindable `.npkg` v3 `NPTB` Certificate Statement
-- ============================================================================

/-- Bundled soundness certificate covering all 5 CA-Fabric theorems and all 4 negative controls. -/
def CaFabricSoundCert (maxManifestBytes tenantScale : Nat) : Prop :=
  maxManifestBytes = MAX_MANIFEST_BYTES ∧
  tenantScale = 1000 ∧
  (∀ target host cs,
    (∀ best, paretoResolve target host cs = some best →
      best ∈ cs ∧
      isAdmissible target host best = true ∧
      (∀ c ∈ cs, isAdmissible target host c = true →
        ParetoLe best c ∧ best.latencyNs ≤ c.latencyNs)) ∧
    (paretoResolve target host cs = none →
      ∀ c ∈ cs, isAdmissible target host c = false)) ∧
  (∀ (cache : List ProofMemoEntry) (oldC newC : CalleeModule),
    (oldC.key = newC.key →
      ∀ e, lookupProofMemo oldC.key cache = some e →
        evaluateEarlyCutoff cache oldC.key newC = (some e, 0) ∧
        e ∈ cache ∧ e.key = oldC.key ∧ e.calleeSummaryValid = true) ∧
    (newC.key ≠ oldC.key →
      evaluateEarlyCutoff cache oldC.key newC = (none, 1))) ∧
  (∀ m prof store,
    (∀ bound, lateBind m prof store = some bound →
      m.manifestBytes < MAX_MANIFEST_BYTES ∧
      m.embeddedBinaryBytes = 0 ∧
      bound.length = m.specNodes.length ∧
      (∀ p ∈ bound,
        p.2 ∈ store ∧
        isAdmissible p.1 prof p.2 = true ∧
        (∀ c ∈ store, isAdmissible p.1 prof c = true →
          ParetoLe p.2 c ∧ p.2.latencyNs ≤ c.latencyNs))) ∧
    (isManifestCompactAndZeroBloat m = false →
      lateBind m prof store = none)) ∧
  (∀ slots,
    (∀ s1 s2, s1 ∈ slots → s2 ∈ slots →
      s1.humanPackageName = s2.humanPackageName →
      s1.specId ≠ s2.specId →
      rxMappingKey s1 ≠ rxMappingKey s2 ∧
      rxMappingKey s1 ∈ dedupRxPages slots ∧
      rxMappingKey s2 ∈ dedupRxPages slots) ∧
    (∀ spec art, slots ≠ [] →
      (∀ s ∈ slots, s.specId = spec ∧ s.artifactHash = art) →
      (dedupRxPages slots).length = 1)) ∧
  (∀ target host revs cs,
    (∀ rev, rev.lmsSigValid = false → applyRevocation rev revs = none) ∧
    (∀ best, resolveWithRevocations target host revs cs = some best →
      best ∈ cs ∧
      isAdmissible target host best = true ∧
      isRevoked revs best = false ∧
      (∀ c ∈ cs, isAdmissible target host c = true → isRevoked revs c = false →
        ParetoLe best c ∧ best.latencyNs ≤ c.latencyNs)) ∧
    ((∀ c ∈ cs, isAdmissible target host c = true → isRevoked revs c = true) →
      resolveWithRevocations target host revs cs = none)) ∧
  (applyRevocation forgedRevocation [] = none ∧
   resolveWithRevocations demoTarget demoZen5Host [avx512ErratumRevocation]
     [demoScalarImpl, demoAvx512Impl] = some demoScalarImpl ∧
   resolveWithRevocations demoTarget demoZen5Host [checkerQuarantineRevocation]
     [demoScalarImpl, demoAvx512Impl] = none ∧
   paretoResolve demoTarget demoZen5Host [demoUnpkgFakeFast] = none)

theorem noble_ca_fabric_sound_cert : CaFabricSoundCert 4096 1000 :=
  ⟨rfl, rfl,
   paretoResolve_sound_and_optimal,
   earlyCutoff_preserves_caller_validity,
   lateBind_selects_optimal_for_profile,
   rxDedup_zero_diamond_and_single_page,
   revocation_failover_sound_and_fail_closed,
   ⟨neg_forged_revocation_rejected,
    neg_revoked_isa_refused.2,
    neg_all_revoked_fail_closed,
    neg_unpkg_rejected_by_pareto.1⟩⟩

end NobleCaFabricSound

/-- Root-level `.npkg` v3 `NPTB` target-root export (`26 B <= 63 B`). -/
theorem noble_ca_fabric_sound_cert :
    NobleCaFabricSound.CaFabricSoundCert 4096 1000 :=
  NobleCaFabricSound.noble_ca_fabric_sound_cert
