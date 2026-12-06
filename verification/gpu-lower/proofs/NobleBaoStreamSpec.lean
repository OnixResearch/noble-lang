/-
  NobleBaoStreamSpec.lean — Phase 3B Track 5 (Roadmap Gap 6)
  Independent Pure Lean 4.35 Merkle-Inclusion Soundness Specification for
  `kernels/os/os_bao_stream.nssa` (`os_bao_stream_exec`).

  Zero `sorryAx`, zero `bv_decide`, axioms strictly subset of
  `["Classical.choice", "Quot.sound", "propext"]`.
  Verified under `nanoda_bin` (8 MiB stack) and `leanchecker-paranoid --fresh`.
-/

namespace NobleBaoStreamSpec

/-- 128-bit chaining value `(cv_lo, cv_hi)` matching `os_bao_stream.nssa`. -/
abbrev CV := UInt64 × UInt64

/-- 4-word chunk payload `(w0, w1, w2, w3)` matching `os_bao_stream.nssa`. -/
abbrev Payload := UInt64 × UInt64 × UInt64 × UInt64

/-- Domain-separated Merkle compression interface `(compressLeaf, compressParent)`. -/
structure BaoHash where
  compressLeaf : Nat → Payload → CV
  compressParent : CV → CV → Bool → CV

/-- Explicit collision-resistance (injectivity) hypothesis on `(compressLeaf, compressParent)`. -/
structure CollisionResistant (H : BaoHash) : Prop where
  leafInj : ∀ i₁ p₁ i₂ p₂,
    H.compressLeaf i₁ p₁ = H.compressLeaf i₂ p₂ → i₁ = i₂ ∧ p₁ = p₂
  parentInj : ∀ l₁ r₁ b₁ l₂ r₂ b₂,
    H.compressParent l₁ r₁ b₁ = H.compressParent l₂ r₂ b₂ → l₁ = l₂ ∧ r₁ = r₂ ∧ b₁ = b₂

/-- Fold a bottom-up Merkle authentication path `siblings` from leaf `(idx, cv)` to the root,
    setting `isRoot = true` on the final level (`rest.isEmpty`). -/
def foldMerklePath (H : BaoHash) : Nat → CV → List CV → CV
  | _, cv, [] => cv
  | idx, cv, sib :: rest =>
    let isRight := (idx % 2 == 1)
    let left := if isRight then sib else cv
    let right := if isRight then cv else sib
    let isRoot := rest.isEmpty
    let parent := H.compressParent left right isRoot
    foldMerklePath H (idx / 2) parent rest

/-- Key algebraic lemma: under `CollisionResistant H`, folding the same sibling path to the same
    root uniquely determines the starting leaf chaining value, regardless of `idx₁` vs `idx₂`. -/
theorem foldMerklePath_eq_implies_cv_eq
    (H : BaoHash) (hCR : CollisionResistant H) :
    ∀ (sibs : List CV) (idx₁ idx₂ : Nat) (cv₁ cv₂ : CV),
      foldMerklePath H idx₁ cv₁ sibs = foldMerklePath H idx₂ cv₂ sibs →
      cv₁ = cv₂
  | [], _, _, _, _, hEq => hEq
  | sib :: rest, idx₁, idx₂, cv₁, cv₂, hEq => by
    simp only [foldMerklePath] at hEq
    have hParentEq := foldMerklePath_eq_implies_cv_eq H hCR rest (idx₁ / 2) (idx₂ / 2) _ _ hEq
    have ⟨hL, hR, _⟩ := hCR.parentInj _ _ _ _ _ _ hParentEq
    cases h1 : (idx₁ % 2 == 1) <;> cases h2 : (idx₂ % 2 == 1) <;> simp [h1, h2] at hL hR
    · exact hL
    · exact hL.trans hR
    · exact hR.trans hL
    · exact hR

/-- Error codes matching `kernels/os/os_bao_stream.nssa`. -/
def RC_OK : Int := 0
def ERR_BAO_MERKLE_MISMATCH : Int := -40
def ERR_CHUNK_OOB : Int := -41
def ERR_STREAM_ABORTED : Int := -42
def ERR_DUPLICATE_CHUNK : Int := -43
def ERR_BAD_ARGS : Int := -44

/-- Stream verifier state matching `%st` in `kernels/os/os_bao_stream.nssa`. -/
structure BaoStreamState where
  rootCV : CV
  totalChunks : Nat
  treeDepth : Nat
  chunksVerified : Nat
  rejectedCount : Nat
  streamAborted : Bool
  verifiedBitmap : Nat → Bool

/-- State invariant: `chunksVerified ≤ totalChunks`, `totalChunks` is in `1..=256`,
    `treeDepth` is in `1..=8`, and `chunksVerified` equals the number of set bits
    in `verifiedBitmap` over `0..totalChunks`. -/
def countVerified (bm : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countVerified bm n + (if bm n then 1 else 0)

theorem countVerified_le (bm : Nat → Bool) : ∀ n, countVerified bm n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    simp only [countVerified]
    have ih := countVerified_le bm n
    cases bm n <;> simp <;> omega

theorem countVerified_zero (n : Nat) : countVerified (fun _ => false) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [countVerified, ih]

theorem countVerified_set_fresh (bm : Nat → Bool) (idx : Nat) :
    ∀ n, idx < n → bm idx = false →
      countVerified (fun i => if i == idx then true else bm i) n = countVerified bm n + 1
  | 0, hLt, _ => absurd hLt (Nat.not_lt_zero _)
  | n + 1, hLt, hFresh => by
    simp only [countVerified]
    by_cases hEq : n = idx
    · subst hEq
      have hRest : countVerified (fun i => if i == n then true else bm i) n = countVerified bm n := by
        clear hLt hFresh
        suffices ∀ m, m ≤ n → countVerified (fun i => if i == n then true else bm i) m = countVerified bm m from
          this n (Nat.le_refl n)
        intro m hLe
        induction m with
        | zero => rfl
        | succ k ih =>
          have hNe : (k == n) = false := beq_false_of_ne (by omega)
          simp only [countVerified, hNe, Bool.false_eq_true, ↓reduceIte, ih (by omega)]
      simp only [beq_self_eq_true, ↓reduceIte, hFresh, Bool.false_eq_true, hRest, Nat.add_zero]
    · have hLt' : idx < n := by omega
      have hNe : (n == idx) = false := beq_false_of_ne hEq
      have ih := countVerified_set_fresh bm idx n hLt' hFresh
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, ih]
      cases bm n <;> simp <;> omega

structure BaoStreamInv (st : BaoStreamState) : Prop where
  totalPos : 1 ≤ st.totalChunks
  totalBound : st.totalChunks ≤ 256
  depthPos : 1 ≤ st.treeDepth
  depthBound : st.treeDepth ≤ 8
  countExact : st.chunksVerified = countVerified st.verifiedBitmap st.totalChunks
  verifiedLeTotal : st.chunksVerified ≤ st.totalChunks

/-- Operations matching `OP_INIT_STREAM (0)`, `OP_VERIFY_CHUNK (1)`, `OP_QUERY_STATUS (2)`. -/
inductive BaoOp where
  | initStream (rootCV : CV) (totalChunks : Nat) (treeDepth : Nat)
  | verifyChunk (chunkIdx : Nat) (payload : Payload) (siblings : List CV)
  | queryStatus

/-- Step transition function matching `os_bao_stream_exec`. -/
def baoStep (H : BaoHash) (st : BaoStreamState) (op : BaoOp) : BaoStreamState × Int :=
  match op with
  | .initStream rootCV totalChunks treeDepth =>
    if 1 ≤ totalChunks ∧ totalChunks ≤ 256 ∧ 1 ≤ treeDepth ∧ treeDepth ≤ 8 then
      ({ rootCV := rootCV
       , totalChunks := totalChunks
       , treeDepth := treeDepth
       , chunksVerified := 0
       , rejectedCount := 0
       , streamAborted := false
       , verifiedBitmap := fun _ => false }, RC_OK)
    else
      (st, ERR_BAD_ARGS)
  | .verifyChunk chunkIdx payload siblings =>
    if st.streamAborted then
      (st, ERR_STREAM_ABORTED)
    else if ¬ (chunkIdx < st.totalChunks) then
      (st, ERR_CHUNK_OOB)
    else if st.verifiedBitmap chunkIdx then
      (st, ERR_DUPLICATE_CHUNK)
    else
      let leafCV := H.compressLeaf chunkIdx payload
      let computedRoot := foldMerklePath H chunkIdx leafCV siblings
      if computedRoot == st.rootCV then
        ({ st with
           chunksVerified := st.chunksVerified + 1
           verifiedBitmap := fun i => if i == chunkIdx then true else st.verifiedBitmap i }, RC_OK)
      else
        ({ st with
           rejectedCount := st.rejectedCount + 1
           streamAborted := true }, ERR_BAO_MERKLE_MISMATCH)
  | .queryStatus =>
    (st, Int.ofNat st.chunksVerified)

/-- Execute a finite trace of operations. -/
def baoExecTrace (H : BaoHash) : BaoStreamState → List BaoOp → BaoStreamState
  | st, [] => st
  | st, op :: rest => baoExecTrace H (baoStep H st op).1 rest

/-- Theorem 1: `OP_INIT_STREAM` with valid parameters produces a state satisfying `BaoStreamInv`
    with `chunksVerified = 0` and `streamAborted = false`. -/
theorem bao_init_satisfies_inv
    (H : BaoHash) (st0 : BaoStreamState) (rootCV : CV) (totalChunks treeDepth : Nat)
    (hTotLo : 1 ≤ totalChunks) (hTotHi : totalChunks ≤ 256)
    (hDepLo : 1 ≤ treeDepth) (hDepHi : treeDepth ≤ 8) :
    let res := baoStep H st0 (.initStream rootCV totalChunks treeDepth)
    res.2 = RC_OK ∧
    res.1.chunksVerified = 0 ∧
    res.1.streamAborted = false ∧
    BaoStreamInv res.1 := by
  have hCond : 1 ≤ totalChunks ∧ totalChunks ≤ 256 ∧ 1 ≤ treeDepth ∧ treeDepth ≤ 8 :=
    ⟨hTotLo, hTotHi, hDepLo, hDepHi⟩
  simp only [baoStep, hCond]
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact {
    totalPos := hTotLo
    totalBound := hTotHi
    depthPos := hDepLo
    depthBound := hDepHi
    countExact := (countVerified_zero totalChunks).symm
    verifiedLeTotal := Nat.zero_le totalChunks
  }

/-- Theorem 2: Any unverified, in-range chunk on a non-aborted stream with a valid Merkle path
    against `st.rootCV` is accepted (`RC_OK`) and increments `chunksVerified` by 1. -/
theorem bao_valid_path_accepts_and_advances
    (H : BaoHash) (st : BaoStreamState)
    (chunkIdx : Nat) (payload : Payload) (siblings : List CV)
    (hNotAborted : st.streamAborted = false)
    (hInRange : chunkIdx < st.totalChunks)
    (hFresh : st.verifiedBitmap chunkIdx = false)
    (hValidPath : foldMerklePath H chunkIdx (H.compressLeaf chunkIdx payload) siblings = st.rootCV) :
    let res := baoStep H st (.verifyChunk chunkIdx payload siblings)
    res.2 = RC_OK ∧
    res.1.chunksVerified = st.chunksVerified + 1 ∧
    res.1.streamAborted = false ∧
    res.1.verifiedBitmap chunkIdx = true := by
  simp only [baoStep, hNotAborted, Bool.false_eq_true, ↓reduceIte, hInRange, not_true_eq_false,
    hFresh, hValidPath, beq_self_eq_true, and_self]

/-- Theorem 3: Under explicit collision-resistance of `(compressLeaf, compressParent)`,
    ANY payload or chunk-index tamper `(chunkIdx', payload') ≠ (origIdx, origPayload)`
    against an authentic Merkle path is REJECTED with `ERR_BAO_MERKLE_MISMATCH` (`-40`),
    sets `streamAborted = true`, and NEVER increments `chunksVerified`. -/
theorem bao_tampered_chunk_fails_closed_under_cr
    (H : BaoHash) (hCR : CollisionResistant H) (st : BaoStreamState)
    (origIdx chunkIdx' : Nat) (origPayload payload' : Payload) (siblings : List CV)
    (hNotAborted : st.streamAborted = false)
    (hInRange : chunkIdx' < st.totalChunks)
    (hFresh : st.verifiedBitmap chunkIdx' = false)
    (hAuthenticRoot : st.rootCV = foldMerklePath H origIdx (H.compressLeaf origIdx origPayload) siblings)
    (hTampered : chunkIdx' ≠ origIdx ∨ payload' ≠ origPayload) :
    let res := baoStep H st (.verifyChunk chunkIdx' payload' siblings)
    res.2 = ERR_BAO_MERKLE_MISMATCH ∧
    res.1.streamAborted = true ∧
    res.1.chunksVerified = st.chunksVerified ∧
    res.1.rejectedCount = st.rejectedCount + 1 := by
  have hNeRoot : foldMerklePath H chunkIdx' (H.compressLeaf chunkIdx' payload') siblings ≠ st.rootCV := by
    intro hEq
    rw [hAuthenticRoot] at hEq
    have hLeafEq := foldMerklePath_eq_implies_cv_eq H hCR siblings chunkIdx' origIdx _ _ hEq
    have ⟨hIdxEq, hPayEq⟩ := hCR.leafInj chunkIdx' payload' origIdx origPayload hLeafEq
    cases hTampered with
    | inl hNeIdx => exact hNeIdx hIdxEq
    | inr hNePay => exact hNePay hPayEq
  have hBeqFalse : (foldMerklePath H chunkIdx' (H.compressLeaf chunkIdx' payload') siblings == st.rootCV) = false :=
    beq_false_of_ne hNeRoot
  simp only [baoStep, hNotAborted, Bool.false_eq_true, ↓reduceIte, hInRange, not_true_eq_false,
    hFresh, hBeqFalse, and_self]

/-- Theorem 4: Once `streamAborted = true`, EVERY subsequent `OP_VERIFY_CHUNK` fails closed
    with `ERR_STREAM_ABORTED` (`-42`) without mutating `chunksVerified` or any state field. -/
theorem bao_aborted_stream_rejects_all_subsequent_chunks
    (H : BaoHash) (st : BaoStreamState)
    (chunkIdx : Nat) (payload : Payload) (siblings : List CV)
    (hAborted : st.streamAborted = true) :
    let res := baoStep H st (.verifyChunk chunkIdx payload siblings)
    res.2 = ERR_STREAM_ABORTED ∧
    res.1 = st ∧
    res.1.chunksVerified = st.chunksVerified := by
  simp only [baoStep, hAborted, ↓reduceIte, and_self]

/-- Single-step invariant preservation helper. -/
theorem bao_step_preserves_inv
    (H : BaoHash) (st : BaoStreamState) (op : BaoOp) (hInv : BaoStreamInv st) :
    BaoStreamInv (baoStep H st op).1 := by
  cases op with
  | initStream rootCV totalChunks treeDepth =>
    simp only [baoStep]
    by_cases hCond : 1 ≤ totalChunks ∧ totalChunks ≤ 256 ∧ 1 ≤ treeDepth ∧ treeDepth ≤ 8
    · simp only [hCond]
      exact {
        totalPos := hCond.1
        totalBound := hCond.2.1
        depthPos := hCond.2.2.1
        depthBound := hCond.2.2.2
        countExact := (countVerified_zero totalChunks).symm
        verifiedLeTotal := Nat.zero_le totalChunks
      }
    · simp only [hCond, ↓reduceIte]
      exact hInv
  | verifyChunk chunkIdx payload siblings =>
    simp only [baoStep]
    by_cases hAbt : st.streamAborted = true
    · simp [hAbt, hInv]
    · by_cases hLt : chunkIdx < st.totalChunks
      · by_cases hSeen : st.verifiedBitmap chunkIdx = true
        · simp [hAbt, hLt, hSeen, hInv]
        · have hFresh : st.verifiedBitmap chunkIdx = false := Bool.eq_false_iff.mpr hSeen
          by_cases hMatch : (foldMerklePath H chunkIdx (H.compressLeaf chunkIdx payload) siblings == st.rootCV) = true
          · simp only [hAbt, ↓reduceIte, hLt, not_true_eq_false, hSeen, hMatch]
            have hCount := countVerified_set_fresh st.verifiedBitmap chunkIdx st.totalChunks hLt hFresh
            have hNewCount : st.chunksVerified + 1 =
                countVerified (fun i => if i == chunkIdx then true else st.verifiedBitmap i) st.totalChunks := by
              rw [hInv.countExact, hCount]
            exact {
              totalPos := hInv.totalPos
              totalBound := hInv.totalBound
              depthPos := hInv.depthPos
              depthBound := hInv.depthBound
              countExact := hNewCount
              verifiedLeTotal := by
                rw [hNewCount]
                exact countVerified_le _ st.totalChunks
            }
          · simp [hAbt, hLt, hSeen, hMatch]
            exact {
              totalPos := hInv.totalPos
              totalBound := hInv.totalBound
              depthPos := hInv.depthPos
              depthBound := hInv.depthBound
              countExact := hInv.countExact
              verifiedLeTotal := hInv.verifiedLeTotal
            }
      · simp [hAbt, hLt, hInv]
  | queryStatus =>
    exact hInv

/-- Theorem 5: Arbitrary finite operation traces preserve `BaoStreamInv`
    (in particular `chunksVerified ≤ totalChunks`). -/
theorem bao_trace_preserves_inv
    (H : BaoHash) (st : BaoStreamState) (trace : List BaoOp) (hInv : BaoStreamInv st) :
    BaoStreamInv (baoExecTrace H st trace) := by
  induction trace generalizing st with
  | nil => exact hInv
  | cons op rest ih =>
    exact ih (baoStep H st op).1 (bao_step_preserves_inv H st op hInv)

end NobleBaoStreamSpec
