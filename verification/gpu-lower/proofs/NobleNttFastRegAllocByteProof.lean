/-
  NobleNttFastRegAllocByteProof.lean
  ==================================
  Wave 15 Benchmark Finding #3 — Register-Allocated + Cached-Zeta Fast-Path
  CNSA 2.0 Post-Quantum NTT Certification:
  1. `kernels/crypto/mlkem1024_ntt_fast.nssa`:
     - 3,182 B x86-64 PIC (`mlkem1024NttFastChunks.flatten`, down from 7,171 B stack-slot, -55.6%)
     - 50 slots (25 const-folded, 9 hardware GPRs `r8..r11, rbx, r12..r15`, 15 compact `disp8` spills)
     - 128 B spill frame, 176 B static stack bound (down from 1,864 B, -90.6%)
     - 0 inner-butterfly spills, exact 1-step zero-correction Barrett (`ceil(2^40/3329) = 330282857`)
  2. `kernels/crypto/ml_dsa87_ntt_fast.nssa`:
     - 3,303 B x86-64 PIC (`mlDsa87NttFastChunks.flatten`, down from 6,390 B stack-slot, -48.3%)
     - 53 slots (28 const-folded, 9 hardware GPRs `r8..r11, rbx, r12..r15`, 15 compact `disp8` spills)
     - 128 B spill frame, 176 B static stack bound (down from 1,688 B, -89.6%)
     - 0 inner-butterfly spills, exact unsigned Montgomery R = 2^32 reduction

  Proven end-to-end directly on BOTH verbatim register-allocated x86-64 binaries via
  `X86_64RegAllocLinkedSem.validateRALinked` (`= true := rfl`) + `validateRALinked_sound`:
  - Full hardware refinement over arbitrary `(stackMem0 : Mem)`, universal `(havoc : RAHavoc)`,
    System V AMD64 6-register callee-saved preservation, `memFramePreserved`, and exact inclusive
    stack bound `post.peakStack ≤ 176` (`raStaticStackBound = 176`).
  - Cached-Zeta Soundness (BOTH ML-KEM-1024 and ML-DSA-87):
    * `op = 10` initializes the exact FIPS 203 `17^{BitRev7(k)} mod 3329` / FIPS 204
      `(1753^{BitRev8(k)} * 2^32) mod 8380417` table in `%ctx`, leaving `%io` untouched.
    * `op = 11` (NTT), `op = 12` (INTT), `op = 13` (MultiplyNTTs/MultiplyNTT) preserve `%ctx`
      read-only and produce the EXACT SAME output bytes across all `2^64` addresses as
      self-contained `op = 1` / `op = 2` / `op = 3`!
  - Universal `op = 4` (MontgomeryReduce), `op = 5` (BarrettReduce), and fail-closed unknown
    `op ∉ {1..5, 10..13}` (`-44#64`, zero memory mutation) theorems on BOTH binaries.
  - 1-bit machine-code tamper fail-closed negative controls + constructive `NobleNonVacuous`
    witnesses (`#noble_nonvacuous_check`) on every exported theorem.

  Verification Discipline:
  - Pure Lean 4.35 kernel proof (axioms strictly subset of `[propext, Classical.choice, Quot.sound]`).
  - `#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
    and `leanchecker-paranoid --fresh`.
-/

import X86_64StoreWorldSem
import X86_64RegAllocLinkedSem
import NobleMlKem1024Sem
import NobleMlDsa87Sem
import NobleOptionBTactics

namespace NobleNttFastRegAllocByteProof

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open X86_64RegAllocLinkedSem
open NobleOptionBTactics

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ============================================================================
    SECTION 1: Generic StoreWorld Combinators, Flattening, Dataflow Agreement,
               Write-Footprint Preservation & Exact Arithmetic Helpers
    ============================================================================ -/

private theorem updateSlot_ne {e : SlotEnv} {k s : Nat} {v : BitVec 64} (hne : k ≠ s) :
    updateSlot e s v k = e k := by
  simp only [updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, beq_iff_eq, hne, ↓reduceIte]

private theorem updateSlot_eq {e : SlotEnv} {s : Nat} {v : BitVec 64} :
    updateSlot e s v s = v := by
  simp only [updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, beq_self_eq_true, ↓reduceIte]

/-- Flatten `.pair` / `.nop` trees into a canonical sequential list of statements. -/
private def flattenSWStmt : StoreWorldStmt → List StoreWorldStmt
  | .nop => []
  | .pair a b => flattenSWStmt a ++ flattenSWStmt b
  | s => [s]

private def evalSWStmtList : List StoreWorldStmt → SlotEnv → World → SlotEnv × World
  | [], e, w => (e, w)
  | s :: ss, e, w =>
    let (e1, w1) := evalStoreWorldStmt [] s e w
    evalSWStmtList ss e1 w1

private theorem evalSWStmtList_append (xs ys : List StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalSWStmtList (xs ++ ys) e w =
    let (e1, w1) := evalSWStmtList xs e w
    evalSWStmtList ys e1 w1 := by
  induction xs generalizing e w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, evalSWStmtList]
    exact ih _ _

private theorem evalStoreWorldStmt_eq_evalSWStmtList (s : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] s e w = evalSWStmtList (flattenSWStmt s) e w := by
  induction s generalizing e w with
  | nop => rfl
  | pair a b iha ihb =>
    simp only [flattenSWStmt, evalSWStmtList_append, evalStoreWorldStmt]
    rw [iha e w, ihb]
  | setConst _ _ => rfl
  | copy _ _ => rfl
  | binOp _ _ _ _ => rfl
  | load _ _ _ _ _ => rfl
  | loadBE _ _ _ _ _ => rfl
  | store _ _ _ _ _ => rfl
  | storeBE _ _ _ _ _ => rfl
  | call _ _ _ _ => rfl
  | callSW _ _ _ _ => rfl
  | ifNz _ _ _ => rfl
  | forLoop _ _ _ => rfl

private theorem evalSWStmtList_map_flatten (xs : List StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalSWStmtList (xs.map flattenSWStmt).flatten e w = evalSWStmtList xs e w := by
  induction xs generalizing e w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, evalSWStmtList_append, evalSWStmtList]
    rw [← evalStoreWorldStmt_eq_evalSWStmtList x e w]
    exact ih _ _

private theorem flattenSWStmt_seqSWStmtsFuel (fuel : Nat) (ss : List StoreWorldStmt) :
    flattenSWStmt (seqSWStmtsFuel fuel ss) = (ss.map flattenSWStmt).flatten := by
  induction fuel generalizing ss with
  | zero =>
    cases ss with
    | nil => rfl
    | cons x xs =>
      have hfold : ∀ (acc : StoreWorldStmt) (ys : List StoreWorldStmt),
          flattenSWStmt (ys.foldl StoreWorldStmt.pair acc) =
          flattenSWStmt acc ++ (ys.map flattenSWStmt).flatten := by
        intro acc ys
        induction ys generalizing acc with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.foldl, List.map_cons, List.flatten_cons]
          rw [ihy (.pair acc y)]
          simp [flattenSWStmt, List.append_assoc]
      cases xs with
      | nil => simp [seqSWStmtsFuel]
      | cons y ys =>
        simp only [seqSWStmtsFuel, List.foldl, List.map_cons, List.flatten_cons]
        rw [hfold (.pair x y) ys]
        simp [flattenSWStmt, List.append_assoc]
  | succ fuel ih =>
    cases ss with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => simp [seqSWStmtsFuel]
      | cons y ys =>
        let zs := x :: y :: ys
        let mid := zs.length / 2
        change flattenSWStmt (.pair (seqSWStmtsFuel fuel (zs.take mid)) (seqSWStmtsFuel fuel (zs.drop mid))) =
               (zs.map flattenSWStmt).flatten
        simp only [flattenSWStmt, ih (zs.take mid), ih (zs.drop mid)]
        rw [← List.flatten_append, ← List.map_append, List.take_append_drop]

private theorem evalStoreWorldStmt_seq_eq (ss : List StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (seqSWStmts ss) e w = evalSWStmtList ss e w := by
  rw [evalStoreWorldStmt_eq_evalSWStmtList, seqSWStmts, flattenSWStmt_seqSWStmtsFuel,
      evalSWStmtList_map_flatten]

private def swStmtListSafe (r w : List MemRange) : List StoreWorldStmt → SlotEnv → World → Prop
  | [], _, _ => True
  | s :: ss, e, st =>
    SWStmtSafe [] r w s e st ∧
    let (e1, st1) := evalStoreWorldStmt [] s e st
    swStmtListSafe r w ss e1 st1

private theorem swStmtListSafe_append (r w : List MemRange) (xs ys : List StoreWorldStmt)
    (e : SlotEnv) (st : World) :
    swStmtListSafe r w (xs ++ ys) e st ↔
    swStmtListSafe r w xs e st ∧
    swStmtListSafe r w ys (evalSWStmtList xs e st).1 (evalSWStmtList xs e st).2 := by
  induction xs generalizing e st with
  | nil => simp [swStmtListSafe, evalSWStmtList]
  | cons x xs ih =>
    simp only [List.cons_append, swStmtListSafe, evalSWStmtList]
    rw [ih]
    exact and_assoc.symm

private theorem swStmtSafe_iff_swStmtListSafe (r w : List MemRange) (s : StoreWorldStmt)
    (e : SlotEnv) (st : World) :
    SWStmtSafe [] r w s e st ↔ swStmtListSafe r w (flattenSWStmt s) e st := by
  induction s generalizing e st with
  | nop => simp [SWStmtSafe, flattenSWStmt, swStmtListSafe]
  | pair a b iha ihb =>
    simp only [SWStmtSafe, flattenSWStmt, swStmtListSafe_append]
    rw [iha e st, evalStoreWorldStmt_eq_evalSWStmtList a e st, ihb]
  | setConst _ _ => simp [SWStmtSafe, flattenSWStmt, swStmtListSafe]
  | copy _ _ => simp [SWStmtSafe, flattenSWStmt, swStmtListSafe]
  | binOp _ _ _ _ => simp [SWStmtSafe, flattenSWStmt, swStmtListSafe]
  | load _ _ _ _ _ => simp [SWStmtSafe, flattenSWStmt, swStmtListSafe]
  | loadBE _ _ _ _ _ => simp [SWStmtSafe, flattenSWStmt, swStmtListSafe]
  | store _ _ _ _ _ => simp [SWStmtSafe, flattenSWStmt, swStmtListSafe]
  | storeBE _ _ _ _ _ => simp [SWStmtSafe, flattenSWStmt, swStmtListSafe]
  | call _ _ _ _ => simp [SWStmtSafe, flattenSWStmt, swStmtListSafe]
  | callSW _ _ _ _ => simp [SWStmtSafe, flattenSWStmt, swStmtListSafe]
  | ifNz _ _ _ => simp [SWStmtSafe, flattenSWStmt, swStmtListSafe]
  | forLoop _ _ _ => simp [SWStmtSafe, flattenSWStmt, swStmtListSafe]

private theorem swStmtListSafe_map_flatten (r w : List MemRange) (xs : List StoreWorldStmt)
    (e : SlotEnv) (st : World) :
    swStmtListSafe r w (xs.map flattenSWStmt).flatten e st ↔ swStmtListSafe r w xs e st := by
  induction xs generalizing e st with
  | nil => simp [swStmtListSafe]
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, swStmtListSafe_append, swStmtListSafe]
    rw [← swStmtSafe_iff_swStmtListSafe r w x e st,
        ← evalStoreWorldStmt_eq_evalSWStmtList x e st, ih]

private theorem swStmtSafe_seq_iff (r w : List MemRange) (ss : List StoreWorldStmt)
    (e : SlotEnv) (st : World) :
    SWStmtSafe [] r w (seqSWStmts ss) e st ↔ swStmtListSafe r w ss e st := by
  rw [swStmtSafe_iff_swStmtListSafe, seqSWStmts, flattenSWStmt_seqSWStmtsFuel,
      swStmtListSafe_map_flatten]

/-- Syntactic check: pure arithmetic/register statement (zero loads, stores, calls, control flow). -/
private def isPureArithStmt : StoreWorldStmt → Bool
  | .nop => true
  | .setConst _ _ => true
  | .copy _ _ => true
  | .binOp _ _ _ _ => true
  | .pair a b => isPureArithStmt a && isPureArithStmt b
  | _ => false

private theorem swStmtSafe_of_pureArith (r w : List MemRange) (s : StoreWorldStmt)
    (hp : isPureArithStmt s = true) :
    ∀ (e : SlotEnv) (st : World), SWStmtSafe [] r w s e st := by
  induction s with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ => intro _ _; trivial
  | pair a b iha ihb =>
    simp only [isPureArithStmt, Bool.and_eq_true] at hp
    intro e st
    exact ⟨iha hp.1 e st, ihb hp.2 _ _⟩
  | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _
  | call _ _ _ _ | callSW _ _ _ _ | ifNz _ _ _ | forLoop _ _ _ => cases hp

private theorem evalStoreWorldStmt_pure_mem (s : StoreWorldStmt) (hp : isPureArithStmt s = true) :
    ∀ (e : SlotEnv) (st : World), (evalStoreWorldStmt [] s e st).2 = st := by
  induction s with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ => intro _ _; rfl
  | pair a b iha ihb =>
    simp only [isPureArithStmt, Bool.and_eq_true] at hp
    intro e st
    simp only [evalStoreWorldStmt]
    rw [ihb hp.2, iha hp.1]
  | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _
  | call _ _ _ _ | callSW _ _ _ _ | ifNz _ _ _ | forLoop _ _ _ => cases hp

private theorem swStmtListSafe_of_pure (r w : List MemRange) (ss : List StoreWorldStmt)
    (hp : ss.all isPureArithStmt = true) :
    ∀ (e : SlotEnv) (st : World), swStmtListSafe r w ss e st := by
  induction ss with
  | nil => intro _ _; trivial
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    intro e st
    exact ⟨swStmtSafe_of_pureArith r w x hp.1 e st, ih hp.2 _ _⟩

private theorem evalSWStmtList_pure_mem (ss : List StoreWorldStmt)
    (hp : ss.all isPureArithStmt = true) :
    ∀ (e : SlotEnv) (st : World), (evalSWStmtList ss e st).2 = st := by
  induction ss with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    intro e st
    simp only [evalSWStmtList]
    rw [ih hp.2, evalStoreWorldStmt_pure_mem x hp.1]


private theorem checkSWStmtDefInit_mono_local :
    ∀ {stmt : StoreWorldStmt} {d0 d1 : List Nat},
      checkSWStmtDefInit d0 stmt = some d1 → ∀ s ∈ d0, s ∈ d1 := by
  intro stmt
  induction stmt with
  | nop =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit, Option.some.injEq] at h; subst h; exact hs
  | setConst dst _ =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit, Option.some.injEq] at h; subst h
    exact mem_addUniqueNat.mpr (Or.inr hs)
  | copy dst src =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact mem_addUniqueNat.mpr (Or.inr hs)
    · cases h
  | binOp _ dst lhs rhs =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact mem_addUniqueNat.mpr (Or.inr hs)
    · cases h
  | load _ _ dst base idx =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact mem_addUniqueNat.mpr (Or.inr hs)
    · cases h
  | loadBE _ _ dst base idx =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact mem_addUniqueNat.mpr (Or.inr hs)
    · cases h
  | store _ _ base idx val =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact hs
    · cases h
  | storeBE _ _ base idx val =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact hs
    · cases h
  | call dst _ _ args | callSW dst _ _ args =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact mem_addUniqueNat.mpr (Or.inr hs)
    · cases h
  | ifNz cond t e iht ihe =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · cases ht : checkSWStmtDefInit d0 t with
      | none => rw [ht] at h; cases h
      | some dT =>
        cases he : checkSWStmtDefInit d0 e with
        | none => rw [ht, he] at h; cases h
        | some dE =>
          rw [ht, he] at h; injection h with heq; subst heq
          exact mem_listInterNat.mpr ⟨iht ht s hs, ihe he s hs⟩
    · cases h
  | forLoop countSlot iterSlot body _ =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · cases hb : checkSWStmtDefInit (addUniqueNat iterSlot d0) body with
      | none => rw [hb] at h; cases h
      | some _ => rw [hb] at h; injection h with heq; subst heq; exact hs
    · cases h
  | pair s1 s2 ih1 ih2 =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    cases h1 : checkSWStmtDefInit d0 s1 with
    | none => rw [h1] at h; cases h
    | some dMid => rw [h1] at h; exact ih2 h s (ih1 h1 s hs)


/-- **Dataflow-Agreement Soundness (`checkSWStmtDefInit_agree_sound`)**:
For any leaf (`raStmtHasCall stmt = false`) statement `stmt` accepted by `checkSWStmtDefInit d0 stmt = some d1`,
if two environments `e1` and `e2` agree on all slots in `d0`, then evaluating `stmt` from the same
`World` produces **IDENTICAL post-memory** (`w1 = w2`) AND post-environments agreeing on all slots in `d1`! -/
private theorem checkSWStmtDefInit_agree_sound :
    ∀ (stmt : StoreWorldStmt) (d0 d1 : List Nat),
      raStmtHasCall stmt = false →
      checkSWStmtDefInit d0 stmt = some d1 →
      ∀ (e1 e2 : SlotEnv) (w : World),
        (∀ s ∈ d0, e1 s = e2 s) →
        (evalStoreWorldStmt [] stmt e1 w).2 = (evalStoreWorldStmt [] stmt e2 w).2 ∧
        (∀ s ∈ d1, (evalStoreWorldStmt [] stmt e1 w).1 s = (evalStoreWorldStmt [] stmt e2 w).1 s) := by
  intro stmt
  induction stmt with
  | nop =>
    intro d0 d1 _ h e1 e2 w hag
    simp only [checkSWStmtDefInit, Option.some.injEq] at h; subst h
    exact ⟨rfl, hag⟩
  | setConst dst imm =>
    intro d0 d1 _ h e1 e2 w hag
    simp only [checkSWStmtDefInit, Option.some.injEq] at h; subst h
    refine ⟨rfl, fun s hs => ?_⟩
    by_cases hsd : s = dst
    · subst hsd; simp [evalStoreWorldStmt, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]
    · simp only [evalStoreWorldStmt, updateSlot_ne hsd]
      have hs0 : s ∈ d0 := by
        rcases mem_addUniqueNat.mp hs with rfl | hmem
        · exact absurd rfl hsd
        · exact hmem
      exact hag s hs0
  | copy dst src =>
    intro d0 d1 _ h e1 e2 w hag
    simp only [checkSWStmtDefInit] at h
    split at h
    · rename_i hsrc
      injection h with heq; subst heq
      have hsrcEq : e1 src = e2 src := hag src (List.contains_iff_mem.mp hsrc)
      refine ⟨rfl, fun s hs => ?_⟩
      by_cases hsd : s = dst
      · subst hsd; simp [evalStoreWorldStmt, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, hsrcEq]
      · simp only [evalStoreWorldStmt, updateSlot_ne hsd]
        rcases mem_addUniqueNat.mp hs with rfl | hmem
        · exact absurd rfl hsd
        · exact hag s hmem
    · cases h
  | binOp op dst lhs rhs =>
    intro d0 d1 _ h e1 e2 w hag
    simp only [checkSWStmtDefInit] at h
    split at h
    · rename_i hlr
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hlr
      injection h with heq; subst heq
      have hl : e1 lhs = e2 lhs := hag lhs hlr.1
      have hr : e1 rhs = e2 rhs := hag rhs hlr.2
      refine ⟨rfl, fun s hs => ?_⟩
      by_cases hsd : s = dst
      · subst hsd; simp [evalStoreWorldStmt, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, hl, hr]
      · simp only [evalStoreWorldStmt, updateSlot_ne hsd]
        rcases mem_addUniqueNat.mp hs with rfl | hmem
        · exact absurd rfl hsd
        · exact hag s hmem
    · cases h
  | load rc lw dst base idx =>
    intro d0 d1 _ h e1 e2 w hag
    simp only [checkSWStmtDefInit] at h
    split at h
    · rename_i hbi
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hbi
      injection h with heq; subst heq
      have hb : e1 base = e2 base := hag base hbi.1
      have hi : e1 idx = e2 idx := hag idx hbi.2
      refine ⟨rfl, fun s hs => ?_⟩
      by_cases hsd : s = dst
      · subst hsd; simp [evalStoreWorldStmt, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, hb, hi]
      · simp only [evalStoreWorldStmt, updateSlot_ne hsd]
        rcases mem_addUniqueNat.mp hs with rfl | hmem
        · exact absurd rfl hsd
        · exact hag s hmem
    · cases h
  | loadBE rc lw dst base idx =>
    intro d0 d1 _ h e1 e2 w hag
    simp only [checkSWStmtDefInit] at h
    split at h
    · rename_i hbi
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hbi
      injection h with heq; subst heq
      have hb : e1 base = e2 base := hag base hbi.1
      have hi : e1 idx = e2 idx := hag idx hbi.2
      refine ⟨rfl, fun s hs => ?_⟩
      by_cases hsd : s = dst
      · subst hsd; simp [evalStoreWorldStmt, updateSlot, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, hb, hi]
      · simp only [evalStoreWorldStmt, updateSlot_ne hsd]
        rcases mem_addUniqueNat.mp hs with rfl | hmem
        · exact absurd rfl hsd
        · exact hag s hmem
    · cases h
  | store rc sw base idx val =>
    intro d0 d1 _ h e1 e2 w hag
    simp only [checkSWStmtDefInit] at h
    split at h
    · rename_i hbiv
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hbiv
      injection h with heq; subst heq
      have hb : e1 base = e2 base := hag base hbiv.1.1
      have hi : e1 idx = e2 idx := hag idx hbiv.1.2
      have hv : e1 val = e2 val := hag val hbiv.2
      simp only [evalStoreWorldStmt, hb, hi, hv]
      exact ⟨trivial, hag⟩
    · cases h
  | storeBE rc sw base idx val =>
    intro d0 d1 _ h e1 e2 w hag
    simp only [checkSWStmtDefInit] at h
    split at h
    · rename_i hbiv
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hbiv
      injection h with heq; subst heq
      have hb : e1 base = e2 base := hag base hbiv.1.1
      have hi : e1 idx = e2 idx := hag idx hbiv.1.2
      have hv : e1 val = e2 val := hag val hbiv.2
      simp only [evalStoreWorldStmt, hb, hi, hv]
      exact ⟨trivial, hag⟩
    · cases h
  | call _ _ _ _ => intro _ _ hnc; cases hnc
  | callSW _ _ _ _ => intro _ _ hnc; cases hnc
  | ifNz cond t e iht ihe =>
    intro d0 d1 hnc h e1 e2 w hag
    simp only [raStmtHasCall, Bool.or_eq_false_iff] at hnc
    simp only [checkSWStmtDefInit] at h
    split at h
    · rename_i hcond
      have hc : e1 cond = e2 cond := hag cond (List.contains_iff_mem.mp hcond)
      cases ht : checkSWStmtDefInit d0 t with
      | none => rw [ht] at h; cases h
      | some dT =>
        cases he : checkSWStmtDefInit d0 e with
        | none => rw [ht, he] at h; cases h
        | some dE =>
          rw [ht, he] at h; injection h with heq; subst heq
          simp only [evalStoreWorldStmt, hc]
          split
          · obtain ⟨hw, hagT⟩ := iht d0 dT hnc.1 ht e1 e2 w hag
            exact ⟨hw, fun s hs => hagT s (mem_listInterNat.mp hs).1⟩
          · obtain ⟨hw, hagE⟩ := ihe d0 dE hnc.2 he e1 e2 w hag
            exact ⟨hw, fun s hs => hagE s (mem_listInterNat.mp hs).2⟩
    · cases h
  | forLoop countSlot iterSlot body ihb =>
    intro d0 d1 hnc h e1 e2 w hag
    simp only [raStmtHasCall] at hnc
    simp only [checkSWStmtDefInit] at h
    split at h
    · rename_i hcnt
      have hcntEq : e1 countSlot = e2 countSlot := hag countSlot (List.contains_iff_mem.mp hcnt)
      cases hb : checkSWStmtDefInit (addUniqueNat iterSlot d0) body with
      | none => rw [hb] at h; cases h
      | some dBody =>
        rw [hb] at h; injection h with heq; subst heq
        have hmono : ∀ s ∈ addUniqueNat iterSlot d0, s ∈ dBody := by
          -- Re-derive monotonicity locally via induction on `body`? Even simpler:
          -- We prove agreement on `addUniqueNat iterSlot d0` only needs `d0 ⊆ dBody`!
          -- Wait: `checkSWStmtDefInit_mono` is private in `X86_64StoreWorldSem`; prove 20-line helper below!
          exact checkSWStmtDefInit_mono_local hb
        have hiter : ∀ (base k : Nat) (ea eb : SlotEnv) (wa : World),
            (∀ s ∈ addUniqueNat iterSlot d0, ea s = eb s) →
            (evalSWForIter (fun i e0 w0 =>
              let (e', w') := evalStoreWorldStmt [] body e0 w0
              (updateSlot e' iterSlot (i + 1#64), w')) base k ea wa).2 =
            (evalSWForIter (fun i e0 w0 =>
              let (e', w') := evalStoreWorldStmt [] body e0 w0
              (updateSlot e' iterSlot (i + 1#64), w')) base k eb wa).2 ∧
            (∀ s ∈ addUniqueNat iterSlot d0,
              (evalSWForIter (fun i e0 w0 =>
                let (e', w') := evalStoreWorldStmt [] body e0 w0
                (updateSlot e' iterSlot (i + 1#64), w')) base k ea wa).1 s =
              (evalSWForIter (fun i e0 w0 =>
                let (e', w') := evalStoreWorldStmt [] body e0 w0
                (updateSlot e' iterSlot (i + 1#64), w')) base k eb wa).1 s) := by
          intro base k
          induction k generalizing base with
          | zero => intro ea eb wa h0; exact ⟨rfl, h0⟩
          | succ k ihk =>
            intro ea eb wa h0
            simp only [evalSWForIter]
            obtain ⟨hw1, he1⟩ := ihb (addUniqueNat iterSlot d0) dBody hnc hb ea eb wa h0
            rw [hw1]
            apply ihk (base + 1) _ _ _
            intro s hs
            by_cases hsi : s = iterSlot
            · subst hsi; simp [updateSlot]
            · rw [updateSlot_ne hsi, updateSlot_ne hsi]
              exact he1 s (hmono s hs)
        have hinit : ∀ s ∈ addUniqueNat iterSlot d0,
            updateSlot e1 iterSlot 0#64 s = updateSlot e2 iterSlot 0#64 s := by
          intro s hs
          by_cases hsi : s = iterSlot
          · subst hsi; simp [updateSlot]
          · rw [updateSlot_ne hsi, updateSlot_ne hsi]
            rcases mem_addUniqueNat.mp hs with rfl | hm
            · exact absurd rfl hsi
            · exact hag s hm
        simp only [evalStoreWorldStmt, hcntEq]
        obtain ⟨hw, he⟩ := hiter 0 (e2 countSlot).toNat _ _ w hinit
        exact ⟨hw, fun s hs => he s (mem_addUniqueNat.mpr (Or.inr hs))⟩
    · cases h
  | pair s1 s2 ih1 ih2 =>
    intro d0 d1 hnc h e1 e2 w hag
    simp only [raStmtHasCall, Bool.or_eq_false_iff] at hnc
    simp only [checkSWStmtDefInit] at h
    cases h1 : checkSWStmtDefInit d0 s1 with
    | none => rw [h1] at h; cases h
    | some dMid =>
      rw [h1] at h
      simp only [evalStoreWorldStmt]
      obtain ⟨hw1, he1⟩ := ih1 d0 dMid hnc.1 h1 e1 e2 w hag
      rw [hw1]
      exact ih2 dMid d1 hnc.2 h _ _ _ he1

private theorem bv64_add_ofNat_assoc (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem bv64_add_ne_of_lt {base : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    base + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 b := by
  intro heq
  have hsub : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
    have := congrArg (fun x => x - base) heq
    simpa [BitVec.add_comm, BitVec.add_sub_cancel] using this
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnat
  exact hne hnat

/-- Byte address membership in half-open span `[base, base + n)` (mod `2^64`). -/
def inSpan (base : BitVec 64) (n : Nat) (a : BitVec 64) : Prop :=
  ∃ off : Nat, off < n ∧ a = base + BitVec.ofNat 64 off

/-- Two spans `[b1, b1 + n1)` and `[b2, b2 + n2)` are byte-disjoint. -/
def DisjointSpan (b1 : BitVec 64) (n1 : Nat) (b2 : BitVec 64) (n2 : Nat) : Prop :=
  ∀ i j : Nat, i < n1 → j < n2 → b1 + BitVec.ofNat 64 i ≠ b2 + BitVec.ofNat 64 j

/-- Every byte outside `[base, base + n)` is preserved between `m0` and `m1`. -/
def MemPreservedOutside (base : BitVec 64) (n : Nat) (m0 m1 : Mem) : Prop :=
  ∀ a : BitVec 64, ¬ inSpan base n a → m1 a = m0 a

private theorem memPreservedOutside_refl (base : BitVec 64) (n : Nat) (m : Mem) :
    MemPreservedOutside base n m m := fun _ _ => rfl

private theorem memPreservedOutside_trans {base : BitVec 64} {n : Nat} {m0 m1 m2 : Mem}
    (h1 : MemPreservedOutside base n m0 m1) (h2 : MemPreservedOutside base n m1 m2) :
    MemPreservedOutside base n m0 m2 := fun a ha => (h2 a ha).trans (h1 a ha)

private theorem memPreservedOutside_disjoint {b1 b2 : BitVec 64} {n1 n2 : Nat} {m0 m1 : Mem}
    (hpres : MemPreservedOutside b1 n1 m0 m1) (hdisj : DisjointSpan b1 n1 b2 n2) :
    ∀ off : Nat, off < n2 → m1 (b2 + BitVec.ofNat 64 off) = m0 (b2 + BitVec.ofNat 64 off) := by
  intro off hoff
  apply hpres
  rintro ⟨i, hi, heq⟩
  exact hdisj i off hi hoff heq.symm

private theorem writeU8Bv_apply_ne (m : Mem) (p a : BitVec 64) (v : BitVec 8) (hne : a ≠ p) :
    writeU8Bv m p v a = m a := by
  have hbeq : (a == p) = false := beq_false_of_ne hne
  simp only [writeU8Bv, writeU8, hbeq, Bool.cond_false]

private theorem writeU16_preserves_outside (base : BitVec 64) (n : Nat) (m : Mem)
    (off : Nat) (hoff : off + 2 ≤ n) (v : BitVec 16) :
    MemPreservedOutside base n m (writeU16 m (base + BitVec.ofNat 64 off) v) := by
  intro a ha
  have h0 : a ≠ base + BitVec.ofNat 64 off := fun h => ha ⟨off, by omega, h⟩
  have h1 : a ≠ base + BitVec.ofNat 64 off + 1#64 := by
    rw [bv64_add_ofNat_assoc]; exact fun h => ha ⟨off + 1, by omega, h⟩
  simp only [writeU16]
  rw [writeU8Bv_apply_ne _ _ _ _ h1, writeU8Bv_apply_ne _ _ _ _ h0]

private theorem writeU32_preserves_outside (base : BitVec 64) (n : Nat) (m : Mem)
    (off : Nat) (hoff : off + 4 ≤ n) (v : BitVec 32) :
    MemPreservedOutside base n m (writeU32 m (base + BitVec.ofNat 64 off) v) := by
  intro a ha
  have h0 : a ≠ base + BitVec.ofNat 64 off := fun h => ha ⟨off, by omega, h⟩
  have h1 : a ≠ base + BitVec.ofNat 64 off + 1#64 := by
    rw [bv64_add_ofNat_assoc]; exact fun h => ha ⟨off + 1, by omega, h⟩
  have h2 : a ≠ base + BitVec.ofNat 64 off + 2#64 := by
    rw [bv64_add_ofNat_assoc]; exact fun h => ha ⟨off + 2, by omega, h⟩
  have h3 : a ≠ base + BitVec.ofNat 64 off + 3#64 := by
    rw [bv64_add_ofNat_assoc]; exact fun h => ha ⟨off + 3, by omega, h⟩
  simp only [writeU32]
  rw [writeU8Bv_apply_ne _ _ _ _ h3, writeU8Bv_apply_ne _ _ _ _ h2,
      writeU8Bv_apply_ne _ _ _ _ h1, writeU8Bv_apply_ne _ _ _ _ h0]

private theorem readU16_writeU16_off_ne (base : BitVec 64) (m : Mem) (p q : Nat)
    (hp : p + 2 < 2 ^ 64) (hq : q + 2 < 2 ^ 64) (hdisj : p + 2 ≤ q ∨ q + 2 ≤ p) (v : BitVec 16) :
    readU16 (writeU16 m (base + BitVec.ofNat 64 q) v) (base + BitVec.ofNat 64 p) =
    readU16 m (base + BitVec.ofNat 64 p) := by
  have hne : ∀ a b : Nat, a < 2 → b < 2 →
      base + BitVec.ofNat 64 (p + a) ≠ base + BitVec.ofNat 64 (q + b) :=
    fun a b ha hb => bv64_add_ne_of_lt (by omega) (by omega) (by omega)
  simp only [readU16, writeU16]
  have h00 : base + BitVec.ofNat 64 p ≠ base + BitVec.ofNat 64 q := by simpa using hne 0 0 (by omega) (by omega)
  have h01 : base + BitVec.ofNat 64 p ≠ base + BitVec.ofNat 64 q + 1#64 := by
    rw [bv64_add_ofNat_assoc]; simpa using hne 0 1 (by omega) (by omega)
  have h10 : base + BitVec.ofNat 64 p + 1#64 ≠ base + BitVec.ofNat 64 q := by
    rw [bv64_add_ofNat_assoc]; simpa using hne 1 0 (by omega) (by omega)
  have h11 : base + BitVec.ofNat 64 p + 1#64 ≠ base + BitVec.ofNat 64 q + 1#64 := by
    rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]; exact hne 1 1 (by omega) (by omega)
  rw [writeU8Bv_apply_ne _ _ _ _ h01, writeU8Bv_apply_ne _ _ _ _ h00,
      writeU8Bv_apply_ne _ _ _ _ h11, writeU8Bv_apply_ne _ _ _ _ h10]

private theorem readU32_writeU32_off_ne (base : BitVec 64) (m : Mem) (p q : Nat)
    (hp : p + 4 < 2 ^ 64) (hq : q + 4 < 2 ^ 64) (hdisj : p + 4 ≤ q ∨ q + 4 ≤ p) (v : BitVec 32) :
    readU32 (writeU32 m (base + BitVec.ofNat 64 q) v) (base + BitVec.ofNat 64 p) =
    readU32 m (base + BitVec.ofNat 64 p) := by
  have hne : ∀ a b : Nat, a < 4 → b < 4 →
      base + BitVec.ofNat 64 p + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 q + BitVec.ofNat 64 b := by
    intro a b ha hb
    rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc]
    exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
  have hne0 : ∀ b : Nat, b < 4 →
      base + BitVec.ofNat 64 p ≠ base + BitVec.ofNat 64 q + BitVec.ofNat 64 b := by
    intro b hb
    rw [bv64_add_ofNat_assoc]
    exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
  have hne_0 : ∀ a : Nat, a < 4 →
      base + BitVec.ofNat 64 p + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 q := by
    intro a ha
    rw [bv64_add_ofNat_assoc]
    exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
  have h00 : base + BitVec.ofNat 64 p ≠ base + BitVec.ofNat 64 q :=
    bv64_add_ne_of_lt (by omega) (by omega) (by omega)
  simp only [readU32, writeU32]
  rw [writeU8Bv_apply_ne _ _ _ _ (hne0 3 (by omega)),
      writeU8Bv_apply_ne _ _ _ _ (hne0 2 (by omega)),
      writeU8Bv_apply_ne _ _ _ _ (hne0 1 (by omega)),
      writeU8Bv_apply_ne _ _ _ _ h00,
      writeU8Bv_apply_ne _ _ _ _ (hne 1 3 (by omega) (by omega)),
      writeU8Bv_apply_ne _ _ _ _ (hne 1 2 (by omega) (by omega)),
      writeU8Bv_apply_ne _ _ _ _ (hne 1 1 (by omega) (by omega)),
      writeU8Bv_apply_ne _ _ _ _ (hne_0 1 (by omega)),
      writeU8Bv_apply_ne _ _ _ _ (hne 2 3 (by omega) (by omega)),
      writeU8Bv_apply_ne _ _ _ _ (hne 2 2 (by omega) (by omega)),
      writeU8Bv_apply_ne _ _ _ _ (hne 2 1 (by omega) (by omega)),
      writeU8Bv_apply_ne _ _ _ _ (hne_0 2 (by omega)),
      writeU8Bv_apply_ne _ _ _ _ (hne 3 3 (by omega) (by omega)),
      writeU8Bv_apply_ne _ _ _ _ (hne 3 2 (by omega) (by omega)),
      writeU8Bv_apply_ne _ _ _ _ (hne 3 1 (by omega) (by omega)),
      writeU8Bv_apply_ne _ _ _ _ (hne_0 3 (by omega))]

private theorem inRangeSpanB_sub_offset (base off : BitVec 64) (cap w : Nat) (r : MemRange)
    (hcap : cap < 2 ^ 62) (hw : 0 < w) (hfit : off.toNat + w ≤ cap)
    (hin : inRangeSpanB base cap r = true) :
    inRangeSpanB (base + off) w r = true := by
  rcases r with ⟨rb, rl⟩
  simp only [inRangeSpanB, Bool.and_eq_true, BitVec.ule, decide_eq_true_eq] at hin ⊢
  rcases hin with ⟨h1, h2⟩
  have hrb := rb.isLt; have hrl := rl.isLt; have hba := base.isLt; have hof := off.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at h1 h2 ⊢
  rw [Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at h1 h2
  rw [Nat.mod_eq_of_lt (by omega : w < 2 ^ 64)]
  omega

private theorem inAnyRangeSpanB_sub_offset (base off : BitVec 64) (cap w : Nat)
    (ranges : List MemRange)
    (hcap : cap < 2 ^ 62) (hw : 0 < w) (hfit : off.toNat + w ≤ cap)
    (hin : inAnyRangeSpanB base cap ranges = true) :
    inAnyRangeSpanB (base + off) w ranges = true := by
  induction ranges with
  | nil => simp [inAnyRangeSpanB] at hin
  | cons r rs ih =>
    simp only [inAnyRangeSpanB, Bool.or_eq_true] at hin ⊢
    rcases hin with hr | hrs
    · exact Or.inl (inRangeSpanB_sub_offset base off cap w r hcap hw hfit hr)
    · exact Or.inr (ih hrs)

private theorem spanInRanges_sub_offset {base : BitVec 64} {cap : Nat} {ranges : List MemRange}
    (hspan : spanInRanges base (BitVec.ofNat 64 cap) ranges)
    (hcap : 0 < cap) (hcapLt : cap < 2 ^ 62)
    (off : BitVec 64) (w : Nat) (hw : 0 < w) (hfit : off.toNat + w ≤ cap) :
    inAnyRangeSpanB (base + off) w ranges = true := by
  rcases hspan with ⟨_, hzero | hin⟩
  · have hto := congrArg BitVec.toNat hzero
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at hto
    omega
  · rw [show (BitVec.ofNat 64 cap).toNat = cap by
          simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)] at hin
    exact inAnyRangeSpanB_sub_offset base off cap w ranges hcapLt hw hfit hin

private theorem spanInRanges_ptrPlus_sub_offset {base : BitVec 64} {cap : Nat}
    {ranges : List MemRange}
    (hspan : spanInRanges base (BitVec.ofNat 64 cap) ranges)
    (hcap : 0 < cap) (hcapLt : cap < 2 ^ 62)
    (pOff : Nat) (off : BitVec 64) (w : Nat) (hw : 0 < w)
    (hfit : pOff + off.toNat + w ≤ cap) :
    inAnyRangeSpanB ((base + BitVec.ofNat 64 pOff) + off) w ranges = true := by
  rw [BitVec.add_assoc]
  have hsum : (BitVec.ofNat 64 pOff + off).toNat = pOff + off.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pOff < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  exact spanInRanges_sub_offset hspan hcap hcapLt _ w hw (by omega)

/-- Combined bounded loop induction proving BOTH `SWForIterSafe` AND invariant preservation
on `(env, w)` across `evalSWForIter` simultaneously! -/
private theorem swForIter_safe_and_inv
    (limit : Nat) (Inv : Nat → SlotEnv → World → Prop)
    (iterSlot : Nat) (body : StoreWorldStmt) (r w : List MemRange)
    (hstep : ∀ (i : Nat) (e : SlotEnv) (st : World), i < limit → Inv i e st →
      SWStmtSafe [] r w body e st ∧
      Inv (i + 1)
        (updateSlot (evalStoreWorldStmt [] body e st).1 iterSlot (BitVec.ofNat 64 i + 1#64))
        (evalStoreWorldStmt [] body e st).2) :
    ∀ (base k : Nat) (e : SlotEnv) (st : World), base + k ≤ limit → Inv base e st →
      SWForIterSafe
        (fun i e0 w0 =>
          let (e1, w1) := evalStoreWorldStmt [] body e0 w0
          (updateSlot e1 iterSlot (i + 1#64), w1))
        (fun _ e0 w0 => SWStmtSafe [] r w body e0 w0)
        base k e st ∧
      Inv (base + k)
        (evalSWForIter
          (fun i e0 w0 =>
            let (e1, w1) := evalStoreWorldStmt [] body e0 w0
            (updateSlot e1 iterSlot (i + 1#64), w1))
          base k e st).1
        (evalSWForIter
          (fun i e0 w0 =>
            let (e1, w1) := evalStoreWorldStmt [] body e0 w0
            (updateSlot e1 iterSlot (i + 1#64), w1))
          base k e st).2 := by
  intro base k
  induction k generalizing base with
  | zero => intro e st _ hinv; exact ⟨trivial, by simpa [evalSWForIter] using hinv⟩
  | succ k ih =>
    intro e st hlim hinv
    rcases hstep base e st (by omega) hinv with ⟨hsafe, hinv1⟩
    rcases ih (base + 1) _ _ (by omega) hinv1 with ⟨hsafeRest, hinvEnd⟩
    refine ⟨⟨hsafe, hsafeRest⟩, ?_⟩
    simpa [evalSWForIter, Nat.add_assoc, Nat.add_comm 1 k] using hinvEnd

/-- Exact 1-step zero-correction Barrett reduction mod `3329` (`M40 = ceil(2^40 / 3329) = 330282857`). -/
def kemExactBarrett40 (x : Nat) : Nat :=
  x - ((x * 330282857) >>> 40) * 3329

theorem kemExactBarrett40_quot_eq (x : Nat) (hx : x < 2 ^ 28) :
    (x * 330282857) >>> 40 = x / 3329 := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem kemExactBarrett40_eq_mod (x : Nat) (hx : x < 2 ^ 28) :
    kemExactBarrett40 x = x % 3329 := by
  unfold kemExactBarrett40
  rw [kemExactBarrett40_quot_eq x hx]
  omega

/-- FIPS 203 7-bit reversal `BitRev7(k)` for `0 ≤ k < 128`. -/
def bitRev7 (k : Nat) : Nat :=
  ((k &&& 1) <<< 6) |||
  (((k >>> 1) &&& 1) <<< 5) |||
  (((k >>> 2) &&& 1) <<< 4) |||
  (((k >>> 3) &&& 1) <<< 3) |||
  (((k >>> 4) &&& 1) <<< 2) |||
  (((k >>> 5) &&& 1) <<< 1) |||
  ((k >>> 6) &&& 1)

theorem bitRev7_lt_128 (k : Nat) : bitRev7 k < 128 := by
  unfold bitRev7
  have h0 : (k &&& 1) ≤ 1 := Nat.and_le_right
  have h1 : ((k >>> 1) &&& 1) ≤ 1 := Nat.and_le_right
  have h2 : ((k >>> 2) &&& 1) ≤ 1 := Nat.and_le_right
  have h3 : ((k >>> 3) &&& 1) ≤ 1 := Nat.and_le_right
  have h4 : ((k >>> 4) &&& 1) ≤ 1 := Nat.and_le_right
  have h5 : ((k >>> 5) &&& 1) ≤ 1 := Nat.and_le_right
  have h6 : ((k >>> 6) &&& 1) ≤ 1 := Nat.and_le_right
  -- Every term is bounded by a disjoint bit position < 128
  have hor : ∀ a b : Nat, a < 128 → b < 128 → (a ||| b) < 128 := by
    intro a b ha hb
    exact Nat.or_lt_two_pow (n := 7) ha hb
  apply hor; apply hor; apply hor; apply hor; apply hor; apply hor
  · simp [Nat.shiftLeft_eq]; omega
  · simp [Nat.shiftLeft_eq]; omega
  · simp [Nat.shiftLeft_eq]; omega
  · simp [Nat.shiftLeft_eq]; omega
  · simp [Nat.shiftLeft_eq]; omega
  · simp [Nat.shiftLeft_eq]; omega
  · omega

/-- FIPS 204 8-bit reversal `BitRev8(k)` for `0 ≤ k < 256`. -/
def bitRev8 (k : Nat) : Nat :=
  ((k &&& 1) <<< 7) |||
  (((k >>> 1) &&& 1) <<< 6) |||
  (((k >>> 2) &&& 1) <<< 5) |||
  (((k >>> 3) &&& 1) <<< 4) |||
  (((k >>> 4) &&& 1) <<< 3) |||
  (((k >>> 5) &&& 1) <<< 2) |||
  (((k >>> 6) &&& 1) <<< 1) |||
  ((k >>> 7) &&& 1)

theorem bitRev8_lt_256 (k : Nat) : bitRev8 k < 256 := by
  unfold bitRev8
  have h0 : (k &&& 1) ≤ 1 := Nat.and_le_right
  have h1 : ((k >>> 1) &&& 1) ≤ 1 := Nat.and_le_right
  have h2 : ((k >>> 2) &&& 1) ≤ 1 := Nat.and_le_right
  have h3 : ((k >>> 3) &&& 1) ≤ 1 := Nat.and_le_right
  have h4 : ((k >>> 4) &&& 1) ≤ 1 := Nat.and_le_right
  have h5 : ((k >>> 5) &&& 1) ≤ 1 := Nat.and_le_right
  have h6 : ((k >>> 6) &&& 1) ≤ 1 := Nat.and_le_right
  have h7 : ((k >>> 7) &&& 1) ≤ 1 := Nat.and_le_right
  have hor : ∀ a b : Nat, a < 256 → b < 256 → (a ||| b) < 256 :=
    fun a b ha hb => Nat.or_lt_two_pow (n := 8) ha hb
  apply hor; apply hor; apply hor; apply hor; apply hor; apply hor; apply hor
  · simp [Nat.shiftLeft_eq]; omega
  · simp [Nat.shiftLeft_eq]; omega
  · simp [Nat.shiftLeft_eq]; omega
  · simp [Nat.shiftLeft_eq]; omega
  · simp [Nat.shiftLeft_eq]; omega
  · simp [Nat.shiftLeft_eq]; omega
  · simp [Nat.shiftLeft_eq]; omega
  · omega


/-- Computable single-statement check for `flatBody_safe_and_preserves`:
every non-memory statement writes outside `keep`; every load writes outside `keep` and reads
base/idx from `keep`; every store reads base/idx from `keep`. -/
private def flatStmtOk (keep : List Nat) : StoreWorldStmt → Bool
  | .nop => true
  | .setConst dst _ => !keep.contains dst
  | .copy dst _ => !keep.contains dst
  | .binOp _ dst _ _ => !keep.contains dst
  | .load .ram _ dst base idx => !keep.contains dst && keep.contains base && keep.contains idx
  | .store .ram _ base idx _ => keep.contains base && keep.contains idx
  | _ => false

/-- **O(N) Generic Inner-Loop-Body Safety & Write-Footprint Theorem (`flatBody_safe_and_preserves`)**:
Eliminates exponential `updateSlot` unfolding across long butterfly/multiply bodies (fast elaboration
and tiny kernel proof terms safe under strict 8 MiB `nanoda_bin` stack!). -/
private theorem flatBody_safe_and_preserves
    (r w : List MemRange) (outBase : BitVec 64) (outCap : Nat) (keep : List Nat)
    (ss : List StoreWorldStmt)
    (hcheck : ss.all (flatStmtOk keep) = true)
    (e0 : SlotEnv) :
    ∀ (e : SlotEnv) (st : World),
      (∀ k ∈ keep, e k = e0 k) →
      (∀ (lw : LoadWidth) (dst base idx : Nat),
        (.load .ram lw dst base idx) ∈ ss →
        inAnyRangeSpanB (e0 base + e0 idx) lw.byteWidth r = true) →
      (∀ (sw : StoreWidth) (base idx val : Nat),
        (.store .ram sw base idx val) ∈ ss →
        inAnyRangeSpanB (e0 base + e0 idx) sw.byteWidth w = true ∧
        (∀ (m : Mem) (v : BitVec 64),
          MemPreservedOutside outBase outCap m (writeStoreWidth m (e0 base + e0 idx) sw v))) →
      swStmtListSafe r w ss e st ∧
      MemPreservedOutside outBase outCap st.mem (evalSWStmtList ss e st).2.mem ∧
      (∀ k ∈ keep, (evalSWStmtList ss e st).1 k = e0 k) := by
  induction ss with
  | nil =>
    intro e st hag _ _
    exact ⟨trivial, memPreservedOutside_refl outBase outCap st.mem, hag⟩
  | cons s xs ih =>
    intro e st hag hloads hstores
    simp only [List.all_cons, Bool.and_eq_true] at hcheck
    have hloadsTail : ∀ lw dst base idx, (.load .ram lw dst base idx) ∈ xs →
        inAnyRangeSpanB (e0 base + e0 idx) lw.byteWidth r = true :=
      fun lw dst base idx h => hloads lw dst base idx (List.mem_cons_of_mem s h)
    have hstoresTail : ∀ sw base idx val, (.store .ram sw base idx val) ∈ xs →
        inAnyRangeSpanB (e0 base + e0 idx) sw.byteWidth w = true ∧
        (∀ m v, MemPreservedOutside outBase outCap m (writeStoreWidth m (e0 base + e0 idx) sw v)) :=
      fun sw base idx val h => hstores sw base idx val (List.mem_cons_of_mem s h)
    have hnotMem : ∀ dst : Nat, (!keep.contains dst) = true → ∀ k ∈ keep, k ≠ dst := by
      intro dst hnd k hk heq
      subst heq
      have hc : keep.contains k = true := List.contains_iff_mem.mpr hk
      rw [hc] at hnd
      cases hnd
    have hstep1 : SWStmtSafe [] r w s e st ∧
        MemPreservedOutside outBase outCap st.mem (evalStoreWorldStmt [] s e st).2.mem ∧
        (∀ k ∈ keep, (evalStoreWorldStmt [] s e st).1 k = e0 k) := by
      cases s with
      | nop => exact ⟨trivial, memPreservedOutside_refl _ _ _, hag⟩
      | setConst dst imm =>
        simp only [flatStmtOk] at hcheck
        refine ⟨trivial, memPreservedOutside_refl _ _ _, fun k hk => ?_⟩
        simp only [evalStoreWorldStmt, updateSlot_ne (hnotMem dst hcheck.1 k hk)]; exact hag k hk
      | copy dst src =>
        simp only [flatStmtOk] at hcheck
        refine ⟨trivial, memPreservedOutside_refl _ _ _, fun k hk => ?_⟩
        simp only [evalStoreWorldStmt, updateSlot_ne (hnotMem dst hcheck.1 k hk)]; exact hag k hk
      | binOp op dst lhs rhs =>
        simp only [flatStmtOk] at hcheck
        refine ⟨trivial, memPreservedOutside_refl _ _ _, fun k hk => ?_⟩
        simp only [evalStoreWorldStmt, updateSlot_ne (hnotMem dst hcheck.1 k hk)]; exact hag k hk
      | load rc lw dst base idx =>
        cases rc with
        | mmioVolatile => simp [flatStmtOk] at hcheck
        | ram =>
          simp only [flatStmtOk, Bool.and_eq_true, List.contains_iff_mem] at hcheck
          have hb : e base = e0 base := hag base hcheck.1.1.2
          have hi : e idx = e0 idx := hag idx hcheck.1.2
          refine ⟨⟨rfl, ?_⟩, memPreservedOutside_refl _ _ _, fun k hk => ?_⟩
          · rw [hb, hi]; exact hloads lw dst base idx (List.mem_cons_self ..)
          · simp only [evalStoreWorldStmt, updateSlot_ne (hnotMem dst hcheck.1.1.1 k hk)]; exact hag k hk
      | store rc sw base idx val =>
        cases rc with
        | mmioVolatile => simp [flatStmtOk] at hcheck
        | ram =>
          simp only [flatStmtOk, Bool.and_eq_true, List.contains_iff_mem] at hcheck
          have hb : e base = e0 base := hag base hcheck.1.1
          have hi : e idx = e0 idx := hag idx hcheck.1.2
          have hst := hstores sw base idx val (List.mem_cons_self ..)
          refine ⟨⟨rfl, ?_⟩, ?_, hag⟩
          · rw [hb, hi]; exact hst.1
          · simp only [evalStoreWorldStmt, hb, hi]; exact hst.2 st.mem (e val)
      | loadBE _ _ _ _ _ | storeBE _ _ _ _ _ | call _ _ _ _ | callSW _ _ _ _
      | ifNz _ _ _ | forLoop _ _ _ | pair _ _ => simp [flatStmtOk] at hcheck
    rcases hstep1 with ⟨hs1, hp1, hag1⟩
    rcases ih hcheck.2 _ _ hag1 hloadsTail hstoresTail with ⟨hsRest, hpRest, hagRest⟩
    exact ⟨⟨hs1, hsRest⟩, memPreservedOutside_trans hp1 hpRest, hagRest⟩


private def kemFastPrefixStmts : List StoreWorldStmt := [
  .setConst 4 (0x0000000000000000#64),
  .setConst 5 (0x0000000000000001#64),
  .setConst 6 (0x0000000000000002#64),
  .setConst 7 (0x0000000000000003#64),
  .setConst 8 (0x0000000000000004#64),
  .setConst 9 (0x0000000000000005#64),
  .setConst 10 (0x0000000000000006#64),
  .setConst 11 (0x0000000000000007#64),
  .setConst 12 (0x000000000000000a#64),
  .setConst 13 (0x000000000000000b#64),
  .setConst 14 (0x000000000000000c#64),
  .setConst 15 (0x000000000000000d#64),
  .setConst 16 (0x0000000000000010#64),
  .setConst 17 (0x0000000000000011#64),
  .setConst 18 (0x0000000000000028#64),
  .setConst 19 (0x000000000000003f#64),
  .setConst 20 (0x000000000000007f#64),
  .setConst 21 (0x0000000000000080#64),
  .setConst 22 (0x0000000000000100#64),
  .setConst 23 (0x0000000000000200#64),
  .setConst 24 (0x0000000000000400#64),
  .setConst 25 (0x000000000000ffff#64),
  .setConst 26 (0x0000000000000d01#64),
  .setConst 27 (0x0000000000000ce7#64),
  .setConst 28 (0x0000000013afb769#64),
  .setConst 29 (0x0000000000000cff#64),
  .binOp .add 30 0 22,
  .binOp .add 31 1 23,
  .binOp .add 32 1 24,
  .setConst 33 (0xffffffffffffffd4#64),
  .copy 34 4,
  .copy 35 4,
  .copy 36 4,
  .copy 37 4,
  .copy 38 4,
  .copy 39 4,
  .copy 40 4,
  .copy 41 4,
  .copy 42 4,
  .copy 43 4,
  .copy 44 4,
  .copy 45 4,
  .copy 46 4
]

private def kemFastCondTableStmts : List StoreWorldStmt := [
  .binOp .eq 34 2 5,
  .binOp .eq 39 2 6,
  .binOp .bor 34 34 39,
  .binOp .eq 39 2 7,
  .binOp .bor 34 34 39,
  .binOp .eq 39 2 12,
  .binOp .bor 34 34 39
]

private def kemFastCondNttStmts : List StoreWorldStmt := [
  .binOp .eq 34 2 5,
  .binOp .eq 39 2 13,
  .binOp .bor 34 34 39
]

private def kemFastCondInttStmts : List StoreWorldStmt := [
  .binOp .eq 34 2 6,
  .binOp .eq 39 2 14,
  .binOp .bor 34 34 39
]

private def kemFastCondMulStmts : List StoreWorldStmt := [
  .binOp .eq 34 2 7,
  .binOp .eq 39 2 15,
  .binOp .bor 34 34 39
]

private def kemFastCondOp4Stmts : List StoreWorldStmt := [
  .binOp .eq 34 2 8
]

private def kemFastCondOp5Stmts : List StoreWorldStmt := [
  .binOp .eq 34 2 9
]

private def kemFastTblL1Body : StoreWorldStmt :=
  seqSWStmts [
    .store .ram .u16 0 35 38,
    .binOp .add 35 35 6,
    .binOp .mul 38 38 17,
    .binOp .mul 39 38 28,
    .binOp .shr 39 39 18,
    .binOp .mul 39 39 26,
    .binOp .sub 38 38 39
  ]

private def kemFastTblL2Body : StoreWorldStmt :=
  seqSWStmts [
    .binOp .band 39 47 5,
    .binOp .shl 38 39 10,
    .binOp .shr 39 47 5,
    .binOp .band 39 39 5,
    .binOp .shl 39 39 9,
    .binOp .bor 38 38 39,
    .binOp .shr 39 47 6,
    .binOp .band 39 39 5,
    .binOp .shl 39 39 8,
    .binOp .bor 38 38 39,
    .binOp .shr 39 47 7,
    .binOp .band 39 39 5,
    .binOp .shl 39 39 7,
    .binOp .bor 38 38 39,
    .binOp .shr 39 47 8,
    .binOp .band 39 39 5,
    .binOp .shl 39 39 6,
    .binOp .bor 38 38 39,
    .binOp .shr 39 47 9,
    .binOp .band 39 39 5,
    .binOp .shl 39 39 5,
    .binOp .bor 38 38 39,
    .binOp .shr 39 47 10,
    .binOp .band 39 39 5,
    .binOp .bor 38 38 39,
    .binOp .shl 38 38 5,
    .load .ram .u16 39 0 38,
    .store .ram .u16 30 35 39,
    .binOp .add 35 35 6
  ]

private def kemFastTableStmt : StoreWorldStmt := seqSWStmts [
  .copy 38 5,
  .copy 35 4,
  .forLoop 21 47 kemFastTblL1Body,
  .copy 35 4,
  .forLoop 21 47 kemFastTblL2Body,
  .copy 33 4
]

private def kemFastNttInCore : List StoreWorldStmt := [
  .load .ram .u16 37 1 35,
  .load .ram .u16 39 1 36,
  .binOp .mul 38 41 39,
  .binOp .mul 39 38 28,
  .binOp .shr 39 39 18,
  .binOp .mul 39 39 26,
  .binOp .sub 38 38 39,
  .binOp .sub 39 37 38,
  .binOp .shr 40 39 19,
  .binOp .mul 40 40 26,
  .binOp .add 39 39 40,
  .store .ram .u16 1 36 39,
  .binOp .add 37 37 38,
  .binOp .ule 38 26 37,
  .binOp .mul 38 38 26,
  .binOp .sub 37 37 38,
  .store .ram .u16 1 35 37
]

private def kemFastNttInTail : List StoreWorldStmt := [
  .binOp .add 35 35 6,
  .binOp .add 36 36 6
]

private def kemFastNttInBody : StoreWorldStmt := seqSWStmts (kemFastNttInCore ++ kemFastNttInTail)

private def kemFastNttMidBody : StoreWorldStmt := seqSWStmts [
  .load .ram .u16 41 30 43,
  .binOp .add 43 43 6,
  .binOp .mul 35 49 45,
  .binOp .add 36 35 44,
  .forLoop 42 47 kemFastNttInBody
]

private def kemFastNttOutBody : StoreWorldStmt := seqSWStmts [
  .binOp .shl 44 42 5,
  .binOp .shl 45 42 6,
  .binOp .shl 46 5 48,
  .forLoop 46 49 kemFastNttMidBody,
  .binOp .shr 42 42 5
]

private def kemFastNttStmt : StoreWorldStmt := seqSWStmts [
  .copy 43 6,
  .copy 42 21,
  .forLoop 11 48 kemFastNttOutBody,
  .copy 33 4
]

private def kemFastInttInCore : List StoreWorldStmt := [
  .load .ram .u16 37 1 35,
  .load .ram .u16 39 1 36,
  .binOp .sub 38 39 37,
  .binOp .shr 40 38 19,
  .binOp .mul 40 40 26,
  .binOp .add 38 38 40,
  .binOp .add 37 37 39,
  .binOp .ule 39 26 37,
  .binOp .mul 39 39 26,
  .binOp .sub 37 37 39,
  .store .ram .u16 1 35 37,
  .binOp .mul 38 41 38,
  .binOp .mul 39 38 28,
  .binOp .shr 39 39 18,
  .binOp .mul 39 39 26,
  .binOp .sub 38 38 39,
  .store .ram .u16 1 36 38
]

private def kemFastInttInTail : List StoreWorldStmt := [
  .binOp .add 35 35 6,
  .binOp .add 36 36 6
]

private def kemFastInttInBody : StoreWorldStmt := seqSWStmts (kemFastInttInCore ++ kemFastInttInTail)

private def kemFastInttMidBody : StoreWorldStmt := seqSWStmts [
  .load .ram .u16 41 30 43,
  .binOp .sub 43 43 6,
  .binOp .mul 35 49 45,
  .binOp .add 36 35 44,
  .forLoop 42 47 kemFastInttInBody
]

private def kemFastInttOutBody : StoreWorldStmt := seqSWStmts [
  .binOp .shl 44 42 5,
  .binOp .shl 45 42 6,
  .binOp .sub 39 10 48,
  .binOp .shl 46 5 39,
  .forLoop 46 49 kemFastInttMidBody,
  .binOp .shl 42 42 5
]

private def kemFastInttScaleCore : List StoreWorldStmt := [
  .load .ram .u16 37 1 35,
  .binOp .mul 38 37 27,
  .binOp .mul 39 38 28,
  .binOp .shr 39 39 18,
  .binOp .mul 39 39 26,
  .binOp .sub 38 38 39,
  .store .ram .u16 1 35 38
]

private def kemFastInttScaleTail : List StoreWorldStmt := [
  .binOp .add 35 35 6
]

private def kemFastInttScaleBody : StoreWorldStmt := seqSWStmts (kemFastInttScaleCore ++ kemFastInttScaleTail)

private def kemFastInttStmt : StoreWorldStmt := seqSWStmts [
  .copy 43 20,
  .binOp .shl 43 43 5,
  .copy 42 6,
  .forLoop 11 48 kemFastInttOutBody,
  .copy 35 4,
  .forLoop 22 47 kemFastInttScaleBody,
  .copy 33 4
]

private def kemFastMulHead : List StoreWorldStmt := [
  .load .ram .u16 41 30 43,
  .binOp .add 43 43 6
]

private def kemFastMulCore : List StoreWorldStmt := [
  .binOp .mul 38 41 41,
  .binOp .mul 39 38 28,
  .binOp .shr 39 39 18,
  .binOp .mul 39 39 26,
  .binOp .sub 38 38 39,
  .binOp .mul 38 38 17,
  .binOp .mul 39 38 28,
  .binOp .shr 39 39 18,
  .binOp .mul 39 39 26,
  .binOp .sub 41 38 39,
  .load .ram .u16 37 1 35,
  .load .ram .u16 42 1 36,
  .load .ram .u16 44 31 35,
  .load .ram .u16 45 31 36,
  .binOp .mul 38 42 45,
  .binOp .mul 39 38 28,
  .binOp .shr 39 39 18,
  .binOp .mul 39 39 26,
  .binOp .sub 38 38 39,
  .binOp .mul 40 37 44,
  .binOp .mul 38 38 41,
  .binOp .add 38 40 38,
  .binOp .mul 39 38 28,
  .binOp .shr 39 39 18,
  .binOp .mul 39 39 26,
  .binOp .sub 38 38 39,
  .store .ram .u16 32 35 38,
  .binOp .mul 40 37 45,
  .binOp .mul 38 42 44,
  .binOp .add 38 40 38,
  .binOp .mul 39 38 28,
  .binOp .shr 39 39 18,
  .binOp .mul 39 39 26,
  .binOp .sub 38 38 39,
  .store .ram .u16 32 36 38
]

private def kemFastMulTail : List StoreWorldStmt := [
  .binOp .add 35 35 8,
  .binOp .add 36 36 8
]

private def kemFastMulBody : StoreWorldStmt := seqSWStmts (kemFastMulHead ++ kemFastMulCore ++ kemFastMulTail)

private def kemFastMulStmt : StoreWorldStmt := seqSWStmts [
  .copy 43 4,
  .copy 35 4,
  .copy 36 6,
  .forLoop 21 47 kemFastMulBody,
  .copy 33 4
]

private def kemFastOp4Stmt : StoreWorldStmt :=
  seqSWStmts [
    .binOp .mul 39 3 29,
    .binOp .band 39 39 25,
    .binOp .mul 39 39 26,
    .binOp .add 38 3 39,
    .binOp .shr 38 38 16,
    .binOp .ule 39 26 38,
    .binOp .mul 39 39 26,
    .binOp .sub 33 38 39
  ]

private def kemFastOp5Stmt : StoreWorldStmt :=
  seqSWStmts [
    .binOp .mul 39 3 28,
    .binOp .shr 39 39 18,
    .binOp .mul 39 39 26,
    .binOp .sub 33 3 39
  ]

private def kemFastTopStmts : List StoreWorldStmt :=
  kemFastPrefixStmts ++
  kemFastCondTableStmts ++ [.ifNz 34 kemFastTableStmt .nop] ++
  kemFastCondNttStmts ++ [.ifNz 34 kemFastNttStmt .nop] ++
  kemFastCondInttStmts ++ [.ifNz 34 kemFastInttStmt .nop] ++
  kemFastCondMulStmts ++ [.ifNz 34 kemFastMulStmt .nop] ++
  kemFastCondOp4Stmts ++ [.ifNz 34 kemFastOp4Stmt .nop] ++
  kemFastCondOp5Stmts ++ [.ifNz 34 kemFastOp5Stmt .nop]

def mlkem1024NttFastProg : StoreWorldProg where
  numSlots := 50
  frameBytes := 400
  body := seqSWStmts kemFastTopStmts
  retSlot := 33

def mlkem1024NttFastEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 1024), (1, 2048)]

def mlkem1024NttFastPlan : RALinkedPlan where
  numSlots := 50
  argCount := 4
  slotLocs := [
    .spill 80, .reg .r13, .spill 104, .spill 120,
    .const (0x0000000000000000#64), .const (0x0000000000000001#64), .const (0x0000000000000002#64), .const (0x0000000000000003#64),
    .const (0x0000000000000004#64), .const (0x0000000000000005#64), .const (0x0000000000000006#64), .const (0x0000000000000007#64),
    .const (0x000000000000000a#64), .const (0x000000000000000b#64), .const (0x000000000000000c#64), .const (0x000000000000000d#64),
    .const (0x0000000000000010#64), .const (0x0000000000000011#64), .const (0x0000000000000028#64), .const (0x000000000000003f#64),
    .const (0x000000000000007f#64), .const (0x0000000000000080#64), .const (0x0000000000000100#64), .const (0x0000000000000200#64),
    .const (0x0000000000000400#64), .const (0x000000000000ffff#64), .const (0x0000000000000d01#64), .const (0x0000000000000ce7#64),
    .const (0x0000000013afb769#64), .const (0x0000000000000cff#64), .spill 48, .spill 88,
    .spill 96, .spill 112, .spill 72, .reg .r11,
    .reg .r12, .reg .r10, .reg .r9, .reg .r8,
    .reg .r14, .reg .r15, .spill 8, .spill 24,
    .spill 32, .spill 40, .spill 56, .reg .rbx,
    .spill 64, .spill 16
  ]
  savedRegs := [.rbx, .r12, .r13, .r14, .r15]
  frameBytes := 128

private def mlkem1024NttFastChunks_g0 : List (List UInt8) := [
  [0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0x7d, 0xb0, 0x49, 0x89, 0xf5, 0x48, 0x89, 0x55, 0x98, 0x48],
  [0x89, 0x4d, 0x88, 0x48, 0x8b, 0x45, 0xb0, 0xb9, 0x00, 0x01, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xd0, 0x4c, 0x89, 0xe8, 0xb9, 0x00, 0x02, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89],
  [0x45, 0xa8, 0x4c, 0x89, 0xe8, 0xb9, 0x00, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xa0, 0x48, 0xb8, 0xd4, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x45, 0x90, 0x31],
  [0xc0, 0x48, 0x89, 0x45, 0xb8, 0x45, 0x31, 0xdb, 0x45, 0x31, 0xe4, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xf6, 0x45, 0x31, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xf8],
  [0x31, 0xc0, 0x48, 0x89, 0x45, 0xe8, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xe0, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xd8, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xc8, 0x48, 0x8b, 0x45, 0x98, 0xb9, 0x01, 0x00, 0x00],
  [0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0x98, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0],
  [0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xb8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0x98, 0xb9, 0x03, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0],
  [0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xb8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0x98, 0xb9, 0x0a, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8],
  [0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xb8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x85, 0xc0, 0x0f, 0x84],
  [0x3d, 0x02, 0x00, 0x00, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x45, 0x31, 0xdb, 0x31, 0xdb, 0x48, 0x89, 0xd8, 0xb9, 0x80, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x6c, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x45, 0xb0, 0x4c, 0x89, 0xd9, 0x4c, 0x89, 0xca, 0x66, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xc8],
  [0xb9, 0x11, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x69, 0xb7, 0xaf, 0x13, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x28],
  [0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x29],
  [0xc8, 0x49, 0x89, 0xc1, 0x48, 0xff, 0xc3, 0xe9, 0x83, 0xff, 0xff, 0xff, 0x45, 0x31, 0xdb, 0x31, 0xdb, 0x48, 0x89, 0xd8, 0xb9, 0x80, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x94, 0x01],
  [0x00, 0x00, 0x48, 0x89, 0xd8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x06, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc1, 0x48, 0x89],
  [0xd8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x05, 0x00],
  [0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc1, 0x48, 0x89, 0xd8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49],
  [0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89],
  [0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc1, 0x48, 0x89, 0xd8, 0xb9, 0x03, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00],
  [0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x03, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc1],
  [0x48, 0x89, 0xd8, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9],
  [0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc1, 0x48, 0x89, 0xd8, 0xb9, 0x05, 0x00, 0x00, 0x00, 0x48, 0xd3],
  [0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0],
  [0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc1, 0x48, 0x89, 0xd8, 0xb9, 0x06, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00],
  [0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49]
]
private def mlkem1024NttFastChunks_g1 : List (List UInt8) := [
  [0x89, 0xc1, 0x48, 0x8b, 0x45, 0xb0, 0x4c, 0x89, 0xc9, 0x40, 0x0f, 0xb7, 0x04, 0x08, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xd0, 0x4c, 0x89, 0xd9, 0x4c, 0x89, 0xc2, 0x66, 0x40, 0x89, 0x14, 0x08],
  [0x4c, 0x89, 0xd8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x48, 0xff, 0xc3, 0xe9, 0x5b, 0xfe, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0x90, 0xe9, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x8b, 0x45, 0x98, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0x98, 0xb9, 0x0b, 0x00, 0x00, 0x00],
  [0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xb8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x85],
  [0xc0, 0x0f, 0x84, 0x0b, 0x02, 0x00, 0x00, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0xe8, 0xb8, 0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0xf8, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xc0, 0x48],
  [0x8b, 0x45, 0xc0, 0xb9, 0x07, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xd6, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45],
  [0xe0, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, 0xd8, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x4d, 0xc0, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45],
  [0xc8, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x8b, 0x4d, 0xc8, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x6f, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xd0, 0x48, 0x8b, 0x4d, 0xe8],
  [0x40, 0x0f, 0xb7, 0x04, 0x08, 0x49, 0x89, 0xc7, 0x48, 0x8b, 0x45, 0xe8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xe8, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x8b, 0x4d, 0xd8],
  [0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xd8, 0x48, 0x8b, 0x4d, 0xe0, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc4, 0x31, 0xdb, 0x48, 0x89, 0xd8, 0x48, 0x8b, 0x4d, 0xf8, 0x48, 0x39, 0xc8],
  [0x0f, 0x83, 0x11, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xd9, 0x40, 0x0f, 0xb7, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xe1, 0x40, 0x0f, 0xb7, 0x04, 0x08, 0x49],
  [0x89, 0xc0, 0x4c, 0x89, 0xf8, 0x4c, 0x89, 0xc1, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x69, 0xb7, 0xaf, 0x13, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89],
  [0xc0, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89],
  [0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xd0, 0x4c, 0x89, 0xc9, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x3f, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89],
  [0xc6, 0x4c, 0x89, 0xf0, 0xb9, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xf1, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xe8, 0x4c],
  [0x89, 0xe1, 0x4c, 0x89, 0xc2, 0x66, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd0, 0x4c, 0x89, 0xc9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc2, 0xb8, 0x01, 0x0d, 0x00, 0x00, 0x4c, 0x89, 0xd1, 0x48, 0x39],
  [0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xd0, 0x4c, 0x89, 0xc9, 0x48],
  [0x29, 0xc8, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xd9, 0x4c, 0x89, 0xd2, 0x66, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89],
  [0xc3, 0x4c, 0x89, 0xe0, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc4, 0x48, 0xff, 0xc3, 0xe9, 0xdf, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0xff, 0xc0, 0x48, 0x89],
  [0x45, 0xf0, 0xe9, 0x80, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x45, 0xf8, 0x48, 0x8b, 0x45, 0xc0, 0x48, 0xff, 0xc0, 0x48, 0x89],
  [0x45, 0xc0, 0xe9, 0x18, 0xfe, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0x90, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x98, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94],
  [0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0x98, 0xb9, 0x0c, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45],
  [0xb8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xb8, 0x02, 0x00, 0x00, 0xb8, 0x7f, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45],
  [0xe8, 0x48, 0x8b, 0x45, 0xe8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, 0xe8, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0xf8, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xc0],
  [0x48, 0x8b, 0x45, 0xc0, 0xb9, 0x07, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xe4, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89]
]
private def mlkem1024NttFastChunks_g2 : List (List UInt8) := [
  [0x45, 0xe0, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, 0xd8, 0xb8, 0x06, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x4d, 0xc0, 0x48, 0x29, 0xc8, 0x49, 0x89],
  [0xc0, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc1, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, 0xc8, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x8b, 0x4d, 0xc8, 0x48, 0x39],
  [0xc8, 0x0f, 0x83, 0x6f, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xd0, 0x48, 0x8b, 0x4d, 0xe8, 0x40, 0x0f, 0xb7, 0x04, 0x08, 0x49, 0x89, 0xc7, 0x48, 0x8b, 0x45, 0xe8, 0xb9, 0x02, 0x00, 0x00, 0x00],
  [0x48, 0x29, 0xc8, 0x48, 0x89, 0x45, 0xe8, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xd8, 0x48, 0x8b, 0x4d, 0xe0, 0x48, 0x01, 0xc8],
  [0x49, 0x89, 0xc4, 0x31, 0xdb, 0x48, 0x89, 0xd8, 0x48, 0x8b, 0x4d, 0xf8, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x11, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xd9, 0x40, 0x0f, 0xb7, 0x04, 0x08],
  [0x49, 0x89, 0xc2, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xe1, 0x40, 0x0f, 0xb7, 0x04, 0x08, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xd1, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8],
  [0xb9, 0x3f, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xf0, 0xb9, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xf1],
  [0x48, 0x01, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xd0, 0x4c, 0x89, 0xc1, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc2, 0xb8, 0x01, 0x0d, 0x00, 0x00, 0x4c, 0x89, 0xd1, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0],
  [0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xd0, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89],
  [0xc2, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xd9, 0x4c, 0x89, 0xd2, 0x66, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xf8, 0x4c, 0x89, 0xc9, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9],
  [0x69, 0xb7, 0xaf, 0x13, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x0d, 0x00],
  [0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xe1, 0x4c, 0x89, 0xca, 0x66, 0x40, 0x89],
  [0x14, 0x08, 0x4c, 0x89, 0xd8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xe0, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc4, 0x48, 0xff],
  [0xc3, 0xe9, 0xdf, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0xf0, 0xe9, 0x80, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48],
  [0xd3, 0xe0, 0x48, 0x89, 0x45, 0xf8, 0x48, 0x8b, 0x45, 0xc0, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0xc0, 0xe9, 0x0a, 0xfe, 0xff, 0xff, 0x45, 0x31, 0xdb, 0x31, 0xdb, 0x48, 0x89, 0xd8, 0xb9, 0x00],
  [0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x79, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xd9, 0x40, 0x0f, 0xb7, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xd0, 0xb9, 0xe7, 0x0c],
  [0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x69, 0xb7, 0xaf, 0x13, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x28, 0x00, 0x00, 0x00],
  [0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89],
  [0xc1, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xd9, 0x4c, 0x89, 0xca, 0x66, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x48, 0xff, 0xc3],
  [0xe9, 0x76, 0xff, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0x90, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x98, 0xb9, 0x03, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f],
  [0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0x98, 0xb9, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xb8, 0x4c],
  [0x89, 0xc1, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x5f, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xe8, 0x45, 0x31, 0xdb, 0x41],
  [0xbc, 0x02, 0x00, 0x00, 0x00, 0x31, 0xdb, 0x48, 0x89, 0xd8, 0xb9, 0x80, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x32, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xd0, 0x48, 0x8b, 0x4d, 0xe8],
  [0x40, 0x0f, 0xb7, 0x04, 0x08, 0x49, 0x89, 0xc7, 0x48, 0x8b, 0x45, 0xe8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xe8, 0x4c, 0x89, 0xf8, 0x4c, 0x89, 0xf9, 0x48, 0x0f],
  [0xaf, 0xc1, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x69, 0xb7, 0xaf, 0x13, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49]
]
private def mlkem1024NttFastChunks_g3 : List (List UInt8) := [
  [0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8],
  [0xb9, 0x11, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x69, 0xb7, 0xaf, 0x13, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x28],
  [0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x29],
  [0xc8, 0x49, 0x89, 0xc7, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xd9, 0x40, 0x0f, 0xb7, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xe1, 0x40, 0x0f, 0xb7, 0x04, 0x08, 0x48, 0x89, 0x45],
  [0xf8, 0x48, 0x8b, 0x45, 0xa8, 0x4c, 0x89, 0xd9, 0x40, 0x0f, 0xb7, 0x04, 0x08, 0x48, 0x89, 0x45, 0xe0, 0x48, 0x8b, 0x45, 0xa8, 0x4c, 0x89, 0xe1, 0x40, 0x0f, 0xb7, 0x04, 0x08, 0x48, 0x89, 0x45],
  [0xd8, 0x48, 0x8b, 0x45, 0xf8, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x69, 0xb7, 0xaf, 0x13, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c],
  [0x89, 0xc0, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c],
  [0x89, 0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xd0, 0x48, 0x8b, 0x4d, 0xe0, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xf9, 0x48, 0x0f, 0xaf, 0xc1],
  [0x49, 0x89, 0xc1, 0x4c, 0x89, 0xf0, 0x4c, 0x89, 0xc9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x69, 0xb7, 0xaf, 0x13, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89],
  [0xc0, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89],
  [0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc1, 0x48, 0x8b, 0x45, 0xa0, 0x4c, 0x89, 0xd9, 0x4c, 0x89, 0xca, 0x66, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd0, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x0f, 0xaf],
  [0xc1, 0x49, 0x89, 0xc6, 0x48, 0x8b, 0x45, 0xf8, 0x48, 0x8b, 0x4d, 0xe0, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xf0, 0x4c, 0x89, 0xc9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc1, 0x4c],
  [0x89, 0xc8, 0xb9, 0x69, 0xb7, 0xaf, 0x13, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9],
  [0x01, 0x0d, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc1, 0x48, 0x8b, 0x45, 0xa0, 0x4c, 0x89, 0xe1, 0x4c, 0x89],
  [0xca, 0x66, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd8, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xe0, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49],
  [0x89, 0xc4, 0x48, 0xff, 0xc3, 0xe9, 0xbd, 0xfd, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0x90, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x98, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x39],
  [0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x7d, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x88, 0xb9, 0xff, 0x0c, 0x00],
  [0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0xff, 0xff, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x0f],
  [0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0x88, 0x4c, 0x89, 0xc1, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc1],
  [0xb8, 0x01, 0x0d, 0x00, 0x00, 0x4c, 0x89, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1],
  [0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x45, 0x90, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x98, 0xb9, 0x05, 0x00, 0x00, 0x00, 0x48, 0x39],
  [0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x88, 0xb9, 0x69, 0xb7, 0xaf],
  [0x13, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x28, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x0d, 0x00, 0x00, 0x48, 0x0f],
  [0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0x88, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x45, 0x90, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x90, 0x48, 0x81, 0xc4, 0x80],
  [0x00, 0x00, 0x00, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]
]
def mlkem1024NttFastChunks : List (List UInt8) :=
  mlkem1024NttFastChunks_g0 ++ mlkem1024NttFastChunks_g1 ++ mlkem1024NttFastChunks_g2 ++ mlkem1024NttFastChunks_g3

private def dsaFastPrefixStmts : List StoreWorldStmt := [
  .setConst 4 (0x0000000000000000#64),
  .setConst 5 (0x0000000000000001#64),
  .setConst 6 (0x0000000000000002#64),
  .setConst 7 (0x0000000000000003#64),
  .setConst 8 (0x0000000000000004#64),
  .setConst 9 (0x0000000000000005#64),
  .setConst 10 (0x0000000000000006#64),
  .setConst 11 (0x0000000000000007#64),
  .setConst 12 (0x0000000000000008#64),
  .setConst 13 (0x000000000000000a#64),
  .setConst 14 (0x000000000000000b#64),
  .setConst 15 (0x000000000000000c#64),
  .setConst 16 (0x000000000000000d#64),
  .setConst 17 (0x0000000000000020#64),
  .setConst 18 (0x0000000000000036#64),
  .setConst 19 (0x000000000000003f#64),
  .setConst 20 (0x0000000000000080#64),
  .setConst 21 (0x00000000000000ff#64),
  .setConst 22 (0x0000000000000100#64),
  .setConst 23 (0x0000000000000400#64),
  .setConst 24 (0x0000000000000800#64),
  .setConst 25 (0x00000000ffffffff#64),
  .setConst 26 (0x00000000007fe001#64),
  .setConst 27 (0x00000000fc7fdfff#64),
  .setConst 28 (0x00000000003ffe00#64),
  .setConst 29 (0x00000000002419ff#64),
  .setConst 30 (0x00000000001fea93#64),
  .setConst 31 (0x0000000000003ffe#64),
  .setConst 32 (0x0000000080200701#64),
  .binOp .add 33 0 23,
  .binOp .add 34 1 23,
  .binOp .add 35 1 24,
  .setConst 36 (0xffffffffffffffd4#64),
  .copy 37 4,
  .copy 38 4,
  .copy 39 4,
  .copy 40 4,
  .copy 41 4,
  .copy 42 4,
  .copy 43 4,
  .copy 44 4,
  .copy 45 4,
  .copy 46 4,
  .copy 47 4,
  .copy 48 4,
  .copy 49 4
]

private def dsaFastCondTableStmts : List StoreWorldStmt := [
  .binOp .eq 37 2 5,
  .binOp .eq 42 2 6,
  .binOp .bor 37 37 42,
  .binOp .eq 42 2 13,
  .binOp .bor 37 37 42
]

private def dsaFastCondNttStmts : List StoreWorldStmt := [
  .binOp .eq 37 2 5,
  .binOp .eq 42 2 14,
  .binOp .bor 37 37 42
]

private def dsaFastCondInttStmts : List StoreWorldStmt := [
  .binOp .eq 37 2 6,
  .binOp .eq 42 2 15,
  .binOp .bor 37 37 42
]

private def dsaFastCondMulStmts : List StoreWorldStmt := [
  .binOp .eq 37 2 7,
  .binOp .eq 42 2 16,
  .binOp .bor 37 37 42
]

private def dsaFastCondOp4Stmts : List StoreWorldStmt := [
  .binOp .eq 37 2 8
]

private def dsaFastCondOp5Stmts : List StoreWorldStmt := [
  .binOp .eq 37 2 9
]

private def dsaFastTblL1Body : StoreWorldStmt :=
  seqSWStmts [
    .store .ram .u32 0 38 41,
    .binOp .add 38 38 8,
    .binOp .mul 41 41 30,
    .binOp .mul 42 41 27,
    .binOp .band 42 42 25,
    .binOp .mul 42 42 26,
    .binOp .add 41 41 42,
    .binOp .shr 41 41 17,
    .binOp .ule 42 26 41,
    .binOp .mul 42 42 26,
    .binOp .sub 41 41 42
  ]

private def dsaFastTblL2Body : StoreWorldStmt :=
  seqSWStmts [
    .binOp .band 42 50 5,
    .binOp .shl 41 42 11,
    .binOp .shr 42 50 5,
    .binOp .band 42 42 5,
    .binOp .shl 42 42 10,
    .binOp .bor 41 41 42,
    .binOp .shr 42 50 6,
    .binOp .band 42 42 5,
    .binOp .shl 42 42 9,
    .binOp .bor 41 41 42,
    .binOp .shr 42 50 7,
    .binOp .band 42 42 5,
    .binOp .shl 42 42 8,
    .binOp .bor 41 41 42,
    .binOp .shr 42 50 8,
    .binOp .band 42 42 5,
    .binOp .shl 42 42 7,
    .binOp .bor 41 41 42,
    .binOp .shr 42 50 9,
    .binOp .band 42 42 5,
    .binOp .shl 42 42 6,
    .binOp .bor 41 41 42,
    .binOp .shr 42 50 10,
    .binOp .band 42 42 5,
    .binOp .shl 42 42 5,
    .binOp .bor 41 41 42,
    .binOp .shr 42 50 11,
    .binOp .band 42 42 5,
    .binOp .bor 41 41 42,
    .binOp .shl 41 41 6,
    .load .ram .u32 42 0 41,
    .store .ram .u32 33 38 42,
    .binOp .add 38 38 8
  ]

private def dsaFastTableStmt : StoreWorldStmt := seqSWStmts [
  .copy 41 28,
  .copy 38 4,
  .forLoop 22 50 dsaFastTblL1Body,
  .copy 38 4,
  .forLoop 22 50 dsaFastTblL2Body,
  .copy 36 4
]

private def dsaFastNttInCore : List StoreWorldStmt := [
  .load .ram .u32 40 1 38,
  .load .ram .u32 42 1 39,
  .binOp .mul 41 44 42,
  .binOp .mul 42 41 27,
  .binOp .band 42 42 25,
  .binOp .mul 42 42 26,
  .binOp .add 41 41 42,
  .binOp .shr 41 41 17,
  .binOp .ule 42 26 41,
  .binOp .mul 42 42 26,
  .binOp .sub 41 41 42,
  .binOp .sub 42 40 41,
  .binOp .shr 43 42 19,
  .binOp .mul 43 43 26,
  .binOp .add 42 42 43,
  .store .ram .u32 1 39 42,
  .binOp .add 40 40 41,
  .binOp .ule 41 26 40,
  .binOp .mul 41 41 26,
  .binOp .sub 40 40 41,
  .store .ram .u32 1 38 40
]

private def dsaFastNttInTail : List StoreWorldStmt := [
  .binOp .add 38 38 8,
  .binOp .add 39 39 8
]

private def dsaFastNttInBody : StoreWorldStmt := seqSWStmts (dsaFastNttInCore ++ dsaFastNttInTail)

private def dsaFastNttMidBody : StoreWorldStmt := seqSWStmts [
  .load .ram .u32 44 33 46,
  .binOp .add 46 46 8,
  .binOp .mul 38 52 48,
  .binOp .add 39 38 47,
  .forLoop 45 50 dsaFastNttInBody
]

private def dsaFastNttOutBody : StoreWorldStmt := seqSWStmts [
  .binOp .shl 47 45 6,
  .binOp .shl 48 45 7,
  .binOp .shl 49 5 51,
  .forLoop 49 52 dsaFastNttMidBody,
  .binOp .shr 45 45 5
]

private def dsaFastNttStmt : StoreWorldStmt := seqSWStmts [
  .copy 46 8,
  .copy 45 20,
  .forLoop 12 51 dsaFastNttOutBody,
  .copy 36 4
]

private def dsaFastInttInCore : List StoreWorldStmt := [
  .load .ram .u32 40 1 38,
  .load .ram .u32 42 1 39,
  .binOp .sub 41 42 40,
  .binOp .shr 43 41 19,
  .binOp .mul 43 43 26,
  .binOp .add 41 41 43,
  .binOp .add 40 40 42,
  .binOp .ule 42 26 40,
  .binOp .mul 42 42 26,
  .binOp .sub 40 40 42,
  .store .ram .u32 1 38 40,
  .binOp .mul 41 44 41,
  .binOp .mul 42 41 27,
  .binOp .band 42 42 25,
  .binOp .mul 42 42 26,
  .binOp .add 41 41 42,
  .binOp .shr 41 41 17,
  .binOp .ule 42 26 41,
  .binOp .mul 42 42 26,
  .binOp .sub 41 41 42,
  .store .ram .u32 1 39 41
]

private def dsaFastInttInTail : List StoreWorldStmt := [
  .binOp .add 38 38 8,
  .binOp .add 39 39 8
]

private def dsaFastInttInBody : StoreWorldStmt := seqSWStmts (dsaFastInttInCore ++ dsaFastInttInTail)

private def dsaFastInttMidBody : StoreWorldStmt := seqSWStmts [
  .load .ram .u32 44 33 46,
  .binOp .sub 46 46 8,
  .binOp .mul 38 52 48,
  .binOp .add 39 38 47,
  .forLoop 45 50 dsaFastInttInBody
]

private def dsaFastInttOutBody : StoreWorldStmt := seqSWStmts [
  .binOp .shl 47 45 6,
  .binOp .shl 48 45 7,
  .binOp .sub 42 11 51,
  .binOp .shl 49 5 42,
  .forLoop 49 52 dsaFastInttMidBody,
  .binOp .shl 45 45 5
]

private def dsaFastInttScaleCore : List StoreWorldStmt := [
  .load .ram .u32 40 1 38,
  .binOp .mul 41 40 31,
  .binOp .mul 42 41 27,
  .binOp .band 42 42 25,
  .binOp .mul 42 42 26,
  .binOp .add 41 41 42,
  .binOp .shr 41 41 17,
  .binOp .ule 42 26 41,
  .binOp .mul 42 42 26,
  .binOp .sub 41 41 42,
  .store .ram .u32 1 38 41
]

private def dsaFastInttScaleTail : List StoreWorldStmt := [
  .binOp .add 38 38 8
]

private def dsaFastInttScaleBody : StoreWorldStmt := seqSWStmts (dsaFastInttScaleCore ++ dsaFastInttScaleTail)

private def dsaFastInttStmt : StoreWorldStmt := seqSWStmts [
  .copy 46 21,
  .binOp .shl 46 46 6,
  .copy 45 5,
  .forLoop 12 51 dsaFastInttOutBody,
  .copy 38 4,
  .forLoop 22 50 dsaFastInttScaleBody,
  .copy 36 4
]

private def dsaFastMulHead : List StoreWorldStmt := [

]

private def dsaFastMulCore : List StoreWorldStmt := [
  .load .ram .u32 40 1 38,
  .load .ram .u32 43 34 38,
  .binOp .mul 41 40 29,
  .binOp .mul 42 41 27,
  .binOp .band 42 42 25,
  .binOp .mul 42 42 26,
  .binOp .add 41 41 42,
  .binOp .shr 41 41 17,
  .binOp .ule 42 26 41,
  .binOp .mul 42 42 26,
  .binOp .sub 41 41 42,
  .binOp .mul 41 41 43,
  .binOp .mul 42 41 27,
  .binOp .band 42 42 25,
  .binOp .mul 42 42 26,
  .binOp .add 41 41 42,
  .binOp .shr 41 41 17,
  .binOp .ule 42 26 41,
  .binOp .mul 42 42 26,
  .binOp .sub 41 41 42,
  .store .ram .u32 35 38 41
]

private def dsaFastMulTail : List StoreWorldStmt := [
  .binOp .add 38 38 8
]

private def dsaFastMulBody : StoreWorldStmt := seqSWStmts (dsaFastMulHead ++ dsaFastMulCore ++ dsaFastMulTail)

private def dsaFastMulStmt : StoreWorldStmt := seqSWStmts [
  .copy 38 4,
  .forLoop 22 50 dsaFastMulBody,
  .copy 36 4
]

private def dsaFastOp4Stmt : StoreWorldStmt :=
  seqSWStmts [
    .binOp .mul 42 3 27,
    .binOp .band 42 42 25,
    .binOp .mul 42 42 26,
    .binOp .add 41 3 42,
    .binOp .shr 41 41 17,
    .binOp .ule 42 26 41,
    .binOp .mul 42 42 26,
    .binOp .sub 36 41 42
  ]

private def dsaFastOp5Stmt : StoreWorldStmt :=
  seqSWStmts [
    .binOp .mul 42 3 32,
    .binOp .shr 42 42 18,
    .binOp .mul 42 42 26,
    .binOp .sub 41 3 42,
    .binOp .ule 42 26 41,
    .binOp .mul 42 42 26,
    .binOp .sub 36 41 42
  ]

private def dsaFastTopStmts : List StoreWorldStmt :=
  dsaFastPrefixStmts ++
  dsaFastCondTableStmts ++ [.ifNz 37 dsaFastTableStmt .nop] ++
  dsaFastCondNttStmts ++ [.ifNz 37 dsaFastNttStmt .nop] ++
  dsaFastCondInttStmts ++ [.ifNz 37 dsaFastInttStmt .nop] ++
  dsaFastCondMulStmts ++ [.ifNz 37 dsaFastMulStmt .nop] ++
  dsaFastCondOp4Stmts ++ [.ifNz 37 dsaFastOp4Stmt .nop] ++
  dsaFastCondOp5Stmts ++ [.ifNz 37 dsaFastOp5Stmt .nop]

def mlDsa87NttFastProg : StoreWorldProg where
  numSlots := 53
  frameBytes := 424
  body := seqSWStmts dsaFastTopStmts
  retSlot := 36

def mlDsa87NttFastEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 2048), (1, 4096)]

def mlDsa87NttFastPlan : RALinkedPlan where
  numSlots := 53
  argCount := 4
  slotLocs := [
    .spill 80, .reg .r13, .spill 88, .spill 120,
    .const (0x0000000000000000#64), .const (0x0000000000000001#64), .const (0x0000000000000002#64), .const (0x0000000000000003#64),
    .const (0x0000000000000004#64), .const (0x0000000000000005#64), .const (0x0000000000000006#64), .const (0x0000000000000007#64),
    .const (0x0000000000000008#64), .const (0x000000000000000a#64), .const (0x000000000000000b#64), .const (0x000000000000000c#64),
    .const (0x000000000000000d#64), .const (0x0000000000000020#64), .const (0x0000000000000036#64), .const (0x000000000000003f#64),
    .const (0x0000000000000080#64), .const (0x00000000000000ff#64), .const (0x0000000000000100#64), .const (0x0000000000000400#64),
    .const (0x0000000000000800#64), .const (0x00000000ffffffff#64), .const (0x00000000007fe001#64), .const (0x00000000fc7fdfff#64),
    .const (0x00000000003ffe00#64), .const (0x00000000002419ff#64), .const (0x00000000001fea93#64), .const (0x0000000000003ffe#64),
    .const (0x0000000080200701#64), .spill 56, .spill 96, .spill 104,
    .spill 112, .spill 72, .reg .r11, .reg .r12,
    .reg .r10, .reg .r9, .reg .r8, .reg .r14,
    .reg .r15, .spill 8, .spill 24, .spill 32,
    .spill 40, .spill 48, .reg .rbx, .spill 64,
    .spill 16
  ]
  savedRegs := [.rbx, .r12, .r13, .r14, .r15]
  frameBytes := 128

private def mlDsa87NttFastChunks_g0 : List (List UInt8) := [
  [0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0x7d, 0xb0, 0x49, 0x89, 0xf5, 0x48, 0x89, 0x55, 0xa8, 0x48],
  [0x89, 0x4d, 0x88, 0x48, 0x8b, 0x45, 0xb0, 0xb9, 0x00, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xc8, 0x4c, 0x89, 0xe8, 0xb9, 0x00, 0x04, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89],
  [0x45, 0xa0, 0x4c, 0x89, 0xe8, 0xb9, 0x00, 0x08, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0x98, 0x48, 0xb8, 0xd4, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x45, 0x90, 0x31],
  [0xc0, 0x48, 0x89, 0x45, 0xb8, 0x45, 0x31, 0xdb, 0x45, 0x31, 0xe4, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xf6, 0x45, 0x31, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xf8],
  [0x31, 0xc0, 0x48, 0x89, 0x45, 0xe8, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xe0, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xd8, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xd0, 0x48, 0x8b, 0x45, 0xa8, 0xb9, 0x01, 0x00, 0x00],
  [0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xa8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0],
  [0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xb8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xa8, 0xb9, 0x0a, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0],
  [0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xb8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xb7, 0x02, 0x00],
  [0x00, 0x41, 0xb9, 0x00, 0xfe, 0x3f, 0x00, 0x45, 0x31, 0xdb, 0x31, 0xdb, 0x48, 0x89, 0xd8, 0xb9, 0x00, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xb2, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45],
  [0xb0, 0x4c, 0x89, 0xd9, 0x4c, 0x89, 0xca, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd8, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xc8, 0xb9, 0x93, 0xea, 0x1f],
  [0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0x48, 0xb9, 0xff, 0xdf, 0x7f, 0xfc, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0x48],
  [0xb9, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89],
  [0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc1, 0xb8, 0x01, 0xe0, 0x7f, 0x00, 0x4c, 0x89, 0xc9],
  [0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89],
  [0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc1, 0x48, 0xff, 0xc3, 0xe9, 0x3d, 0xff, 0xff, 0xff, 0x45, 0x31, 0xdb, 0x31, 0xdb, 0x48, 0x89, 0xd8, 0xb9, 0x00, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f],
  [0x83, 0xc8, 0x01, 0x00, 0x00, 0x48, 0x89, 0xd8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x07, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89],
  [0xc1, 0x48, 0x89, 0xd8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0],
  [0xb9, 0x06, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc1, 0x48, 0x89, 0xd8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48],
  [0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x05, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89],
  [0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc1, 0x48, 0x89, 0xd8, 0xb9, 0x03, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01],
  [0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8],
  [0x49, 0x89, 0xc1, 0x48, 0x89, 0xd8, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c],
  [0x89, 0xc0, 0xb9, 0x03, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc1, 0x48, 0x89, 0xd8, 0xb9, 0x05, 0x00, 0x00],
  [0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0],
  [0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc1, 0x48, 0x89, 0xd8, 0xb9, 0x06, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0]
]
private def mlDsa87NttFastChunks_g1 : List (List UInt8) := [
  [0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48],
  [0x09, 0xc8, 0x49, 0x89, 0xc1, 0x48, 0x89, 0xd8, 0xb9, 0x07, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89],
  [0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x49, 0x89, 0xc1, 0x48, 0x8b, 0x45, 0xb0, 0x4c],
  [0x89, 0xc9, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xc8, 0x4c, 0x89, 0xd9, 0x4c, 0x89, 0xc2, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd8, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48],
  [0x01, 0xc8, 0x49, 0x89, 0xc3, 0x48, 0xff, 0xc3, 0xe9, 0x27, 0xfe, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0x90, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xa8, 0xb9, 0x01, 0x00, 0x00],
  [0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xa8, 0xb9, 0x0b, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0],
  [0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xb8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x4d, 0x02, 0x00, 0x00, 0xb8, 0x04],
  [0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0xe8, 0xb8, 0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0xf8, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xc0, 0x48, 0x8b, 0x45, 0xc0, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48],
  [0x39, 0xc8, 0x0f, 0x83, 0x18, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, 0xe0, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x03, 0x00, 0x00],
  [0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, 0xd8, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x4d, 0xc0, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, 0xd0, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b],
  [0x45, 0xf0, 0x48, 0x8b, 0x4d, 0xd0, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xb1, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xc8, 0x48, 0x8b, 0x4d, 0xe8, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc7, 0x48, 0x8b],
  [0x45, 0xe8, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xe8, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xd8],
  [0x48, 0x8b, 0x4d, 0xe0, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc4, 0x31, 0xdb, 0x48, 0x89, 0xd8, 0x48, 0x8b, 0x4d, 0xf8, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x54, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x4c],
  [0x89, 0xd9, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xe1, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xf8, 0x4c, 0x89, 0xc1, 0x48, 0x0f, 0xaf, 0xc1],
  [0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0x48, 0xb9, 0xff, 0xdf, 0x7f, 0xfc, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0x48, 0xb9, 0xff, 0xff, 0xff, 0xff],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48],
  [0x01, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc1, 0xb8, 0x01, 0xe0, 0x7f, 0x00, 0x4c, 0x89, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x96],
  [0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x49],
  [0x89, 0xc1, 0x4c, 0x89, 0xd0, 0x4c, 0x89, 0xc9, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x3f, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xf0, 0xb9],
  [0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xf1, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xe1, 0x4c, 0x89, 0xc2],
  [0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd0, 0x4c, 0x89, 0xc9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc2, 0xb8, 0x01, 0xe0, 0x7f, 0x00, 0x4c, 0x89, 0xd1, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6],
  [0xc0, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xd0, 0x4c, 0x89, 0xc9, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc2, 0x4c],
  [0x89, 0xe8, 0x4c, 0x89, 0xd9, 0x4c, 0x89, 0xd2, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd8, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xe0, 0xb9, 0x04, 0x00],
  [0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc4, 0x48, 0xff, 0xc3, 0xe9, 0x9c, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0xf0, 0xe9, 0x3e, 0xfe, 0xff, 0xff],
  [0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x45, 0xf8, 0x48, 0x8b, 0x45, 0xc0, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0xc0, 0xe9, 0xd6, 0xfd, 0xff, 0xff]
]
private def mlDsa87NttFastChunks_g2 : List (List UInt8) := [
  [0x31, 0xc0, 0x48, 0x89, 0x45, 0x90, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xa8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45],
  [0xb8, 0x48, 0x8b, 0x45, 0xa8, 0xb9, 0x0c, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xb8, 0x4c, 0x89, 0xc1, 0x48, 0x09, 0xc8],
  [0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x3f, 0x03, 0x00, 0x00, 0xb8, 0xff, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0xe8, 0x48, 0x8b, 0x45, 0xe8, 0xb9, 0x02],
  [0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, 0xe8, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0xf8, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xc0, 0x48, 0x8b, 0x45, 0xc0, 0xb9, 0x08, 0x00],
  [0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x26, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, 0xe0, 0x48, 0x8b, 0x45, 0xf8, 0xb9],
  [0x03, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, 0xd8, 0xb8, 0x07, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x4d, 0xc0, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc0, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x4c],
  [0x89, 0xc1, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, 0xd0, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x8b, 0x4d, 0xd0, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xb1, 0x01, 0x00, 0x00],
  [0x48, 0x8b, 0x45, 0xc8, 0x48, 0x8b, 0x4d, 0xe8, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc7, 0x48, 0x8b, 0x45, 0xe8, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x45, 0xe8, 0x48],
  [0x8b, 0x45, 0xf0, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xd8, 0x48, 0x8b, 0x4d, 0xe0, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc4, 0x31, 0xdb, 0x48, 0x89, 0xd8],
  [0x48, 0x8b, 0x4d, 0xf8, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x54, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xd9, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xe1],
  [0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xd1, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x3f, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89],
  [0xc6, 0x4c, 0x89, 0xf0, 0xb9, 0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xf1, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xd0, 0x4c],
  [0x89, 0xc1, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc2, 0xb8, 0x01, 0xe0, 0x7f, 0x00, 0x4c, 0x89, 0xd1, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9],
  [0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xd0, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xd9, 0x4c, 0x89, 0xd2],
  [0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xf8, 0x4c, 0x89, 0xc9, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0x48, 0xb9, 0xff, 0xdf, 0x7f, 0xfc, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f],
  [0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0x48, 0xb9, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0xe0, 0x7f, 0x00],
  [0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89],
  [0xc1, 0xb8, 0x01, 0xe0, 0x7f, 0x00, 0x4c, 0x89, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf],
  [0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xe1, 0x4c, 0x89, 0xca, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd8],
  [0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xe0, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc4, 0x48, 0xff, 0xc3, 0xe9, 0x9c, 0xfe, 0xff],
  [0xff, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0xf0, 0xe9, 0x3e, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xf8, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45],
  [0xf8, 0x48, 0x8b, 0x45, 0xc0, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0xc0, 0xe9, 0xc8, 0xfd, 0xff, 0xff, 0x45, 0x31, 0xdb, 0x31, 0xdb, 0x48, 0x89, 0xd8, 0xb9, 0x00, 0x01, 0x00, 0x00, 0x48, 0x39],
  [0xc8, 0x0f, 0x83, 0xbe, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xd9, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xd0, 0xb9, 0xfe, 0x3f, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1],
  [0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0x48, 0xb9, 0xff, 0xdf, 0x7f, 0xfc, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0x48, 0xb9, 0xff, 0xff, 0xff, 0xff],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48]
]
private def mlDsa87NttFastChunks_g3 : List (List UInt8) := [
  [0x01, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc1, 0xb8, 0x01, 0xe0, 0x7f, 0x00, 0x4c, 0x89, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x96],
  [0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x49],
  [0x89, 0xc1, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xd9, 0x4c, 0x89, 0xca, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd8, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x48, 0xff, 0xc3],
  [0xe9, 0x31, 0xff, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0x90, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xa8, 0xb9, 0x03, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f],
  [0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xa8, 0xb9, 0x0d, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0xb8, 0x4c],
  [0x89, 0xc1, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x7a, 0x01, 0x00, 0x00, 0x45, 0x31, 0xdb, 0x31, 0xdb, 0x48, 0x89, 0xd8, 0xb9, 0x00],
  [0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x59, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xd9, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x48, 0x8b, 0x45, 0xa0, 0x4c, 0x89, 0xd9],
  [0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xd0, 0xb9, 0xff, 0x19, 0x24, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0x48, 0xb9, 0xff, 0xdf, 0x7f, 0xfc, 0x00],
  [0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0x48, 0xb9, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0],
  [0xb9, 0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x20, 0x00, 0x00, 0x00],
  [0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc1, 0xb8, 0x01, 0xe0, 0x7f, 0x00, 0x4c, 0x89, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0xe0],
  [0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xf1, 0x48, 0x0f, 0xaf, 0xc1, 0x49],
  [0x89, 0xc1, 0x4c, 0x89, 0xc8, 0x48, 0xb9, 0xff, 0xdf, 0x7f, 0xfc, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0x48, 0xb9, 0xff, 0xff, 0xff, 0xff, 0x00],
  [0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x01],
  [0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc1, 0xb8, 0x01, 0xe0, 0x7f, 0x00, 0x4c, 0x89, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0],
  [0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89],
  [0xc1, 0x48, 0x8b, 0x45, 0x98, 0x4c, 0x89, 0xd9, 0x4c, 0x89, 0xca, 0x40, 0x89, 0x14, 0x08, 0x4c, 0x89, 0xd8, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc3, 0x48, 0xff, 0xc3],
  [0xe9, 0x96, 0xfe, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x89, 0x45, 0x90, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xa8, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f],
  [0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x87, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x88, 0x48, 0xb9, 0xff, 0xdf, 0x7f, 0xfc, 0x00, 0x00, 0x00],
  [0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0x48, 0xb9, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01],
  [0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0x88, 0x4c, 0x89, 0xc1, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc1, 0x4c, 0x89, 0xc8, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48],
  [0xd3, 0xe8, 0x49, 0x89, 0xc1, 0xb8, 0x01, 0xe0, 0x7f, 0x00, 0x4c, 0x89, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0xe0, 0x7f],
  [0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x45, 0x90, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xa8, 0xb9, 0x05],
  [0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xb8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x74, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45],
  [0x88, 0x48, 0xb9, 0x01, 0x07, 0x20, 0x80, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x36, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x49, 0x89, 0xc0]
]
private def mlDsa87NttFastChunks_g4 : List (List UInt8) := [
  [0x4c, 0x89, 0xc0, 0xb9, 0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x48, 0x8b, 0x45, 0x88, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x49, 0x89, 0xc1, 0xb8, 0x01, 0xe0, 0x7f],
  [0x00, 0x4c, 0x89, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc0, 0x4c, 0x89, 0xc0, 0xb9, 0x01, 0xe0, 0x7f, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc0, 0x4c],
  [0x89, 0xc8, 0x4c, 0x89, 0xc1, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x45, 0x90, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0x90, 0x48, 0x81, 0xc4, 0x80, 0x00, 0x00, 0x00, 0x5d, 0x41, 0x5f, 0x41],
  [0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]
]
def mlDsa87NttFastChunks : List (List UInt8) :=
  mlDsa87NttFastChunks_g0 ++ mlDsa87NttFastChunks_g1 ++ mlDsa87NttFastChunks_g2 ++ mlDsa87NttFastChunks_g3 ++ mlDsa87NttFastChunks_g4


/-! ============================================================================
    SECTION 2: Reflective `validateRALinked` Certification (`= true := rfl`),
               Static Stack Bounds (`176 B`) & 1-Bit Tamper Fail-Closed Controls
    ============================================================================ -/

theorem mlkem1024NttFast_validated :
    validateRALinked mlkem1024NttFastProg mlkem1024NttFastPlan [] mlkem1024NttFastChunks = true := rfl

theorem mlkem1024NttFast_defInit :
    checkSWProgDefInit mlkem1024NttFastProg = true := rfl

theorem mlkem1024NttFast_static_stack_bound :
    raStaticStackBound mlkem1024NttFastPlan mlkem1024NttFastProg [] = 176 := rfl

theorem mlkem1024NttFast_byte_length :
    mlkem1024NttFastChunks.flatten.length = 3182 := rfl

theorem mlDsa87NttFast_validated :
    validateRALinked mlDsa87NttFastProg mlDsa87NttFastPlan [] mlDsa87NttFastChunks = true := rfl

theorem mlDsa87NttFast_defInit :
    checkSWProgDefInit mlDsa87NttFastProg = true := rfl

theorem mlDsa87NttFast_static_stack_bound :
    raStaticStackBound mlDsa87NttFastPlan mlDsa87NttFastProg [] = 176 := rfl

theorem mlDsa87NttFast_byte_length :
    mlDsa87NttFastChunks.flatten.length = 3303 := rfl

/-- Helper flipping 1 bit (`XOR 0x01`) of the first byte of a chunked x86-64 image. -/
private def flipFirstBitChunks : List (List UInt8) → List (List UInt8)
  | (b :: bs) :: rest => ((b ^^^ 1) :: bs) :: rest
  | other => other

/-- Negative control: flipping 1 bit of the 3,182-byte ML-KEM-1024 fast regalloc binary
MUST fail `validateRALinked` closed (`= false`)! -/
theorem mlkem1024NttFast_tamper_1bit_rejected :
    validateRALinked mlkem1024NttFastProg mlkem1024NttFastPlan []
      (flipFirstBitChunks mlkem1024NttFastChunks) = false := rfl

/-- Negative control: flipping 1 bit of the 3,303-byte ML-DSA-87 fast regalloc binary
MUST fail `validateRALinked` closed (`= false`)! -/
theorem mlDsa87NttFast_tamper_1bit_rejected :
    validateRALinked mlDsa87NttFastProg mlDsa87NttFastPlan []
      (flipFirstBitChunks mlDsa87NttFastChunks) = false := rfl


/-! ============================================================================
    SECTION 3: ML-KEM-1024 Fast Register-Allocated NTT (`mlkem1024_ntt_fast.nssa`)
               — `SWProgSafe`, `validateRALinked_sound`, Exact FIPS 203 `op = 10`
                 Zeta Table, Cached-Zeta Equivalence (`op = 10 -> 11/12/13 == 1/2/3`),
                 Universal `op = 4`/`5`, and Fail-Closed Invalid Op (`-44`)
============================================================================ -/

private theorem updateSlot_apply (e : SlotEnv) (s : Nat) (v : BitVec 64) (k : Nat) :
    updateSlot e s v k = if k = s then v else e k := by
  simp only [updateSlot, beq_iff_eq]

private theorem evalSWList_binOp (op : ScalarBinOp) (dst lhs rhs : Nat)
    (xs : List StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalSWStmtList (.binOp op dst lhs rhs :: xs) e w =
      evalSWStmtList xs (updateSlot e dst (evalScalarBinOp op (e lhs) (e rhs))) w := rfl

private theorem evalSWList_copy (dst src : Nat)
    (xs : List StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalSWStmtList (.copy dst src :: xs) e w =
      evalSWStmtList xs (updateSlot e dst (e src)) w := rfl

private theorem evalSWList_load (lw : LoadWidth) (dst base idx : Nat)
    (xs : List StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalSWStmtList (.load .ram lw dst base idx :: xs) e w =
      evalSWStmtList xs (updateSlot e dst (readLoadWidth w.mem (e base + e idx) lw)) w := rfl

private theorem evalSWList_store (sw : StoreWidth) (base idx val : Nat)
    (xs : List StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalSWStmtList (.store .ram sw base idx val :: xs) e w =
      evalSWStmtList xs e { mem := writeStoreWidth w.mem (e base + e idx) sw (e val) } := rfl

private theorem swSafeList_binOp (r w : List MemRange) (op : ScalarBinOp) (dst lhs rhs : Nat)
    (xs : List StoreWorldStmt) (e : SlotEnv) (st : World) :
    swStmtListSafe r w (.binOp op dst lhs rhs :: xs) e st =
      (True ∧ swStmtListSafe r w xs (updateSlot e dst (evalScalarBinOp op (e lhs) (e rhs))) st) := rfl

private theorem swSafeList_copy (r w : List MemRange) (dst src : Nat)
    (xs : List StoreWorldStmt) (e : SlotEnv) (st : World) :
    swStmtListSafe r w (.copy dst src :: xs) e st =
      (True ∧ swStmtListSafe r w xs (updateSlot e dst (e src)) st) := rfl

private theorem swSafeList_load (r w : List MemRange) (lw : LoadWidth) (dst base idx : Nat)
    (xs : List StoreWorldStmt) (e : SlotEnv) (st : World) :
    swStmtListSafe r w (.load .ram lw dst base idx :: xs) e st =
      ((True ∧ inAnyRangeSpanB (e base + e idx) lw.byteWidth r = true) ∧
       swStmtListSafe r w xs (updateSlot e dst (readLoadWidth st.mem (e base + e idx) lw)) st) := by
  simp only [swStmtListSafe, SWStmtSafe, evalStoreWorldStmt, eq_self]

private theorem swSafeList_store (r w : List MemRange) (sw : StoreWidth) (base idx val : Nat)
    (xs : List StoreWorldStmt) (e : SlotEnv) (st : World) :
    swStmtListSafe r w (.store .ram sw base idx val :: xs) e st =
      ((True ∧ inAnyRangeSpanB (e base + e idx) sw.byteWidth w = true) ∧
       swStmtListSafe r w xs e { mem := writeStoreWidth st.mem (e base + e idx) sw (e val) }) := by
  simp only [swStmtListSafe, SWStmtSafe, evalStoreWorldStmt, eq_self]

private theorem evalSW_copy (dst src : Nat) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.copy dst src) e w = (updateSlot e dst (e src), w) := rfl

private theorem evalSW_binOp (op : ScalarBinOp) (dst lhs rhs : Nat) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.binOp op dst lhs rhs) e w =
      (updateSlot e dst (evalScalarBinOp op (e lhs) (e rhs)), w) := rfl

private theorem evalSW_ifNz (cond : Nat) (t f : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.ifNz cond t f) e w =
      if (e cond != 0#64) then evalStoreWorldStmt [] t e w else evalStoreWorldStmt [] f e w := rfl

private theorem evalSWStmtList_nil (e : SlotEnv) (w : World) :
    evalSWStmtList [] e w = (e, w) := rfl

private theorem evalSWStmtList_cons (s : StoreWorldStmt) (xs : List StoreWorldStmt)
    (e : SlotEnv) (w : World) :
    evalSWStmtList (s :: xs) e w =
      evalSWStmtList xs (evalStoreWorldStmt [] s e w).1 (evalStoreWorldStmt [] s e w).2 := rfl

private theorem evalSWStmtList_append_proj (a b : List StoreWorldStmt)
    (e : SlotEnv) (w : World) :
    evalSWStmtList (a ++ b) e w =
      evalSWStmtList b (evalSWStmtList a e w).1 (evalSWStmtList a e w).2 := by
  rw [evalSWStmtList_append]

private theorem swStmtListSafe_nil (r w : List MemRange) (e : SlotEnv) (st : World) :
    swStmtListSafe r w [] e st = True := rfl

private theorem swStmtListSafe_cons (r w : List MemRange) (s : StoreWorldStmt)
    (xs : List StoreWorldStmt) (e : SlotEnv) (st : World) :
    swStmtListSafe r w (s :: xs) e st =
      (SWStmtSafe [] r w s e st ∧
        swStmtListSafe r w xs (evalStoreWorldStmt [] s e st).1 (evalStoreWorldStmt [] s e st).2) := rfl

/-- Opaque `.forLoop` safety & invariant wrapper: keeps `evalStoreWorldStmt [] (.forLoop ...)`
unexpanded outside the induction so `whnf` never unrolls 128/256-iteration loops! -/
private theorem swForLoop_safe_and_inv
    (cntSlot iterSlot : Nat) (limit : Nat)
    (Inv : Nat → SlotEnv → World → Prop) (body : StoreWorldStmt) (r w : List MemRange)
    {e : SlotEnv} {st : World}
    (hcnt : (e cntSlot).toNat = limit) (hlim : limit < 2 ^ 62)
    (hinit : Inv 0 (updateSlot e iterSlot 0#64) st)
    (hstep : ∀ (i : Nat) (e0 : SlotEnv) (st0 : World), i < limit → Inv i e0 st0 →
      SWStmtSafe [] r w body e0 st0 ∧
      Inv (i + 1)
        (updateSlot (evalStoreWorldStmt [] body e0 st0).1 iterSlot (BitVec.ofNat 64 i + 1#64))
        (evalStoreWorldStmt [] body e0 st0).2) :
    SWStmtSafe [] r w (.forLoop cntSlot iterSlot body) e st ∧
    Inv limit (evalStoreWorldStmt [] (.forLoop cntSlot iterSlot body) e st).1
              (evalStoreWorldStmt [] (.forLoop cntSlot iterSlot body) e st).2 := by
  simp only [SWStmtSafe, evalStoreWorldStmt, hcnt]
  rcases swForIter_safe_and_inv limit Inv iterSlot body r w hstep 0 limit
    (updateSlot e iterSlot 0#64) st (by omega) hinit with ⟨hs, hi⟩
  exact ⟨⟨hlim, hs⟩, by simpa only [Nat.zero_add] using hi⟩

private theorem evalSWStmtList_preserves_unwritten (slot : Nat) (ss : List StoreWorldStmt)
    (hnw : ss.all (fun st => swSlotNotWritten slot st) = true) :
    ∀ (e : SlotEnv) (w : World), (evalSWStmtList ss e w).1 slot = e slot := by
  induction ss with
  | nil => intro e w; rfl
  | cons s xs ih =>
    intro e w
    simp only [List.all_cons, Bool.and_eq_true] at hnw
    rw [evalSWStmtList_cons, ih hnw.2]
    exact evalStoreWorldStmt_preserves_unwritten [] s slot hnw.1 e w

private theorem evalSWStmtList_append_proj_copy_rc0 (ss : List StoreWorldStmt) (rc src : Nat)
    (hnw : ss.all (fun st => swSlotNotWritten src st) = true) (e : SlotEnv) (st : World) :
    (evalSWStmtList (ss ++ [.copy rc src]) e st).1 rc = e src := by
  rw [evalSWStmtList_append_proj]
  simp only [evalSWList_copy, evalSWStmtList_nil, updateSlot_eq]
  exact evalSWStmtList_preserves_unwritten src ss hnw e st

private structure KemFastInv (ctx io op arg : BitVec 64) (e : SlotEnv) : Prop where
  s0  : e 0  = ctx
  s1  : e 1  = io
  s2  : e 2  = op
  s3  : e 3  = arg
  s4  : e 4  = 0#64
  s5  : e 5  = 1#64
  s6  : e 6  = 2#64
  s7  : e 7  = 3#64
  s8  : e 8  = 4#64
  s9  : e 9  = 5#64
  s10 : e 10 = 6#64
  s11 : e 11 = 7#64
  s12 : e 12 = 10#64
  s13 : e 13 = 11#64
  s14 : e 14 = 12#64
  s15 : e 15 = 13#64
  s16 : e 16 = 16#64
  s17 : e 17 = 17#64
  s18 : e 18 = 40#64
  s19 : e 19 = 63#64
  s20 : e 20 = 127#64
  s21 : e 21 = 128#64
  s22 : e 22 = 256#64
  s23 : e 23 = 512#64
  s24 : e 24 = 1024#64
  s25 : e 25 = 0xffff#64
  s26 : e 26 = 3329#64
  s27 : e 27 = 3303#64
  s28 : e 28 = 330282857#64
  s29 : e 29 = 3327#64
  s30 : e 30 = ctx + 256#64
  s31 : e 31 = io + 512#64
  s32 : e 32 = io + 1024#64

private def kemInvSlots : List Nat := List.range 33
private def kemNoOpSlots : List Nat := [0, 1, 3] ++ (List.range 29).map (· + 4)

private theorem kemFastInv_of_agree {ctx io op arg : BitVec 64} {e e' : SlotEnv}
    (h : KemFastInv ctx io op arg e)
    (hag : ∀ s ∈ kemInvSlots, e' s = e s) :
    KemFastInv ctx io op arg e' :=
  { s0  := (hag 0  (by decide)).trans h.s0
    s1  := (hag 1  (by decide)).trans h.s1
    s2  := (hag 2  (by decide)).trans h.s2
    s3  := (hag 3  (by decide)).trans h.s3
    s4  := (hag 4  (by decide)).trans h.s4
    s5  := (hag 5  (by decide)).trans h.s5
    s6  := (hag 6  (by decide)).trans h.s6
    s7  := (hag 7  (by decide)).trans h.s7
    s8  := (hag 8  (by decide)).trans h.s8
    s9  := (hag 9  (by decide)).trans h.s9
    s10 := (hag 10 (by decide)).trans h.s10
    s11 := (hag 11 (by decide)).trans h.s11
    s12 := (hag 12 (by decide)).trans h.s12
    s13 := (hag 13 (by decide)).trans h.s13
    s14 := (hag 14 (by decide)).trans h.s14
    s15 := (hag 15 (by decide)).trans h.s15
    s16 := (hag 16 (by decide)).trans h.s16
    s17 := (hag 17 (by decide)).trans h.s17
    s18 := (hag 18 (by decide)).trans h.s18
    s19 := (hag 19 (by decide)).trans h.s19
    s20 := (hag 20 (by decide)).trans h.s20
    s21 := (hag 21 (by decide)).trans h.s21
    s22 := (hag 22 (by decide)).trans h.s22
    s23 := (hag 23 (by decide)).trans h.s23
    s24 := (hag 24 (by decide)).trans h.s24
    s25 := (hag 25 (by decide)).trans h.s25
    s26 := (hag 26 (by decide)).trans h.s26
    s27 := (hag 27 (by decide)).trans h.s27
    s28 := (hag 28 (by decide)).trans h.s28
    s29 := (hag 29 (by decide)).trans h.s29
    s30 := (hag 30 (by decide)).trans h.s30
    s31 := (hag 31 (by decide)).trans h.s31
    s32 := (hag 32 (by decide)).trans h.s32 }

private theorem kemFastInv_update_ge33 {ctx io op arg : BitVec 64} {e : SlotEnv} {s : Nat}
    {v : BitVec 64} (h : KemFastInv ctx io op arg e) (hs : 33 ≤ s) :
    KemFastInv ctx io op arg (updateSlot e s v) :=
  kemFastInv_of_agree h (fun k hk => by
    have hlt : k < 33 := List.mem_range.mp hk
    exact updateSlot_ne (by omega))

private theorem kemFastInv_preserved {ctx io op arg : BitVec 64} (stmt : StoreWorldStmt)
    (hnw : kemInvSlots.all (fun s => swSlotNotWritten s stmt) = true)
    (e : SlotEnv) (w : World) (h : KemFastInv ctx io op arg e) :
    KemFastInv ctx io op arg (evalStoreWorldStmt [] stmt e w).1 :=
  kemFastInv_of_agree h (fun k hk =>
    evalStoreWorldStmt_preserves_unwritten [] stmt k ((List.all_eq_true.mp hnw) k hk) e w)

private theorem kemFastInv_agree_noOp {ctx io op1 op2 arg : BitVec 64} {e1 e2 : SlotEnv}
    (h1 : KemFastInv ctx io op1 arg e1) (h2 : KemFastInv ctx io op2 arg e2) :
    ∀ s ∈ kemNoOpSlots, e1 s = e2 s := by
  intro s hs
  simp only [kemNoOpSlots, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hs
  rcases hs with ((rfl | rfl | rfl) | ⟨k, hk, rfl⟩)
  · exact h1.s0.trans h2.s0.symm
  · exact h1.s1.trans h2.s1.symm
  · exact h1.s3.trans h2.s3.symm
  · match k with
    | 0  => exact h1.s4.trans h2.s4.symm
    | 1  => exact h1.s5.trans h2.s5.symm
    | 2  => exact h1.s6.trans h2.s6.symm
    | 3  => exact h1.s7.trans h2.s7.symm
    | 4  => exact h1.s8.trans h2.s8.symm
    | 5  => exact h1.s9.trans h2.s9.symm
    | 6  => exact h1.s10.trans h2.s10.symm
    | 7  => exact h1.s11.trans h2.s11.symm
    | 8  => exact h1.s12.trans h2.s12.symm
    | 9  => exact h1.s13.trans h2.s13.symm
    | 10 => exact h1.s14.trans h2.s14.symm
    | 11 => exact h1.s15.trans h2.s15.symm
    | 12 => exact h1.s16.trans h2.s16.symm
    | 13 => exact h1.s17.trans h2.s17.symm
    | 14 => exact h1.s18.trans h2.s18.symm
    | 15 => exact h1.s19.trans h2.s19.symm
    | 16 => exact h1.s20.trans h2.s20.symm
    | 17 => exact h1.s21.trans h2.s21.symm
    | 18 => exact h1.s22.trans h2.s22.symm
    | 19 => exact h1.s23.trans h2.s23.symm
    | 20 => exact h1.s24.trans h2.s24.symm
    | 21 => exact h1.s25.trans h2.s25.symm
    | 22 => exact h1.s26.trans h2.s26.symm
    | 23 => exact h1.s27.trans h2.s27.symm
    | 24 => exact h1.s28.trans h2.s28.symm
    | 25 => exact h1.s29.trans h2.s29.symm
    | 26 => exact h1.s30.trans h2.s30.symm
    | 27 => exact h1.s31.trans h2.s31.symm
    | 28 => exact h1.s32.trans h2.s32.symm
    | k + 29 => omega

private theorem kemFastPrefix_eval (ctx io op arg : BitVec 64) (w : World) :
    (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io op arg) w).2 = w ∧
    KemFastInv ctx io op arg (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io op arg) w).1 ∧
    (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io op arg) w).1 33 = (-44 : BitVec 64) := by
  refine ⟨rfl, ?_, rfl⟩
  exact
    { s0 := rfl, s1 := rfl, s2 := rfl, s3 := rfl, s4 := rfl, s5 := rfl, s6 := rfl,
      s7 := rfl, s8 := rfl, s9 := rfl, s10 := rfl, s11 := rfl, s12 := rfl, s13 := rfl,
      s14 := rfl, s15 := rfl, s16 := rfl, s17 := rfl, s18 := rfl, s19 := rfl, s20 := rfl,
      s21 := rfl, s22 := rfl, s23 := rfl, s24 := rfl, s25 := rfl, s26 := rfl, s27 := rfl,
      s28 := rfl, s29 := rfl, s30 := rfl, s31 := rfl, s32 := rfl }

private theorem kemFastBarrettStep (p : Nat) (hp : p < 3329) :
    BitVec.ofNat 64 p * 17#64 -
    ((BitVec.ofNat 64 p * 17#64 * 330282857#64) >>> ((40#64).toNat % 64)) * 3329#64 =
    BitVec.ofNat 64 ((p * 17) % 3329) := by
  have hp17 : p * 17 < 2 ^ 28 := by omega
  have hshrNat : (p * 17 * 330282857) >>> 40 = (p * 17) / 3329 :=
    kemExactBarrett40_quot_eq (p * 17) hp17
  have h1 : (BitVec.ofNat 64 p * 17#64).toNat = p * 17 := by
    rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
  have h2 : (BitVec.ofNat 64 p * 17#64 * 330282857#64).toNat = p * 17 * 330282857 := by
    rw [BitVec.toNat_mul, h1]; simp only [BitVec.toNat_ofNat]; omega
  have h3 : ((BitVec.ofNat 64 p * 17#64 * 330282857#64) >>> ((40#64).toNat % 64)).toNat = (p * 17) / 3329 := by
    rw [BitVec.toNat_ushiftRight, h2]; exact hshrNat
  have h4 : (((BitVec.ofNat 64 p * 17#64 * 330282857#64) >>> ((40#64).toNat % 64)) * 3329#64).toNat = (p * 17) / 3329 * 3329 := by
    rw [BitVec.toNat_mul, h3]; simp only [BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, h1, h4]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem kemFastBitRev7_bv (k : Nat) (hk : k < 128) :
    (((((((BitVec.ofNat 64 k &&& 1#64) <<< ((6#64).toNat % 64) |||
          ((BitVec.ofNat 64 k >>> ((1#64).toNat % 64)) &&& 1#64) <<< ((5#64).toNat % 64)) |||
         ((BitVec.ofNat 64 k >>> ((2#64).toNat % 64)) &&& 1#64) <<< ((4#64).toNat % 64)) |||
        ((BitVec.ofNat 64 k >>> ((3#64).toNat % 64)) &&& 1#64) <<< ((3#64).toNat % 64)) |||
       ((BitVec.ofNat 64 k >>> ((4#64).toNat % 64)) &&& 1#64) <<< ((2#64).toNat % 64)) |||
      ((BitVec.ofNat 64 k >>> ((5#64).toNat % 64)) &&& 1#64) <<< ((1#64).toNat % 64)) |||
     ((BitVec.ofNat 64 k >>> ((6#64).toNat % 64)) &&& 1#64)) <<< ((1#64).toNat % 64) =
    BitVec.ofNat 64 (2 * bitRev7 k) := by
  have hbr := bitRev7_lt_128 k
  apply BitVec.eq_of_toNat_eq
  have h0 : (k &&& 1) ≤ 1 := Nat.and_le_right
  have h1 : ((k >>> 1) &&& 1) ≤ 1 := Nat.and_le_right
  have h2 : ((k >>> 2) &&& 1) ≤ 1 := Nat.and_le_right
  have h3 : ((k >>> 3) &&& 1) ≤ 1 := Nat.and_le_right
  have h4 : ((k >>> 4) &&& 1) ≤ 1 := Nat.and_le_right
  have h5 : ((k >>> 5) &&& 1) ≤ 1 := Nat.and_le_right
  have h6 : ((k >>> 6) &&& 1) ≤ 1 := Nat.and_le_right
  have hsh0 : ((k &&& 1) <<< 6) < 2 ^ 64 := by simp [Nat.shiftLeft_eq]; omega
  have hsh1 : (((k >>> 1) &&& 1) <<< 5) < 2 ^ 64 := by simp [Nat.shiftLeft_eq]; omega
  have hsh2 : (((k >>> 2) &&& 1) <<< 4) < 2 ^ 64 := by simp [Nat.shiftLeft_eq]; omega
  have hsh3 : (((k >>> 3) &&& 1) <<< 3) < 2 ^ 64 := by simp [Nat.shiftLeft_eq]; omega
  have hsh4 : (((k >>> 4) &&& 1) <<< 2) < 2 ^ 64 := by simp [Nat.shiftLeft_eq]; omega
  have hsh5 : (((k >>> 5) &&& 1) <<< 1) < 2 ^ 64 := by simp [Nat.shiftLeft_eq]; omega
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_or,
    BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 3 < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 5 < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 6 < 2 ^ 64),
    Nat.mod_eq_of_lt hsh0, Nat.mod_eq_of_lt hsh1, Nat.mod_eq_of_lt hsh2,
    Nat.mod_eq_of_lt hsh3, Nat.mod_eq_of_lt hsh4, Nat.mod_eq_of_lt hsh5]
  change (bitRev7 k <<< 1) % 2 ^ 64 = (2 * bitRev7 k) % 2 ^ 64
  simp only [Nat.shiftLeft_eq]; congr 1; omega

/-- Exact FIPS 203 table-build safety + exactness + write-footprint theorem for `kemFastTableStmt`. -/
private theorem kemFastTableStmt_safe_and_exact
    (ctx io op arg : BitVec 64) (r w : List MemRange)
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 1024) w)
    (e : SlotEnv) (st : World) (hinv : KemFastInv ctx io op arg e) :
    SWStmtSafe [] r w kemFastTableStmt e st ∧
    let (e1, st1) := evalStoreWorldStmt [] kemFastTableStmt e st
    KemFastInv ctx io op arg e1 ∧
    e1 33 = 0#64 ∧
    MemPreservedOutside ctx 512 st.mem st1.mem ∧
    (∀ m : Nat, m < 128 →
      (readU16 st1.mem (ctx + BitVec.ofNat 64 (2 * m))).toNat = NobleMlKem1024Sem.powModQ 17 m) ∧
    (∀ k : Nat, k < 128 →
      (readU16 st1.mem (ctx + 256#64 + BitVec.ofNat 64 (2 * k))).toNat =
        NobleMlKem1024Sem.powModQ 17 (bitRev7 k)) := by
  have hpowLt : ∀ n : Nat, NobleMlKem1024Sem.powModQ 17 n < 3329 := by
    intro n; induction n with
    | zero => decide
    | succ n _ => simp [NobleMlKem1024Sem.powModQ]; exact Nat.mod_lt _ (by decide)
  unfold kemFastTableStmt
  rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
  have hs_p1 : SWStmtSafe [] r w (.copy 38 5) e st := trivial
  let e1a := updateSlot e 38 1#64
  have h1a : evalStoreWorldStmt [] (.copy 38 5) e st = (e1a, st) := by
    simp only [evalStoreWorldStmt, hinv.s5, e1a]
  have hs_p2 : SWStmtSafe [] r w (.copy 35 4) e1a st := trivial
  let e1b := updateSlot e1a 35 0#64
  have h1b : evalStoreWorldStmt [] (.copy 35 4) e1a st = (e1b, st) := by
    simp only [evalStoreWorldStmt, e1a, e1b, updateSlot_ne (by decide : (4 : Nat) ≠ 38), hinv.s4]
  have hinv1b : KemFastInv ctx io op arg e1b :=
    kemFastInv_update_ge33 (kemFastInv_update_ge33 hinv (by omega)) (by omega)
  let Inv1 : Nat → SlotEnv → World → Prop := fun k e0 st0 =>
    KemFastInv ctx io op arg e0 ∧
    e0 35 = BitVec.ofNat 64 (2 * k) ∧
    e0 38 = BitVec.ofNat 64 (NobleMlKem1024Sem.powModQ 17 k) ∧
    MemPreservedOutside ctx 512 st.mem st0.mem ∧
    (∀ m : Nat, m < k →
      (readU16 st0.mem (ctx + BitVec.ofNat 64 (2 * m))).toNat = NobleMlKem1024Sem.powModQ 17 m)
  have hloop1 := swForLoop_safe_and_inv 21 47 128 Inv1 kemFastTblL1Body r w
    (e := e1b) (st := st)
    (by rw [hinv1b.s21]; rfl) (by decide)
    ⟨kemFastInv_update_ge33 hinv1b (by omega),
     by simp only [e1b, e1a, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     by simp only [e1b, e1a, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, NobleMlKem1024Sem.powModQ],
     memPreservedOutside_refl ctx 512 st.mem, fun _ hm => by omega⟩
    (by
      intro k e0 st0 hk ⟨hi0, hjbo, ht, hpres, hpow⟩
      have hpk := hpowLt k
      unfold kemFastTblL1Body
      rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
      rw [swSafeList_store, evalSWList_store]
      simp only [hi0.s0, hjbo, ht, writeStoreWidth, StoreWidth.byteWidth]
      repeat (
        rw [swSafeList_binOp, evalSWList_binOp]
        simp only [evalScalarBinOp, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte,
          hi0.s0, hi0.s6, hi0.s17, hi0.s18, hi0.s26, hi0.s28, hjbo, ht])
      rw [swStmtListSafe_nil, evalSWStmtList_nil]
      dsimp only [Inv1]
      simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte]
      have hfit : (BitVec.ofNat 64 (2 * k)).toNat + 2 ≤ 1024 := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * k < 2 ^ 64)]; omega
      refine ⟨⟨⟨trivial, spanInRanges_sub_offset hctxW (by decide) (by decide) _ 2 (by decide) hfit⟩,
               trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, ?_⟩
      have hjboNext : BitVec.ofNat 64 (2 * k) + 2#64 = BitVec.ofNat 64 (2 * (k + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      refine ⟨kemFastInv_update_ge33 (kemFastInv_update_ge33 (kemFastInv_update_ge33 (kemFastInv_update_ge33 (kemFastInv_update_ge33 (kemFastInv_update_ge33 (kemFastInv_update_ge33 hi0 (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega),
        hjboNext, ?_,
        memPreservedOutside_trans hpres (writeU16_preserves_outside ctx 512 st0.mem (2 * k) (by omega) _), ?_⟩
      · simp only [NobleMlKem1024Sem.powModQ, NobleMlKem1024Sem.q]
        exact kemFastBarrettStep (NobleMlKem1024Sem.powModQ 17 k) hpk
      · intro m hm
        by_cases hmk : m = k
        · subst hmk
          rw [readU16_writeU16_same]
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
            Nat.mod_eq_of_lt (by omega : NobleMlKem1024Sem.powModQ 17 m < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : NobleMlKem1024Sem.powModQ 17 m < 2 ^ 16)]
        · rw [readU16_writeU16_off_ne ctx st0.mem (2 * m) (2 * k) (by omega) (by omega) (Or.inl (by omega))]
          exact hpow m (by omega))
  rcases hloop1 with ⟨hL1Safe, hi1, _, _, hpres1, hpow1⟩
  let r1 := evalStoreWorldStmt [] (.forLoop 21 47 kemFastTblL1Body) e1b st
  let e2a := updateSlot r1.1 35 0#64
  have h2a : evalStoreWorldStmt [] (.copy 35 4) r1.1 r1.2 = (e2a, r1.2) := by
    simp only [evalStoreWorldStmt, e2a]; rw [show r1.1 4 = 0#64 from hi1.s4]
  have hinv2a : KemFastInv ctx io op arg e2a := kemFastInv_update_ge33 hi1 (by omega)
  let brPure : List StoreWorldStmt := [
    .binOp .band 39 47 5, .binOp .shl 38 39 10,
    .binOp .shr 39 47 5, .binOp .band 39 39 5, .binOp .shl 39 39 9, .binOp .bor 38 38 39,
    .binOp .shr 39 47 6, .binOp .band 39 39 5, .binOp .shl 39 39 8, .binOp .bor 38 38 39,
    .binOp .shr 39 47 7, .binOp .band 39 39 5, .binOp .shl 39 39 7, .binOp .bor 38 38 39,
    .binOp .shr 39 47 8, .binOp .band 39 39 5, .binOp .shl 39 39 6, .binOp .bor 38 38 39,
    .binOp .shr 39 47 9, .binOp .band 39 39 5, .binOp .shl 39 39 5, .binOp .bor 38 38 39,
    .binOp .shr 39 47 10, .binOp .band 39 39 5, .binOp .bor 38 38 39,
    .binOp .shl 38 38 5]
  let brTail : List StoreWorldStmt := [
    .load .ram .u16 39 0 38, .store .ram .u16 30 35 39, .binOp .add 35 35 6]
  have hbrSplit : kemFastTblL2Body = seqSWStmts (brPure ++ brTail) := rfl
  have hbrPure_eval : ∀ (k : Nat) (e0 : SlotEnv) (st0 : World),
      k < 128 → KemFastInv ctx io op arg e0 → e0 47 = BitVec.ofNat 64 k → e0 35 = BitVec.ofNat 64 (2 * k) →
      swStmtListSafe r w brPure e0 st0 ∧
      (evalSWStmtList brPure e0 st0).2 = st0 ∧
      KemFastInv ctx io op arg (evalSWStmtList brPure e0 st0).1 ∧
      (evalSWStmtList brPure e0 st0).1 35 = BitVec.ofNat 64 (2 * k) ∧
      (evalSWStmtList brPure e0 st0).1 38 = BitVec.ofNat 64 (2 * bitRev7 k) := by
    intro k e0 st0 hk hi0 hkSlot hjbo
    have hnwInv : ∀ s ∈ kemInvSlots, brPure.all (fun st => swSlotNotWritten s st) = true :=
      fun s hs => (List.all_eq_true.mp (by decide : kemInvSlots.all (fun s => brPure.all (fun st => swSlotNotWritten s st)) = true)) s hs
    refine ⟨swStmtListSafe_of_pure r w brPure (by decide) e0 st0,
            evalSWStmtList_pure_mem brPure (by decide) e0 st0,
            kemFastInv_of_agree hi0 (fun s hs => evalSWStmtList_preserves_unwritten s brPure (hnwInv s hs) e0 st0),
            (evalSWStmtList_preserves_unwritten 35 brPure (by decide) e0 st0).trans hjbo, ?_⟩
    have h_e : (evalSWStmtList brPure e0 st0).1 38 =
        (((((((BitVec.ofNat 64 k &&& 1#64) <<< ((6#64).toNat % 64) |||
              ((BitVec.ofNat 64 k >>> ((1#64).toNat % 64)) &&& 1#64) <<< ((5#64).toNat % 64)) |||
             ((BitVec.ofNat 64 k >>> ((2#64).toNat % 64)) &&& 1#64) <<< ((4#64).toNat % 64)) |||
            ((BitVec.ofNat 64 k >>> ((3#64).toNat % 64)) &&& 1#64) <<< ((3#64).toNat % 64)) |||
           ((BitVec.ofNat 64 k >>> ((4#64).toNat % 64)) &&& 1#64) <<< ((2#64).toNat % 64)) |||
          ((BitVec.ofNat 64 k >>> ((5#64).toNat % 64)) &&& 1#64) <<< ((1#64).toNat % 64)) |||
         ((BitVec.ofNat 64 k >>> ((6#64).toNat % 64)) &&& 1#64)) <<< ((1#64).toNat % 64) := by
      dsimp only [brPure]
      repeat (
        rw [evalSWList_binOp]
        simp only [evalScalarBinOp, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte,
          hi0.s5, hi0.s6, hi0.s7, hi0.s8, hi0.s9, hi0.s10, hkSlot])
      rw [evalSWStmtList_nil]
      simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte]
    exact h_e.trans (kemFastBitRev7_bv k hk)
  let Inv2 : Nat → SlotEnv → World → Prop := fun k e0 st0 =>
    KemFastInv ctx io op arg e0 ∧
    e0 47 = BitVec.ofNat 64 k ∧
    e0 35 = BitVec.ofNat 64 (2 * k) ∧
    MemPreservedOutside ctx 512 st.mem st0.mem ∧
    (∀ m : Nat, m < 128 →
      (readU16 st0.mem (ctx + BitVec.ofNat 64 (2 * m))).toNat = NobleMlKem1024Sem.powModQ 17 m) ∧
    (∀ j : Nat, j < k →
      (readU16 st0.mem (ctx + 256#64 + BitVec.ofNat 64 (2 * j))).toNat =
        NobleMlKem1024Sem.powModQ 17 (bitRev7 j))
  have hloop2 := swForLoop_safe_and_inv 21 47 128 Inv2 kemFastTblL2Body r w
    (e := e2a) (st := r1.2)
    (by rw [hinv2a.s21]; rfl) (by decide)
    ⟨kemFastInv_update_ge33 hinv2a (by omega),
     by simp only [updateSlot_eq],
     by simp only [e2a, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     hpres1, hpow1, fun _ hj => by omega⟩
    (by
      intro k e0 st0 hk ⟨hi0, hkSlot, hjbo, hpres, hpow, hzeta⟩
      have hbrLt := bitRev7_lt_128 k
      rw [hbrSplit, swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq, swStmtListSafe_append, evalSWStmtList_append_proj]
      have hbrE := hbrPure_eval k e0 st0 hk hi0 hkSlot hjbo
      rcases hbr : evalSWStmtList brPure e0 st0 with ⟨eP, wP⟩
      rw [hbr] at hbrE; dsimp (config := { zeta := false }) only at hbrE
      obtain ⟨hPSafe, hPMem, hPInv, hP35, hP38⟩ := hbrE
      subst hPMem
      refine ⟨⟨hPSafe, ?_⟩, ?_⟩
      · dsimp only [brTail]
        rw [swSafeList_load]
        simp only [hPInv.s0, hP38, readLoadWidth, LoadWidth.byteWidth]
        rw [swSafeList_store]
        simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hPInv.s30, hP35, writeStoreWidth, StoreWidth.byteWidth]
        rw [swSafeList_binOp, swStmtListSafe_nil]
        have hfitR : (BitVec.ofNat 64 (2 * bitRev7 k)).toNat + 2 ≤ 1024 := by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * bitRev7 k < 2 ^ 64)]; omega
        have hfitW : 256 + (BitVec.ofNat 64 (2 * k)).toNat + 2 ≤ 1024 := by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * k < 2 ^ 64)]; omega
        exact ⟨⟨trivial, spanInRanges_sub_offset hctxR (by decide) (by decide) _ 2 (by decide) hfitR⟩,
               ⟨trivial, spanInRanges_ptrPlus_sub_offset hctxW (by decide) (by decide) 256 _ 2 (by decide) hfitW⟩,
               trivial, trivial⟩
      · dsimp only [brTail]
        rw [evalSWList_load]
        simp only [hPInv.s0, hP38, readLoadWidth]
        rw [evalSWList_store]
        simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hPInv.s30, hP35, writeStoreWidth]
        rw [evalSWList_binOp, evalSWStmtList_nil]
        dsimp only [Inv2]
        simp only [evalScalarBinOp, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hPInv.s6, hP35]
        have hkNext : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hjboNext : BitVec.ofNat 64 (2 * k) + 2#64 = BitVec.ofNat 64 (2 * (k + 1)) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have haddrEq : ctx + 256#64 + BitVec.ofNat 64 (2 * k) = ctx + BitVec.ofNat 64 (256 + 2 * k) :=
          bv64_add_ofNat_assoc ctx 256 (2 * k)
        refine ⟨kemFastInv_update_ge33 (kemFastInv_update_ge33 (kemFastInv_update_ge33 hPInv (by omega)) (by omega)) (by omega),
          hkNext, hjboNext, ?_, ?_, ?_⟩
        · rw [haddrEq]
          exact memPreservedOutside_trans hpres
            (writeU16_preserves_outside ctx 512 wP.mem (256 + 2 * k) (by omega) _)
        · intro m hm
          rw [haddrEq, readU16_writeU16_off_ne ctx wP.mem (2 * m) (256 + 2 * k) (by omega) (by omega) (Or.inl (by omega))]
          exact hpow m hm
        · intro j hj
          by_cases hjk : j = k
          · subst hjk
            rw [readU16_writeU16_same]
            have hv : (BitVec.extractLsb' 0 16 (BitVec.zeroExtend 64 (readU16 wP.mem (ctx + BitVec.ofNat 64 (2 * bitRev7 j))))).toNat =
                      (readU16 wP.mem (ctx + BitVec.ofNat 64 (2 * bitRev7 j))).toNat := by
              simp [BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (readU16 _ _).isLt]
            rw [hv]; exact hpow (bitRev7 j) hbrLt
          · rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc,
                readU16_writeU16_off_ne ctx wP.mem (256 + 2 * j) (256 + 2 * k) (by omega) (by omega) (Or.inl (by omega)),
                ← bv64_add_ofNat_assoc]
            exact hzeta j (by omega))
  rcases hloop2 with ⟨hL2Safe, hi2, _, _, hpres2, hpow2, hzeta2⟩
  rw [swStmtListSafe_cons, h1a, swStmtListSafe_cons, h1b, swStmtListSafe_cons]
  rw [evalSWStmtList_cons, h1a, evalSWStmtList_cons, h1b, evalSWStmtList_cons]
  dsimp only [r1] at h2a hL2Safe hi2 hpres2 hpow2 hzeta2
  rw [swStmtListSafe_cons, h2a, swStmtListSafe_cons, swStmtListSafe_cons, swStmtListSafe_nil]
  rw [evalSWStmtList_cons, h2a, evalSWStmtList_cons, evalSWStmtList_cons, evalSWStmtList_nil]
  refine ⟨⟨hs_p1, hs_p2, hL1Safe, trivial, hL2Safe, trivial, trivial⟩, ?_⟩
  simp only [evalSW_copy, updateSlot_eq, hi2.s4]
  exact ⟨kemFastInv_update_ge33 hi2 (by omega), trivial, hpres2, hpow2, hzeta2⟩

private theorem pow2_kem_stage_mul (s : Nat) (hs : s < 7) :
    2 ^ s * (4 * (128 / 2 ^ s)) = 512 ∧ 2 ^ s * (128 / 2 ^ s) = 128 ∧ 1 ≤ 128 / 2 ^ s := by
  match s with | 0|1|2|3|4|5|6 => decide | s+7 => omega

private theorem pow2_kem_intt_stage_mul (s : Nat) (hs : s < 7) :
    2 ^ (6 - s) * (8 * 2 ^ s) = 512 ∧
    2 ^ (7 - s) - 2 ^ (6 - s) = 2 ^ (6 - s) ∧
    2 ^ (7 - (s + 1)) = 2 ^ (6 - s) := by
  match s with | 0|1|2|3|4|5|6 => decide | s+7 => omega

/-- Safety + `%ctx`-preserving write-footprint (`MemPreservedOutside io 512`) for ML-KEM-1024 Forward NTT (`kemFastNttStmt`). -/
private theorem kemFastNttStmt_safe_and_footprint
    (ctx io op arg : BitVec 64) (r w : List MemRange)
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hioR : spanInRanges io (BitVec.ofNat 64 2048) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : KemFastInv ctx io op arg e) :
    SWStmtSafe [] r w kemFastNttStmt e st ∧
    let (e1, st1) := evalStoreWorldStmt [] kemFastNttStmt e st
    KemFastInv ctx io op arg e1 ∧
    e1 33 = 0#64 ∧
    MemPreservedOutside io 512 st.mem st1.mem := by
  unfold kemFastNttStmt
  rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
  let e1 := updateSlot e 43 2#64
  have h1 : evalStoreWorldStmt [] (.copy 43 6) e st = (e1, st) := by simp only [evalStoreWorldStmt, hinv.s6, e1]
  let e2 := updateSlot e1 42 128#64
  have h2 : evalStoreWorldStmt [] (.copy 42 21) e1 st = (e2, st) := by
    simp only [evalStoreWorldStmt, e1, e2, updateSlot_ne (by decide : (21 : Nat) ≠ 43), hinv.s21]
  have hinv2 : KemFastInv ctx io op arg e2 :=
    kemFastInv_update_ge33 (kemFastInv_update_ge33 hinv (by omega)) (by omega)
  let OuterInv : Nat → SlotEnv → World → Prop := fun s e0 st0 =>
    KemFastInv ctx io op arg e0 ∧
    e0 48 = BitVec.ofNat 64 s ∧
    e0 42 = BitVec.ofNat 64 (128 / 2 ^ s) ∧
    e0 43 = BitVec.ofNat 64 (2 * 2 ^ s) ∧
    MemPreservedOutside io 512 st.mem st0.mem
  have houter := swForLoop_safe_and_inv 11 48 7 OuterInv kemFastNttOutBody r w
    (e := e2) (st := st)
    (by rw [hinv2.s11]; rfl) (by decide)
    ⟨kemFastInv_update_ge33 hinv2 (by omega),
     by simp only [updateSlot_eq],
     by simp only [e2, e1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     by simp only [e2, e1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     memPreservedOutside_refl io 512 st.mem⟩
    (by
      intro s e0 st0 hs ⟨hi0, hsSlot, hlen0, hzi0, hpres0⟩
      have hsm := pow2_kem_stage_mul s hs
      have hlenLt : 128 / 2 ^ s ≤ 128 := Nat.div_le_self 128 _
      have hnbLt : 2 ^ s ≤ 64 := by match s with | 0|1|2|3|4|5|6 => decide | s+7 => omega
      unfold kemFastNttOutBody
      rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
      have hlenBoEq : BitVec.ofNat 64 (128 / 2 ^ s) <<< ((1#64).toNat % 64) = BitVec.ofNat 64 (2 * (128 / 2 ^ s)) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      have hstepBoEq : BitVec.ofNat 64 (128 / 2 ^ s) <<< ((2#64).toNat % 64) = BitVec.ofNat 64 (4 * (128 / 2 ^ s)) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      have hnbEq : 1#64 <<< ((BitVec.ofNat 64 s).toNat % 64) = BitVec.ofNat 64 (2 ^ s) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt (by omega : s < 64),
          Nat.mod_eq_of_lt (by omega : 2 ^ s < 2 ^ 64)]
      let eM1 := updateSlot e0 44 (BitVec.ofNat 64 (2 * (128 / 2 ^ s)))
      have hM1 : evalStoreWorldStmt [] (.binOp .shl 44 42 5) e0 st0 = (eM1, st0) := by
        simp only [evalStoreWorldStmt, evalScalarBinOp, hlen0, hi0.s5, hlenBoEq, eM1]
      let eM2 := updateSlot eM1 45 (BitVec.ofNat 64 (4 * (128 / 2 ^ s)))
      have hM2 : evalStoreWorldStmt [] (.binOp .shl 45 42 6) eM1 st0 = (eM2, st0) := by
        simp only [evalStoreWorldStmt, evalScalarBinOp, eM1, eM2, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlen0, hi0.s6, hstepBoEq]
      let eM3 := updateSlot eM2 46 (BitVec.ofNat 64 (2 ^ s))
      have hM3 : evalStoreWorldStmt [] (.binOp .shl 46 5 48) eM2 st0 = (eM3, st0) := by
        simp only [evalStoreWorldStmt, evalScalarBinOp, eM2, eM1, eM3, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hi0.s5, hsSlot, hnbEq]
      have hinvM3 : KemFastInv ctx io op arg eM3 :=
        kemFastInv_update_ge33 (kemFastInv_update_ge33 (kemFastInv_update_ge33 hi0 (by omega)) (by omega)) (by omega)
      let MidInv : Nat → SlotEnv → World → Prop := fun b em stm =>
        KemFastInv ctx io op arg em ∧
        em 48 = BitVec.ofNat 64 s ∧
        em 49 = BitVec.ofNat 64 b ∧
        em 42 = BitVec.ofNat 64 (128 / 2 ^ s) ∧
        em 44 = BitVec.ofNat 64 (2 * (128 / 2 ^ s)) ∧
        em 45 = BitVec.ofNat 64 (4 * (128 / 2 ^ s)) ∧
        em 46 = BitVec.ofNat 64 (2 ^ s) ∧
        em 43 = BitVec.ofNat 64 (2 * (2 ^ s + b)) ∧
        MemPreservedOutside io 512 st.mem stm.mem
      have hmid := swForLoop_safe_and_inv 46 49 (2 ^ s) MidInv kemFastNttMidBody r w
        (e := eM3) (st := st0)
        (by simp only [eM3, updateSlot_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ s < 2 ^ 64)])
        (by omega)
        ⟨kemFastInv_update_ge33 hinvM3 (by omega),
         by simp only [eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsSlot],
         by simp only [updateSlot_eq],
         by simp only [eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlen0],
         by simp only [eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
         by simp only [eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
         by simp only [eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
         by simp only [eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hzi0, Nat.add_zero],
         hpres0⟩
        (by
          intro b em stm hb ⟨him, hsM, hbM, hlenM, hlbM, hsbM, hnbM, hziM, hpresM⟩
          unfold kemFastNttMidBody
          rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
          have hziFit : 256 + (BitVec.ofNat 64 (2 * (2 ^ s + b))).toNat + 2 ≤ 1024 := by
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * (2 ^ s + b) < 2 ^ 64)]; omega
          have hziInc : BitVec.ofNat 64 (2 * (2 ^ s + b)) + 2#64 = BitVec.ofNat 64 (2 * (2 ^ s + (b + 1))) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hbStepLt : (b + 1) * (4 * (128 / 2 ^ s)) ≤ 512 := by
            calc (b + 1) * (4 * (128 / 2 ^ s)) ≤ 2 ^ s * (4 * (128 / 2 ^ s)) := Nat.mul_le_mul_right _ hb
              _ = 512 := hsm.1
          have hbStepEq : (b + 1) * (4 * (128 / 2 ^ s)) = b * (4 * (128 / 2 ^ s)) + 4 * (128 / 2 ^ s) :=
            Nat.succ_mul b _
          have hjbo0 : BitVec.ofNat 64 b * BitVec.ofNat 64 (4 * (128 / 2 ^ s)) =
                       BitVec.ofNat 64 (b * (4 * (128 / 2 ^ s))) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 4 * (128 / 2 ^ s) < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : b * (4 * (128 / 2 ^ s)) < 2 ^ 64)]
          have hjlbo0 : BitVec.ofNat 64 (b * (4 * (128 / 2 ^ s))) + BitVec.ofNat 64 (2 * (128 / 2 ^ s)) =
                        BitVec.ofNat 64 (b * (4 * (128 / 2 ^ s)) + 2 * (128 / 2 ^ s)) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : b * (4 * (128 / 2 ^ s)) < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * (128 / 2 ^ s) < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : b * (4 * (128 / 2 ^ s)) + 2 * (128 / 2 ^ s) < 2 ^ 64)]
          have hs_ld : SWStmtSafe [] r w (.load .ram .u16 41 30 43) em stm := by
            simp only [SWStmtSafe, him.s30, hziM, LoadWidth.byteWidth]
            exact ⟨trivial, spanInRanges_ptrPlus_sub_offset hctxR (by decide) (by decide) 256 _ 2 (by decide) hziFit⟩
          let eI1 := (evalStoreWorldStmt [] (.load .ram .u16 41 30 43) em stm).1
          have hI1_w : (evalStoreWorldStmt [] (.load .ram .u16 41 30 43) em stm).2 = stm := rfl
          let eI2 := updateSlot eI1 43 (BitVec.ofNat 64 (2 * (2 ^ s + (b + 1))))
          have hI2 : evalStoreWorldStmt [] (.binOp .add 43 43 6) eI1 stm = (eI2, stm) := by
            simp only [evalStoreWorldStmt, evalScalarBinOp, eI1, eI2, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hziM, him.s6, hziInc]
          let eI3 := updateSlot eI2 35 (BitVec.ofNat 64 (b * (4 * (128 / 2 ^ s))))
          have hI3 : evalStoreWorldStmt [] (.binOp .mul 35 49 45) eI2 stm = (eI3, stm) := by
            simp only [evalStoreWorldStmt, evalScalarBinOp, eI2, eI1, eI3, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hbM, hsbM, hjbo0]
          let eI4 := updateSlot eI3 36 (BitVec.ofNat 64 (b * (4 * (128 / 2 ^ s)) + 2 * (128 / 2 ^ s)))
          have hI4 : evalStoreWorldStmt [] (.binOp .add 36 35 44) eI3 stm = (eI4, stm) := by
            simp only [evalStoreWorldStmt, evalScalarBinOp, eI3, eI2, eI1, eI4, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlbM, hjlbo0]
          have hinvI4 : KemFastInv ctx io op arg eI4 :=
            kemFastInv_update_ge33 (kemFastInv_update_ge33 (kemFastInv_update_ge33
              (kemFastInv_update_ge33 him (by omega)) (by omega)) (by omega)) (by omega)
          let InInv : Nat → SlotEnv → World → Prop := fun j ei sti =>
            KemFastInv ctx io op arg ei ∧
            ei 35 = BitVec.ofNat 64 (b * (4 * (128 / 2 ^ s)) + 2 * j) ∧
            ei 36 = BitVec.ofNat 64 (b * (4 * (128 / 2 ^ s)) + 2 * (128 / 2 ^ s) + 2 * j) ∧
            ei 42 = BitVec.ofNat 64 (128 / 2 ^ s) ∧
            ei 43 = BitVec.ofNat 64 (2 * (2 ^ s + (b + 1))) ∧
            ei 44 = BitVec.ofNat 64 (2 * (128 / 2 ^ s)) ∧
            ei 45 = BitVec.ofNat 64 (4 * (128 / 2 ^ s)) ∧
            ei 46 = BitVec.ofNat 64 (2 ^ s) ∧
            ei 48 = BitVec.ofNat 64 s ∧
            ei 49 = BitVec.ofNat 64 b ∧
            MemPreservedOutside io 512 st.mem sti.mem
          have hinner := swForLoop_safe_and_inv 42 47 (128 / 2 ^ s) InInv kemFastNttInBody r w
            (e := eI4) (st := stm)
            (by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenM,
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 128 / 2 ^ s < 2 ^ 64)])
            (by omega)
            ⟨kemFastInv_update_ge33 hinvI4 (by omega),
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, Nat.mul_zero, Nat.add_zero],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, Nat.mul_zero, Nat.add_zero],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenM],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlbM],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsbM],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hnbM],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsM],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hbM],
             hpresM⟩
            (by
              intro j ei sti hj ⟨hii, hjboI, hjlboI, hlenI, hziI, hlbI, hsbI, hnbI, hsI, hbI, hpresI⟩
              unfold kemFastNttInBody
              rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq, swStmtListSafe_append, evalSWStmtList_append_proj]
              have hjboBound : b * (4 * (128 / 2 ^ s)) + 2 * j + 2 ≤ 512 := by omega
              have hjlboBound : b * (4 * (128 / 2 ^ s)) + 2 * (128 / 2 ^ s) + 2 * j + 2 ≤ 512 := by omega
              have hfitJ : (BitVec.ofNat 64 (b * (4 * (128 / 2 ^ s)) + 2 * j)).toNat + 2 ≤ 2048 := by
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b * (4 * (128 / 2 ^ s)) + 2 * j < 2 ^ 64)]; omega
              have hfitJL : (BitVec.ofNat 64 (b * (4 * (128 / 2 ^ s)) + 2 * (128 / 2 ^ s) + 2 * j)).toNat + 2 ≤ 2048 := by
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b * (4 * (128 / 2 ^ s)) + 2 * (128 / 2 ^ s) + 2 * j < 2 ^ 64)]; omega
              let keep := kemInvSlots ++ [35, 36, 42, 43, 44, 45, 46, 48, 49]
              have hcore := flatBody_safe_and_preserves r w io 512 keep kemFastNttInCore (by decide) ei ei sti
                (fun _ _ => rfl)
                (by
                  intro lw dst base idx hmem
                  simp only [kemFastNttInCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h
                  · rw [hii.s1, hjboI]; exact spanInRanges_sub_offset hioR (by decide) (by decide) _ 2 (by decide) hfitJ
                  · rw [hii.s1, hjlboI]; exact spanInRanges_sub_offset hioR (by decide) (by decide) _ 2 (by decide) hfitJL)
                (by
                  intro sw base idx val hmem
                  simp only [kemFastNttInCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h
                  · rw [hii.s1, hjlboI]
                    exact ⟨spanInRanges_sub_offset hioW (by decide) (by decide) _ 2 (by decide) hfitJL,
                           fun m v => writeU16_preserves_outside io 512 m _ hjlboBound _⟩
                  · rw [hii.s1, hjboI]
                    exact ⟨spanInRanges_sub_offset hioW (by decide) (by decide) _ 2 (by decide) hfitJ,
                           fun m v => writeU16_preserves_outside io 512 m _ hjboBound _⟩)
              rcases hC : evalSWStmtList kemFastNttInCore ei sti with ⟨eC, wC⟩
              rw [hC] at hcore; dsimp (config := { zeta := false }) only at hcore
              rcases hcore with ⟨hCSafe, hCPres, hCAg⟩
              have hInvC : KemFastInv ctx io op arg eC :=
                kemFastInv_of_agree hii (fun k hk => hCAg k (List.mem_append_left _ hk))
              have hK : ∀ k ∈ ([35, 36, 42, 43, 44, 45, 46, 48, 49] : List Nat), eC k = ei k :=
                fun k hk => hCAg k (List.mem_append_right _ hk)
              have hTailSafe : swStmtListSafe r w kemFastNttInTail eC wC :=
                swStmtListSafe_of_pure r w kemFastNttInTail (by decide) eC wC
              have hTailMem : (evalSWStmtList kemFastNttInTail eC wC).2 = wC :=
                evalSWStmtList_pure_mem kemFastNttInTail (by decide) eC wC
              refine ⟨⟨hCSafe, hTailSafe⟩, ?_⟩
              rw [hTailMem]
              dsimp only [InInv]
              simp only [kemFastNttInTail, evalSWList_binOp, evalSWList_copy, evalSWList_load, evalSWList_store, evalSWStmtList_nil, evalScalarBinOp,
                updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hInvC.s6, hK 35 (by decide), hK 36 (by decide),
                hK 42 (by decide), hK 43 (by decide), hK 44 (by decide), hK 45 (by decide), hK 46 (by decide),
                hK 48 (by decide), hK 49 (by decide), hjboI, hjlboI, hlenI, hziI, hlbI, hsbI, hnbI, hsI, hbI]
              have hjboNext : BitVec.ofNat 64 (b * (4 * (128 / 2 ^ s)) + 2 * j) + 2#64 =
                              BitVec.ofNat 64 (b * (4 * (128 / 2 ^ s)) + 2 * (j + 1)) := by
                apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              have hjlboNext : BitVec.ofNat 64 (b * (4 * (128 / 2 ^ s)) + 2 * (128 / 2 ^ s) + 2 * j) + 2#64 =
                               BitVec.ofNat 64 (b * (4 * (128 / 2 ^ s)) + 2 * (128 / 2 ^ s) + 2 * (j + 1)) := by
                apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              exact ⟨kemFastInv_update_ge33 (kemFastInv_update_ge33 (kemFastInv_update_ge33 hInvC (by omega)) (by omega)) (by omega),
                     hjboNext, hjlboNext, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
                     memPreservedOutside_trans hpresI hCPres⟩)
          rcases hinner with ⟨hInSafe, hiEnd, _, _, hlenE, hziE, hlbE, hsbE, hnbE, hsE, _, hpresE⟩
          rw [swStmtListSafe_cons, hI1_w, swStmtListSafe_cons, hI2, swStmtListSafe_cons, hI3,
              swStmtListSafe_cons, hI4, swStmtListSafe_cons, swStmtListSafe_nil]
          rw [evalSWStmtList_cons, hI1_w, evalSWStmtList_cons, hI2, evalSWStmtList_cons, hI3,
              evalSWStmtList_cons, hI4, evalSWStmtList_cons, evalSWStmtList_nil]

          have hbNext : BitVec.ofNat 64 b + 1#64 = BitVec.ofNat 64 (b + 1) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          refine ⟨⟨hs_ld, trivial, trivial, trivial, hInSafe, trivial⟩, ?_⟩
          exact ⟨kemFastInv_update_ge33 hiEnd (by omega),
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsE],
                 by simp only [updateSlot_eq, hbNext],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlbE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsbE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hnbE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hziE], hpresE⟩)
      rcases hmid with ⟨hMidSafe, hiM, hsM, _, hlenM, _, _, _, hziM, hpresM⟩
      rw [swStmtListSafe_cons, hM1, swStmtListSafe_cons, hM2, swStmtListSafe_cons, hM3,
          swStmtListSafe_cons, swStmtListSafe_cons, swStmtListSafe_nil]
      rw [evalSWStmtList_cons, hM1, evalSWStmtList_cons, hM2, evalSWStmtList_cons, hM3,
          evalSWStmtList_cons, evalSWStmtList_cons, evalSWStmtList_nil]

      refine ⟨⟨trivial, trivial, trivial, hMidSafe, trivial, trivial⟩, ?_⟩
      have hsNext : BitVec.ofNat 64 s + 1#64 = BitVec.ofNat 64 (s + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hlenNext : BitVec.ofNat 64 (128 / 2 ^ s) >>> ((1#64).toNat % 64) = BitVec.ofNat 64 (128 / 2 ^ (s + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 128 / 2 ^ s < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 1 < 64),
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self 128 _) (by decide) : 128 / 2 ^ (s + 1) < 2 ^ 64),
          Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.pow_succ, Nat.div_div_eq_div_mul]
        exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self 128 _) (by decide))).symm
      have hziNext : 2 * (2 ^ s + 2 ^ s) = 2 * 2 ^ (s + 1) := by rw [Nat.pow_succ]; omega
      dsimp only [OuterInv]
      simp only [evalSW_binOp, evalScalarBinOp, hiM.s5, hlenM, hlenNext]
      exact ⟨kemFastInv_update_ge33 (kemFastInv_update_ge33 hiM (by omega)) (by omega),
             by simp only [updateSlot_eq, hsNext],
             by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
             by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hziM, hziNext], hpresM⟩)
  rcases houter with ⟨hOSafe, hiEnd, _, _, _, hpresEnd⟩
  rw [swStmtListSafe_cons, h1, swStmtListSafe_cons, h2, swStmtListSafe_cons, swStmtListSafe_cons, swStmtListSafe_nil]
  rw [evalSWStmtList_cons, h1, evalSWStmtList_cons, h2, evalSWStmtList_cons, evalSWStmtList_cons, evalSWStmtList_nil]
  refine ⟨⟨trivial, trivial, hOSafe, trivial, trivial⟩, ?_⟩
  simp only [evalSW_copy, updateSlot_eq, hiEnd.s4]
  exact ⟨kemFastInv_update_ge33 hiEnd (by omega), trivial, hpresEnd⟩

/-- Safety + `%ctx`-preserving write-footprint (`MemPreservedOutside io 512`) for ML-KEM-1024 Inverse NTT (`kemFastInttStmt`). -/
private theorem kemFastInttStmt_safe_and_footprint
    (ctx io op arg : BitVec 64) (r w : List MemRange)
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hioR : spanInRanges io (BitVec.ofNat 64 2048) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : KemFastInv ctx io op arg e) :
    SWStmtSafe [] r w kemFastInttStmt e st ∧
    let (e1, st1) := evalStoreWorldStmt [] kemFastInttStmt e st
    KemFastInv ctx io op arg e1 ∧
    e1 33 = 0#64 ∧
    MemPreservedOutside io 512 st.mem st1.mem := by
  unfold kemFastInttStmt
  rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
  have hziInit : 127#64 <<< ((1#64).toNat % 64) = BitVec.ofNat 64 (2 * (2 ^ (7 - 0) - 1)) := by decide
  let e1 := updateSlot e 43 127#64
  have h1 : evalStoreWorldStmt [] (.copy 43 20) e st = (e1, st) := by simp only [evalStoreWorldStmt, hinv.s20, e1]
  let e2 := updateSlot e1 43 (BitVec.ofNat 64 (2 * (2 ^ (7 - 0) - 1)))
  have h2 : evalStoreWorldStmt [] (.binOp .shl 43 43 5) e1 st = (e2, st) := by
    simp only [evalStoreWorldStmt, evalScalarBinOp, e1, e2, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hinv.s5, hziInit]
  let e3 := updateSlot e2 42 2#64
  have h3 : evalStoreWorldStmt [] (.copy 42 6) e2 st = (e3, st) := by
    simp only [evalStoreWorldStmt, e2, e1, e3, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hinv.s6]
  have hinv3 : KemFastInv ctx io op arg e3 :=
    kemFastInv_update_ge33 (kemFastInv_update_ge33 (kemFastInv_update_ge33 hinv (by omega)) (by omega)) (by omega)
  let OuterInv : Nat → SlotEnv → World → Prop := fun s e0 st0 =>
    KemFastInv ctx io op arg e0 ∧
    e0 48 = BitVec.ofNat 64 s ∧
    e0 42 = BitVec.ofNat 64 (2 * 2 ^ s) ∧
    e0 43 = BitVec.ofNat 64 (2 * (2 ^ (7 - s) - 1)) ∧
    MemPreservedOutside io 512 st.mem st0.mem
  have houter := swForLoop_safe_and_inv 11 48 7 OuterInv kemFastInttOutBody r w
    (e := e3) (st := st)
    (by rw [hinv3.s11]; rfl) (by decide)
    ⟨kemFastInv_update_ge33 hinv3 (by omega),
     by simp only [updateSlot_eq],
     by simp only [e3, e2, e1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     by simp only [e3, e2, e1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     memPreservedOutside_refl io 512 st.mem⟩
    (by
      intro s e0 st0 hs ⟨hi0, hsSlot, hlen0, hzi0, hpres0⟩
      have hsm := pow2_kem_intt_stage_mul s hs
      have hlenLt : 2 * 2 ^ s ≤ 128 := by match s with | 0|1|2|3|4|5|6 => decide | s+7 => omega
      have hnbLt : 2 ^ (6 - s) ≤ 64 := by match s with | 0|1|2|3|4|5|6 => decide | s+7 => omega
      have hziLt : 2 ^ (7 - s) - 1 ≤ 127 := by match s with | 0|1|2|3|4|5|6 => decide | s+7 => omega
      unfold kemFastInttOutBody
      rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
      have hlenBoEq : BitVec.ofNat 64 (2 * 2 ^ s) <<< ((1#64).toNat % 64) = BitVec.ofNat 64 (4 * 2 ^ s) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      have hstepBoEq : BitVec.ofNat 64 (2 * 2 ^ s) <<< ((2#64).toNat % 64) = BitVec.ofNat 64 (8 * 2 ^ s) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      have hsubEq : 6#64 - BitVec.ofNat 64 s = BitVec.ofNat 64 (6 - s) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hnbEq : 1#64 <<< ((BitVec.ofNat 64 (6 - s)).toNat % 64) = BitVec.ofNat 64 (2 ^ (6 - s)) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega : 6 - s < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 6 - s < 64),
          Nat.mod_eq_of_lt (by omega : 2 ^ (6 - s) < 2 ^ 64)]
      let eM1 := updateSlot e0 44 (BitVec.ofNat 64 (4 * 2 ^ s))
      have hM1 : evalStoreWorldStmt [] (.binOp .shl 44 42 5) e0 st0 = (eM1, st0) := by
        simp only [evalStoreWorldStmt, evalScalarBinOp, hlen0, hi0.s5, hlenBoEq, eM1]
      let eM2 := updateSlot eM1 45 (BitVec.ofNat 64 (8 * 2 ^ s))
      have hM2 : evalStoreWorldStmt [] (.binOp .shl 45 42 6) eM1 st0 = (eM2, st0) := by
        simp only [evalStoreWorldStmt, evalScalarBinOp, eM1, eM2, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlen0, hi0.s6, hstepBoEq]
      let eM3 := updateSlot eM2 39 (BitVec.ofNat 64 (6 - s))
      have hM3 : evalStoreWorldStmt [] (.binOp .sub 39 10 48) eM2 st0 = (eM3, st0) := by
        simp only [evalStoreWorldStmt, evalScalarBinOp, eM2, eM1, eM3, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hi0.s10, hsSlot, hsubEq]
      let eM4 := updateSlot eM3 46 (BitVec.ofNat 64 (2 ^ (6 - s)))
      have hM4 : evalStoreWorldStmt [] (.binOp .shl 46 5 39) eM3 st0 = (eM4, st0) := by
        simp only [evalStoreWorldStmt, evalScalarBinOp, eM3, eM2, eM1, eM4, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hi0.s5, hnbEq]
      have hinvM4 : KemFastInv ctx io op arg eM4 :=
        kemFastInv_update_ge33 (kemFastInv_update_ge33 (kemFastInv_update_ge33
          (kemFastInv_update_ge33 hi0 (by omega)) (by omega)) (by omega)) (by omega)
      let MidInv : Nat → SlotEnv → World → Prop := fun b em stm =>
        KemFastInv ctx io op arg em ∧
        em 48 = BitVec.ofNat 64 s ∧
        em 49 = BitVec.ofNat 64 b ∧
        em 42 = BitVec.ofNat 64 (2 * 2 ^ s) ∧
        em 44 = BitVec.ofNat 64 (4 * 2 ^ s) ∧
        em 45 = BitVec.ofNat 64 (8 * 2 ^ s) ∧
        em 46 = BitVec.ofNat 64 (2 ^ (6 - s)) ∧
        em 43 = BitVec.ofNat 64 (2 * (2 ^ (7 - s) - 1 - b)) ∧
        MemPreservedOutside io 512 st.mem stm.mem
      have hmid := swForLoop_safe_and_inv 46 49 (2 ^ (6 - s)) MidInv kemFastInttMidBody r w
        (e := eM4) (st := st0)
        (by simp only [eM4, updateSlot_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ (6 - s) < 2 ^ 64)])
        (by omega)
        ⟨kemFastInv_update_ge33 hinvM4 (by omega),
         by simp only [eM4, eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsSlot],
         by simp only [updateSlot_eq],
         by simp only [eM4, eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlen0],
         by simp only [eM4, eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
         by simp only [eM4, eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
         by simp only [eM4, eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
         by simp only [eM4, eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hzi0, Nat.sub_zero],
         hpres0⟩
        (by
          intro b em stm hb ⟨him, hsM, hbM, hlenM, hlbM, hsbM, hnbM, hziM, hpresM⟩
          unfold kemFastInttMidBody
          rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
          have hziFit : 256 + (BitVec.ofNat 64 (2 * (2 ^ (7 - s) - 1 - b))).toNat + 2 ≤ 1024 := by
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * (2 ^ (7 - s) - 1 - b) < 2 ^ 64)]; omega
          have hziDec : BitVec.ofNat 64 (2 * (2 ^ (7 - s) - 1 - b)) - 2#64 =
                        BitVec.ofNat 64 (2 * (2 ^ (7 - s) - 1 - (b + 1))) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          have hbStepLt : (b + 1) * (8 * 2 ^ s) ≤ 512 := by
            calc (b + 1) * (8 * 2 ^ s) ≤ 2 ^ (6 - s) * (8 * 2 ^ s) := Nat.mul_le_mul_right _ hb
              _ = 512 := hsm.1
          have hbStepEq : (b + 1) * (8 * 2 ^ s) = b * (8 * 2 ^ s) + 8 * 2 ^ s := Nat.succ_mul b _
          have hjbo0 : BitVec.ofNat 64 b * BitVec.ofNat 64 (8 * 2 ^ s) = BitVec.ofNat 64 (b * (8 * 2 ^ s)) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * 2 ^ s < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : b * (8 * 2 ^ s) < 2 ^ 64)]
          have hjlbo0 : BitVec.ofNat 64 (b * (8 * 2 ^ s)) + BitVec.ofNat 64 (4 * 2 ^ s) =
                        BitVec.ofNat 64 (b * (8 * 2 ^ s) + 4 * 2 ^ s) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : b * (8 * 2 ^ s) < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 4 * 2 ^ s < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : b * (8 * 2 ^ s) + 4 * 2 ^ s < 2 ^ 64)]
          have hs_ld : SWStmtSafe [] r w (.load .ram .u16 41 30 43) em stm := by
            simp only [SWStmtSafe, him.s30, hziM, LoadWidth.byteWidth]
            exact ⟨trivial, spanInRanges_ptrPlus_sub_offset hctxR (by decide) (by decide) 256 _ 2 (by decide) hziFit⟩
          let eI1 := (evalStoreWorldStmt [] (.load .ram .u16 41 30 43) em stm).1
          have hI1_w : (evalStoreWorldStmt [] (.load .ram .u16 41 30 43) em stm).2 = stm := rfl
          let eI2 := updateSlot eI1 43 (BitVec.ofNat 64 (2 * (2 ^ (7 - s) - 1 - (b + 1))))
          have hI2 : evalStoreWorldStmt [] (.binOp .sub 43 43 6) eI1 stm = (eI2, stm) := by
            simp only [evalStoreWorldStmt, evalScalarBinOp, eI1, eI2, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hziM, him.s6, hziDec]
          let eI3 := updateSlot eI2 35 (BitVec.ofNat 64 (b * (8 * 2 ^ s)))
          have hI3 : evalStoreWorldStmt [] (.binOp .mul 35 49 45) eI2 stm = (eI3, stm) := by
            simp only [evalStoreWorldStmt, evalScalarBinOp, eI2, eI1, eI3, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hbM, hsbM, hjbo0]
          let eI4 := updateSlot eI3 36 (BitVec.ofNat 64 (b * (8 * 2 ^ s) + 4 * 2 ^ s))
          have hI4 : evalStoreWorldStmt [] (.binOp .add 36 35 44) eI3 stm = (eI4, stm) := by
            simp only [evalStoreWorldStmt, evalScalarBinOp, eI3, eI2, eI1, eI4, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlbM, hjlbo0]
          have hinvI4 : KemFastInv ctx io op arg eI4 :=
            kemFastInv_update_ge33 (kemFastInv_update_ge33 (kemFastInv_update_ge33
              (kemFastInv_update_ge33 him (by omega)) (by omega)) (by omega)) (by omega)
          let InInv : Nat → SlotEnv → World → Prop := fun j ei sti =>
            KemFastInv ctx io op arg ei ∧
            ei 35 = BitVec.ofNat 64 (b * (8 * 2 ^ s) + 2 * j) ∧
            ei 36 = BitVec.ofNat 64 (b * (8 * 2 ^ s) + 4 * 2 ^ s + 2 * j) ∧
            ei 42 = BitVec.ofNat 64 (2 * 2 ^ s) ∧
            ei 43 = BitVec.ofNat 64 (2 * (2 ^ (7 - s) - 1 - (b + 1))) ∧
            ei 44 = BitVec.ofNat 64 (4 * 2 ^ s) ∧
            ei 45 = BitVec.ofNat 64 (8 * 2 ^ s) ∧
            ei 46 = BitVec.ofNat 64 (2 ^ (6 - s)) ∧
            ei 48 = BitVec.ofNat 64 s ∧
            ei 49 = BitVec.ofNat 64 b ∧
            MemPreservedOutside io 512 st.mem sti.mem
          have hinner := swForLoop_safe_and_inv 42 47 (2 * 2 ^ s) InInv kemFastInttInBody r w
            (e := eI4) (st := stm)
            (by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenM,
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * 2 ^ s < 2 ^ 64)])
            (by omega)
            ⟨kemFastInv_update_ge33 hinvI4 (by omega),
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, Nat.mul_zero, Nat.add_zero],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, Nat.mul_zero, Nat.add_zero],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenM],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlbM],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsbM],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hnbM],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsM],
             by simp only [eI4, eI3, eI2, eI1, evalStoreWorldStmt, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hbM],
             hpresM⟩
            (by
              intro j ei sti hj ⟨hii, hjboI, hjlboI, hlenI, hziI, hlbI, hsbI, hnbI, hsI, hbI, hpresI⟩
              unfold kemFastInttInBody
              rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq, swStmtListSafe_append, evalSWStmtList_append_proj]
              have hjboBound : b * (8 * 2 ^ s) + 2 * j + 2 ≤ 512 := by omega
              have hjlboBound : b * (8 * 2 ^ s) + 4 * 2 ^ s + 2 * j + 2 ≤ 512 := by omega
              have hfitJ : (BitVec.ofNat 64 (b * (8 * 2 ^ s) + 2 * j)).toNat + 2 ≤ 2048 := by
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b * (8 * 2 ^ s) + 2 * j < 2 ^ 64)]; omega
              have hfitJL : (BitVec.ofNat 64 (b * (8 * 2 ^ s) + 4 * 2 ^ s + 2 * j)).toNat + 2 ≤ 2048 := by
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b * (8 * 2 ^ s) + 4 * 2 ^ s + 2 * j < 2 ^ 64)]; omega
              let keep := kemInvSlots ++ [35, 36, 42, 43, 44, 45, 46, 48, 49]
              have hcore := flatBody_safe_and_preserves r w io 512 keep kemFastInttInCore (by decide) ei ei sti
                (fun _ _ => rfl)
                (by
                  intro lw dst base idx hmem
                  simp only [kemFastInttInCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h
                  · rw [hii.s1, hjboI]; exact spanInRanges_sub_offset hioR (by decide) (by decide) _ 2 (by decide) hfitJ
                  · rw [hii.s1, hjlboI]; exact spanInRanges_sub_offset hioR (by decide) (by decide) _ 2 (by decide) hfitJL)
                (by
                  intro sw base idx val hmem
                  simp only [kemFastInttInCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h
                  · rw [hii.s1, hjboI]
                    exact ⟨spanInRanges_sub_offset hioW (by decide) (by decide) _ 2 (by decide) hfitJ,
                           fun m v => writeU16_preserves_outside io 512 m _ hjboBound _⟩
                  · rw [hii.s1, hjlboI]
                    exact ⟨spanInRanges_sub_offset hioW (by decide) (by decide) _ 2 (by decide) hfitJL,
                           fun m v => writeU16_preserves_outside io 512 m _ hjlboBound _⟩)
              rcases hC : evalSWStmtList kemFastInttInCore ei sti with ⟨eC, wC⟩
              rw [hC] at hcore; dsimp (config := { zeta := false }) only at hcore
              rcases hcore with ⟨hCSafe, hCPres, hCAg⟩
              have hInvC : KemFastInv ctx io op arg eC :=
                kemFastInv_of_agree hii (fun k hk => hCAg k (List.mem_append_left _ hk))
              have hK : ∀ k ∈ ([35, 36, 42, 43, 44, 45, 46, 48, 49] : List Nat), eC k = ei k :=
                fun k hk => hCAg k (List.mem_append_right _ hk)
              have hTailSafe : swStmtListSafe r w kemFastInttInTail eC wC :=
                swStmtListSafe_of_pure r w kemFastInttInTail (by decide) eC wC
              have hTailMem : (evalSWStmtList kemFastInttInTail eC wC).2 = wC :=
                evalSWStmtList_pure_mem kemFastInttInTail (by decide) eC wC
              refine ⟨⟨hCSafe, hTailSafe⟩, ?_⟩
              rw [hTailMem]
              dsimp only [InInv]
              simp only [kemFastInttInTail, evalSWList_binOp, evalSWList_copy, evalSWList_load, evalSWList_store, evalSWStmtList_nil, evalScalarBinOp,
                updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hInvC.s6, hK 35 (by decide), hK 36 (by decide),
                hK 42 (by decide), hK 43 (by decide), hK 44 (by decide), hK 45 (by decide), hK 46 (by decide),
                hK 48 (by decide), hK 49 (by decide), hjboI, hjlboI, hlenI, hziI, hlbI, hsbI, hnbI, hsI, hbI]
              have hjboNext : BitVec.ofNat 64 (b * (8 * 2 ^ s) + 2 * j) + 2#64 =
                              BitVec.ofNat 64 (b * (8 * 2 ^ s) + 2 * (j + 1)) := by
                apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              have hjlboNext : BitVec.ofNat 64 (b * (8 * 2 ^ s) + 4 * 2 ^ s + 2 * j) + 2#64 =
                               BitVec.ofNat 64 (b * (8 * 2 ^ s) + 4 * 2 ^ s + 2 * (j + 1)) := by
                apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              exact ⟨kemFastInv_update_ge33 (kemFastInv_update_ge33 (kemFastInv_update_ge33 hInvC (by omega)) (by omega)) (by omega),
                     hjboNext, hjlboNext, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
                     memPreservedOutside_trans hpresI hCPres⟩)
          rcases hinner with ⟨hInSafe, hiEnd, _, _, hlenE, hziE, hlbE, hsbE, hnbE, hsE, _, hpresE⟩
          rw [swStmtListSafe_cons, hI1_w, swStmtListSafe_cons, hI2, swStmtListSafe_cons, hI3,
              swStmtListSafe_cons, hI4, swStmtListSafe_cons, swStmtListSafe_nil]
          rw [evalSWStmtList_cons, hI1_w, evalSWStmtList_cons, hI2, evalSWStmtList_cons, hI3,
              evalSWStmtList_cons, hI4, evalSWStmtList_cons, evalSWStmtList_nil]

          have hbNext : BitVec.ofNat 64 b + 1#64 = BitVec.ofNat 64 (b + 1) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          refine ⟨⟨hs_ld, trivial, trivial, trivial, hInSafe, trivial⟩, ?_⟩
          exact ⟨kemFastInv_update_ge33 hiEnd (by omega),
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsE],
                 by simp only [updateSlot_eq, hbNext],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlbE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsbE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hnbE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hziE], hpresE⟩)
      rcases hmid with ⟨hMidSafe, hiM, hsM, _, hlenM, _, _, _, hziM, hpresM⟩
      rw [swStmtListSafe_cons, hM1, swStmtListSafe_cons, hM2, swStmtListSafe_cons, hM3, swStmtListSafe_cons, hM4,
          swStmtListSafe_cons, swStmtListSafe_cons, swStmtListSafe_nil]
      rw [evalSWStmtList_cons, hM1, evalSWStmtList_cons, hM2, evalSWStmtList_cons, hM3, evalSWStmtList_cons, hM4,
          evalSWStmtList_cons, evalSWStmtList_cons, evalSWStmtList_nil]

      refine ⟨⟨trivial, trivial, trivial, trivial, hMidSafe, trivial, trivial⟩, ?_⟩
      have hsNext : BitVec.ofNat 64 s + 1#64 = BitVec.ofNat 64 (s + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hlenNext : BitVec.ofNat 64 (2 * 2 ^ s) <<< ((1#64).toNat % 64) = BitVec.ofNat 64 (2 * 2 ^ (s + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_succ]; omega
      have hziNext : 2 * (2 ^ (7 - s) - 1 - 2 ^ (6 - s)) = 2 * (2 ^ (7 - (s + 1)) - 1) := by omega
      dsimp only [OuterInv]
      simp only [evalSW_binOp, evalScalarBinOp, hiM.s5, hlenM, hlenNext]
      exact ⟨kemFastInv_update_ge33 (kemFastInv_update_ge33 hiM (by omega)) (by omega),
             by simp only [updateSlot_eq, hsNext],
             by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
             by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hziM, hziNext], hpresM⟩)
  rcases houter with ⟨hOSafe, hiMid, _, _, _, hpresMid⟩
  let rOut := evalStoreWorldStmt [] (.forLoop 11 48 kemFastInttOutBody) e3 st
  let eSc0 := updateSlot rOut.1 35 0#64
  have hSc0 : evalStoreWorldStmt [] (.copy 35 4) rOut.1 rOut.2 = (eSc0, rOut.2) := by
    simp only [evalStoreWorldStmt, eSc0]; rw [show rOut.1 4 = 0#64 from hiMid.s4]
  have hinvSc0 : KemFastInv ctx io op arg eSc0 := kemFastInv_update_ge33 hiMid (by omega)
  let ScInv : Nat → SlotEnv → World → Prop := fun k es sts =>
    KemFastInv ctx io op arg es ∧
    es 35 = BitVec.ofNat 64 (2 * k) ∧
    MemPreservedOutside io 512 st.mem sts.mem
  have hsc := swForLoop_safe_and_inv 22 47 256 ScInv kemFastInttScaleBody r w
    (e := eSc0) (st := rOut.2)
    (by rw [hinvSc0.s22]; rfl) (by decide)
    ⟨kemFastInv_update_ge33 hinvSc0 (by omega),
     by simp only [eSc0, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte], hpresMid⟩
    (by
      intro k es sts hk ⟨his, hjboS, hpresS⟩
      unfold kemFastInttScaleBody
      rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq, swStmtListSafe_append, evalSWStmtList_append_proj]
      have hfitK : (BitVec.ofNat 64 (2 * k)).toNat + 2 ≤ 2048 := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * k < 2 ^ 64)]; omega
      let keep := kemInvSlots ++ [35]
      have hcore := flatBody_safe_and_preserves r w io 512 keep kemFastInttScaleCore (by decide) es es sts
        (fun _ _ => rfl)
        (by
          intro lw dst base idx hmem
          simp only [kemFastInttScaleCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h | h | h | h <;> cases h
          rw [his.s1, hjboS]; exact spanInRanges_sub_offset hioR (by decide) (by decide) _ 2 (by decide) hfitK)
        (by
          intro sw base idx val hmem
          simp only [kemFastInttScaleCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h | h | h | h <;> cases h
          rw [his.s1, hjboS]
          exact ⟨spanInRanges_sub_offset hioW (by decide) (by decide) _ 2 (by decide) hfitK,
                 fun m v => writeU16_preserves_outside io 512 m (2 * k) (by omega) _⟩)
      rcases hC : evalSWStmtList kemFastInttScaleCore es sts with ⟨eC, wC⟩
      rw [hC] at hcore; dsimp (config := { zeta := false }) only at hcore
      rcases hcore with ⟨hCSafe, hCPres, hCAg⟩
      have hInvC : KemFastInv ctx io op arg eC :=
        kemFastInv_of_agree his (fun s0 hs0 => hCAg s0 (List.mem_append_left _ hs0))
      have h35 : eC 35 = es 35 := hCAg 35 (by decide)
      have hTailSafe : swStmtListSafe r w kemFastInttScaleTail eC wC :=
        swStmtListSafe_of_pure r w kemFastInttScaleTail (by decide) eC wC
      have hTailMem : (evalSWStmtList kemFastInttScaleTail eC wC).2 = wC :=
        evalSWStmtList_pure_mem kemFastInttScaleTail (by decide) eC wC
      refine ⟨⟨hCSafe, hTailSafe⟩, ?_⟩
      rw [hTailMem]
      simp only [kemFastInttScaleTail, evalSWList_binOp, evalSWList_copy, evalSWList_load, evalSWList_store, evalSWStmtList_nil, evalScalarBinOp,
        updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hInvC.s6, h35, hjboS]
      have hjboNext : BitVec.ofNat 64 (2 * k) + 2#64 = BitVec.ofNat 64 (2 * (k + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      exact ⟨kemFastInv_update_ge33 (kemFastInv_update_ge33 hInvC (by omega)) (by omega),
             hjboNext, memPreservedOutside_trans hpresS hCPres⟩)
  rcases hsc with ⟨hScSafe, hiEnd, _, hpresEnd⟩
  rw [swStmtListSafe_cons, h1, swStmtListSafe_cons, h2, swStmtListSafe_cons, h3, swStmtListSafe_cons]
  rw [evalSWStmtList_cons, h1, evalSWStmtList_cons, h2, evalSWStmtList_cons, h3, evalSWStmtList_cons]
  dsimp only [rOut] at hSc0 hScSafe hiEnd hpresEnd
  rw [swStmtListSafe_cons, hSc0, swStmtListSafe_cons, swStmtListSafe_cons, swStmtListSafe_nil]
  rw [evalSWStmtList_cons, hSc0, evalSWStmtList_cons, evalSWStmtList_cons, evalSWStmtList_nil]
  refine ⟨⟨trivial, trivial, trivial, hOSafe, trivial, hScSafe, trivial, trivial⟩, ?_⟩
  simp only [evalSW_copy, updateSlot_eq, hiEnd.s4]
  exact ⟨kemFastInv_update_ge33 hiEnd (by omega), trivial, hpresEnd⟩

/-- Safety + `%ctx`-preserving write-footprint (`MemPreservedOutside io 1536`) for ML-KEM-1024 MultiplyNTTs (`kemFastMulStmt`). -/
private theorem kemFastMulStmt_safe_and_footprint
    (ctx io op arg : BitVec 64) (r w : List MemRange)
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 1024) r)
    (hioR : spanInRanges io (BitVec.ofNat 64 2048) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : KemFastInv ctx io op arg e) :
    SWStmtSafe [] r w kemFastMulStmt e st ∧
    let (e1, st1) := evalStoreWorldStmt [] kemFastMulStmt e st
    KemFastInv ctx io op arg e1 ∧
    e1 33 = 0#64 ∧
    MemPreservedOutside io 1536 st.mem st1.mem := by
  unfold kemFastMulStmt
  rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
  let e1 := updateSlot e 43 0#64
  have h1 : evalStoreWorldStmt [] (.copy 43 4) e st = (e1, st) := by simp only [evalStoreWorldStmt, hinv.s4, e1]
  let e2 := updateSlot e1 35 0#64
  have h2 : evalStoreWorldStmt [] (.copy 35 4) e1 st = (e2, st) := by
    simp only [evalStoreWorldStmt, e1, e2, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hinv.s4]
  let e3 := updateSlot e2 36 2#64
  have h3 : evalStoreWorldStmt [] (.copy 36 6) e2 st = (e3, st) := by
    simp only [evalStoreWorldStmt, e2, e1, e3, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hinv.s6]
  have hinv3 : KemFastInv ctx io op arg e3 :=
    kemFastInv_update_ge33 (kemFastInv_update_ge33 (kemFastInv_update_ge33 hinv (by omega)) (by omega)) (by omega)
  let MulInv : Nat → SlotEnv → World → Prop := fun k em stm =>
    KemFastInv ctx io op arg em ∧
    em 43 = BitVec.ofNat 64 (2 * k) ∧
    em 35 = BitVec.ofNat 64 (4 * k) ∧
    em 36 = BitVec.ofNat 64 (4 * k + 2) ∧
    MemPreservedOutside io 1536 st.mem stm.mem
  have hmul := swForLoop_safe_and_inv 21 47 128 MulInv kemFastMulBody r w
    (e := e3) (st := st)
    (by rw [hinv3.s21]; rfl) (by decide)
    ⟨kemFastInv_update_ge33 hinv3 (by omega),
     by simp only [e3, e2, e1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     by simp only [e3, e2, e1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     by simp only [e3, e2, e1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     memPreservedOutside_refl io 1536 st.mem⟩
    (by
      intro k em stm hk ⟨him, hziM, hjboM, hjlboM, hpresM⟩
      unfold kemFastMulBody
      rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq, swStmtListSafe_append, evalSWStmtList_append_proj,
          swStmtListSafe_append, evalSWStmtList_append_proj]
      have hfitZ : 256 + (BitVec.ofNat 64 (2 * k)).toNat + 2 ≤ 1024 := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * k < 2 ^ 64)]; omega
      have hfitJ : (BitVec.ofNat 64 (4 * k)).toNat + 2 ≤ 2048 := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64)]; omega
      have hfitJL : (BitVec.ofNat 64 (4 * k + 2)).toNat + 2 ≤ 2048 := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k + 2 < 2 ^ 64)]; omega
      have hfitGJ : 512 + (BitVec.ofNat 64 (4 * k)).toNat + 2 ≤ 2048 := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64)]; omega
      have hfitGJL : 512 + (BitVec.ofNat 64 (4 * k + 2)).toNat + 2 ≤ 2048 := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k + 2 < 2 ^ 64)]; omega
      have hfitOJ : 1024 + (BitVec.ofNat 64 (4 * k)).toNat + 2 ≤ 2048 := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64)]; omega
      have hfitOJL : 1024 + (BitVec.ofNat 64 (4 * k + 2)).toNat + 2 ≤ 2048 := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k + 2 < 2 ^ 64)]; omega
      have hHeadSafe : swStmtListSafe r w kemFastMulHead em stm := by
        simp only [kemFastMulHead, swSafeList_load, swSafeList_binOp, swStmtListSafe_nil, him.s30, hziM, LoadWidth.byteWidth]
        exact ⟨⟨trivial, spanInRanges_ptrPlus_sub_offset hctxR (by decide) (by decide) 256 _ 2 (by decide) hfitZ⟩, trivial, trivial⟩
      let eH := (evalSWStmtList kemFastMulHead em stm).1
      have hHeadMem : (evalSWStmtList kemFastMulHead em stm).2 = stm := rfl
      have hInvH : KemFastInv ctx io op arg eH :=
        kemFastInv_update_ge33 (kemFastInv_update_ge33 him (by omega)) (by omega)
      have hziNext : BitVec.ofNat 64 (2 * k) + 2#64 = BitVec.ofNat 64 (2 * (k + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hH35 : eH 35 = BitVec.ofNat 64 (4 * k) := by
        simp only [eH, kemFastMulHead, evalSWList_binOp, evalSWList_copy, evalSWList_load, evalSWList_store, evalSWStmtList_nil, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hjboM]
      have hH36 : eH 36 = BitVec.ofNat 64 (4 * k + 2) := by
        simp only [eH, kemFastMulHead, evalSWList_binOp, evalSWList_copy, evalSWList_load, evalSWList_store, evalSWStmtList_nil, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hjlboM]
      have hH43 : eH 43 = BitVec.ofNat 64 (2 * (k + 1)) := by
        simp only [eH, kemFastMulHead, evalSWList_binOp, evalSWList_copy, evalSWList_load, evalSWList_store, evalSWStmtList_nil, evalScalarBinOp, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, him.s6, hziM, hziNext]
      let keep := kemInvSlots ++ [35, 36, 43]
      have hcore := flatBody_safe_and_preserves r w io 1536 keep kemFastMulCore (by decide) eH eH stm
        (fun _ _ => rfl)
        (by
          intro lw dst base idx hmem
          simp only [kemFastMulCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h
          · rw [hInvH.s1, hH35]; exact spanInRanges_sub_offset hioR (by decide) (by decide) _ 2 (by decide) hfitJ
          · rw [hInvH.s1, hH36]; exact spanInRanges_sub_offset hioR (by decide) (by decide) _ 2 (by decide) hfitJL
          · rw [hInvH.s31, hH35]; exact spanInRanges_ptrPlus_sub_offset hioR (by decide) (by decide) 512 _ 2 (by decide) hfitGJ
          · rw [hInvH.s31, hH36]; exact spanInRanges_ptrPlus_sub_offset hioR (by decide) (by decide) 512 _ 2 (by decide) hfitGJL)
        (by
          intro sw base idx val hmem
          simp only [kemFastMulCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h
          · rw [hInvH.s32, hH35]
            refine ⟨spanInRanges_ptrPlus_sub_offset hioW (by decide) (by decide) 1024 _ 2 (by decide) hfitOJ, ?_⟩
            intro m v; rw [bv64_add_ofNat_assoc io 1024 (4 * k)]
            exact writeU16_preserves_outside io 1536 m (1024 + 4 * k) (by omega) _
          · rw [hInvH.s32, hH36]
            refine ⟨spanInRanges_ptrPlus_sub_offset hioW (by decide) (by decide) 1024 _ 2 (by decide) hfitOJL, ?_⟩
            intro m v; rw [bv64_add_ofNat_assoc io 1024 (4 * k + 2)]
            exact writeU16_preserves_outside io 1536 m (1024 + (4 * k + 2)) (by omega) _)
      rcases hC : evalSWStmtList kemFastMulCore eH stm with ⟨eC, wC⟩
      rw [hC] at hcore; dsimp (config := { zeta := false }) only at hcore
      rcases hcore with ⟨hCSafe, hCPres, hCAg⟩
      have hInvC : KemFastInv ctx io op arg eC :=
        kemFastInv_of_agree hInvH (fun s0 hs0 => hCAg s0 (List.mem_append_left _ hs0))
      have hC35 : eC 35 = BitVec.ofNat 64 (4 * k) := (hCAg 35 (by decide)).trans hH35
      have hC36 : eC 36 = BitVec.ofNat 64 (4 * k + 2) := (hCAg 36 (by decide)).trans hH36
      have hC43 : eC 43 = BitVec.ofNat 64 (2 * (k + 1)) := (hCAg 43 (by decide)).trans hH43
      have hTailSafe : swStmtListSafe r w kemFastMulTail eC wC :=
        swStmtListSafe_of_pure r w kemFastMulTail (by decide) eC wC
      have hTailMem : (evalSWStmtList kemFastMulTail eC wC).2 = wC :=
        evalSWStmtList_pure_mem kemFastMulTail (by decide) eC wC
      rw [evalSWStmtList_append_proj, hHeadMem]
      dsimp only [eH] at hCSafe hC hTailSafe hTailMem hInvC hC35 hC36 hC43 ⊢
      rw [hC]
      refine ⟨⟨⟨hHeadSafe, hCSafe⟩, hTailSafe⟩, ?_⟩
      rw [hTailMem]
      dsimp only [MulInv]
      simp only [kemFastMulTail, evalSWList_binOp, evalSWList_copy, evalSWList_load, evalSWList_store, evalSWStmtList_nil, evalScalarBinOp,
        updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hInvC.s8, hC35, hC36, hC43]
      have hjboNext : BitVec.ofNat 64 (4 * k) + 4#64 = BitVec.ofNat 64 (4 * (k + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hjlboNext : BitVec.ofNat 64 (4 * k + 2) + 4#64 = BitVec.ofNat 64 (4 * (k + 1) + 2) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      exact ⟨kemFastInv_update_ge33 (kemFastInv_update_ge33 (kemFastInv_update_ge33 hInvC (by omega)) (by omega)) (by omega),
             trivial, hjboNext, hjlboNext, memPreservedOutside_trans hpresM hCPres⟩)
  rcases hmul with ⟨hMSafe, hiEnd, _, _, _, hpresEnd⟩
  rw [swStmtListSafe_cons, h1, swStmtListSafe_cons, h2, swStmtListSafe_cons, h3,
      swStmtListSafe_cons, swStmtListSafe_cons, swStmtListSafe_nil]
  rw [evalSWStmtList_cons, h1, evalSWStmtList_cons, h2, evalSWStmtList_cons, h3,
      evalSWStmtList_cons, evalSWStmtList_cons, evalSWStmtList_nil]
  refine ⟨⟨trivial, trivial, trivial, hMSafe, trivial, trivial⟩, ?_⟩
  simp only [evalSW_copy, updateSlot_eq, hiEnd.s4]
  exact ⟨kemFastInv_update_ge33 hiEnd (by omega), trivial, hpresEnd⟩

private theorem kemFastEntryPre_spans (init : MemAbiInitState) (writable : List MemRange)
    (hpre : SWEntryPreSat mlkem1024NttFastEntryPre init writable) :
    spanInRanges init.rdi (BitVec.ofNat 64 1024) init.readable ∧
    spanInRanges init.rdi (BitVec.ofNat 64 1024) writable ∧
    spanInRanges init.rsi (BitVec.ofNat 64 2048) init.readable ∧
    spanInRanges init.rsi (BitVec.ofNat 64 2048) writable := by
  have h0 := hpre.2.1 (0, 1024) (by simp [mlkem1024NttFastEntryPre])
  have h1 := hpre.2.1 (1, 2048) (by simp [mlkem1024NttFastEntryPre])
  simp only [argAt4] at h0 h1
  exact ⟨h0.2.1, h0.2.2, h1.2.1, h1.2.2⟩

private theorem kemFastEntryPre_with_op_mem {init : MemAbiInitState} {writable : List MemRange}
    (hpre : SWEntryPreSat mlkem1024NttFastEntryPre init writable) (op' : BitVec 64) (mem' : Mem) :
    SWEntryPreSat mlkem1024NttFastEntryPre { init with rdx := op', mem0 := mem' } writable := by
  obtain ⟨_, hwc, _, _, _⟩ := hpre
  refine ⟨fun p hp => by simp [mlkem1024NttFastEntryPre] at hp,
          fun p hp => ?_,
          fun p hp => by simp [mlkem1024NttFastEntryPre] at hp,
          fun p hp => by simp [mlkem1024NttFastEntryPre] at hp,
          fun p hp => by simp [mlkem1024NttFastEntryPre] at hp⟩
  simp only [mlkem1024NttFastEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact hwc (0, 1024) (by simp [mlkem1024NttFastEntryPre])
  · exact hwc (1, 2048) (by simp [mlkem1024NttFastEntryPre])

private theorem kemFastCond_preserves_inv (ctx io op arg : BitVec 64)
    (ss : List StoreWorldStmt) (hp : ss.all isPureArithStmt = true)
    (hinvNw : kemInvSlots.all (fun s => ss.all (fun st => swSlotNotWritten s st)) = true)
    (e : SlotEnv) (st : World) (hinv : KemFastInv ctx io op arg e) :
    (evalSWStmtList ss e st).2 = st ∧ KemFastInv ctx io op arg (evalSWStmtList ss e st).1 :=
  ⟨evalSWStmtList_pure_mem ss hp e st,
   kemFastInv_of_agree hinv (fun k hk =>
     evalSWStmtList_preserves_unwritten k ss ((List.all_eq_true.mp hinvNw) k hk) e st)⟩

private theorem swStmtSafe_ifNz_nop_inv {ctx io op arg : BitVec 64} {r w : List MemRange}
    {cond : Nat} {t : StoreWorldStmt} {e : SlotEnv} {st : World}
    (ht : SWStmtSafe [] r w t e st)
    (hinv : KemFastInv ctx io op arg e)
    (hinvT : KemFastInv ctx io op arg (evalStoreWorldStmt [] t e st).1) :
    SWStmtSafe [] r w (.ifNz cond t .nop) e st ∧
    KemFastInv ctx io op arg (evalStoreWorldStmt [] (.ifNz cond t .nop) e st).1 := by
  simp only [SWStmtSafe, evalStoreWorldStmt]
  split
  · exact ⟨ht, hinvT⟩
  · exact ⟨trivial, hinv⟩

/-- Complete pure-Lean 4.35 loop-invariant memory safety proof (`SWProgSafe`) for
`kernels/crypto/mlkem1024_ntt_fast.nssa` (all 9 loops, zero masked-offset shortcuts). -/
theorem mlkem1024NttFast_sw_safe
    (init : MemAbiInitState) (writable : List MemRange)
    (hpre : SWEntryPreSat mlkem1024NttFastEntryPre init writable) :
    SWProgSafe mlkem1024NttFastProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
      init.readable writable := by
  obtain ⟨hctxR, hctxW, hioR, hioW⟩ := kemFastEntryPre_spans init writable hpre
  refine ⟨mlkem1024NttFast_defInit, ?_⟩
  unfold mlkem1024NttFastProg
  rw [swStmtSafe_seq_iff]
  have htop : kemFastTopStmts =
      kemFastPrefixStmts ++
      ((kemFastCondTableStmts ++ [.ifNz 34 kemFastTableStmt .nop]) ++
      ((kemFastCondNttStmts ++ [.ifNz 34 kemFastNttStmt .nop]) ++
      ((kemFastCondInttStmts ++ [.ifNz 34 kemFastInttStmt .nop]) ++
      ((kemFastCondMulStmts ++ [.ifNz 34 kemFastMulStmt .nop]) ++
      ((kemFastCondOp4Stmts ++ [.ifNz 34 kemFastOp4Stmt .nop]) ++
       (kemFastCondOp5Stmts ++ [.ifNz 34 kemFastOp5Stmt .nop])))))) := by
    simp only [kemFastTopStmts, List.append_assoc]
  rw [htop]
  -- Prefix
  rw [swStmtListSafe_append]
  refine ⟨swStmtListSafe_of_pure _ _ kemFastPrefixStmts (by decide) _ _, ?_⟩
  have hpre0 := kemFastPrefix_eval init.rdi init.rsi init.rdx init.rcx { mem := init.mem0 }
  rcases hp0 : evalSWStmtList kemFastPrefixStmts (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } with ⟨e0, w0⟩
  rw [hp0] at hpre0; dsimp (config := { zeta := false }) only at hpre0
  have hi0 := hpre0.2.1
  -- Stage 1: Table
  rw [swStmtListSafe_append, evalSWStmtList_append_proj, swStmtListSafe_append]
  have hI_c1 := kemFastCond_preserves_inv init.rdi init.rsi init.rdx init.rcx kemFastCondTableStmts (by decide) (by decide) e0 w0 hi0
  rcases hc1 : evalSWStmtList kemFastCondTableStmts e0 w0 with ⟨e1c, w1c⟩
  rw [hc1] at hI_c1; dsimp (config := { zeta := false }) only at hI_c1
  have hTbl := kemFastTableStmt_safe_and_exact init.rdi init.rsi init.rdx init.rcx init.readable writable hctxR hctxW e1c w1c hI_c1.2
  have hIf1 := swStmtSafe_ifNz_nop_inv (cond := 34) hTbl.1 hI_c1.2 hTbl.2.1
  refine ⟨⟨swStmtListSafe_of_pure _ _ kemFastCondTableStmts (by decide) e0 w0, ⟨hIf1.1, trivial⟩⟩, ?_⟩
  rw [evalSWStmtList_cons, evalSWStmtList_nil]
  rcases hp1 : evalStoreWorldStmt [] (.ifNz 34 kemFastTableStmt .nop) e1c w1c with ⟨e1, w1⟩
  rw [hp1] at hIf1; dsimp (config := { zeta := false }) only at hIf1
  -- Stage 2: NTT
  rw [swStmtListSafe_append, evalSWStmtList_append_proj, swStmtListSafe_append]
  have hI_c2 := kemFastCond_preserves_inv init.rdi init.rsi init.rdx init.rcx kemFastCondNttStmts (by decide) (by decide) e1 w1 hIf1.2
  rcases hc2 : evalSWStmtList kemFastCondNttStmts e1 w1 with ⟨e2c, w2c⟩
  rw [hc2] at hI_c2; dsimp (config := { zeta := false }) only at hI_c2
  have hNtt := kemFastNttStmt_safe_and_footprint init.rdi init.rsi init.rdx init.rcx init.readable writable hctxR hioR hioW e2c w2c hI_c2.2
  have hIf2 := swStmtSafe_ifNz_nop_inv (cond := 34) hNtt.1 hI_c2.2 hNtt.2.1
  refine ⟨⟨swStmtListSafe_of_pure _ _ kemFastCondNttStmts (by decide) e1 w1, ⟨hIf2.1, trivial⟩⟩, ?_⟩
  rw [evalSWStmtList_cons, evalSWStmtList_nil]
  rcases hp2 : evalStoreWorldStmt [] (.ifNz 34 kemFastNttStmt .nop) e2c w2c with ⟨e2, w2⟩
  rw [hp2] at hIf2; dsimp (config := { zeta := false }) only at hIf2
  -- Stage 3: INTT
  rw [swStmtListSafe_append, evalSWStmtList_append_proj, swStmtListSafe_append]
  have hI_c3 := kemFastCond_preserves_inv init.rdi init.rsi init.rdx init.rcx kemFastCondInttStmts (by decide) (by decide) e2 w2 hIf2.2
  rcases hc3 : evalSWStmtList kemFastCondInttStmts e2 w2 with ⟨e3c, w3c⟩
  rw [hc3] at hI_c3; dsimp (config := { zeta := false }) only at hI_c3
  have hIntt := kemFastInttStmt_safe_and_footprint init.rdi init.rsi init.rdx init.rcx init.readable writable hctxR hioR hioW e3c w3c hI_c3.2
  have hIf3 := swStmtSafe_ifNz_nop_inv (cond := 34) hIntt.1 hI_c3.2 hIntt.2.1
  refine ⟨⟨swStmtListSafe_of_pure _ _ kemFastCondInttStmts (by decide) e2 w2, ⟨hIf3.1, trivial⟩⟩, ?_⟩
  rw [evalSWStmtList_cons, evalSWStmtList_nil]
  rcases hp3 : evalStoreWorldStmt [] (.ifNz 34 kemFastInttStmt .nop) e3c w3c with ⟨e3, w3⟩
  rw [hp3] at hIf3; dsimp (config := { zeta := false }) only at hIf3
  -- Stage 4: Mul
  rw [swStmtListSafe_append, evalSWStmtList_append_proj, swStmtListSafe_append]
  have hI_c4 := kemFastCond_preserves_inv init.rdi init.rsi init.rdx init.rcx kemFastCondMulStmts (by decide) (by decide) e3 w3 hIf3.2
  rcases hc4 : evalSWStmtList kemFastCondMulStmts e3 w3 with ⟨e4c, w4c⟩
  rw [hc4] at hI_c4; dsimp (config := { zeta := false }) only at hI_c4
  have hMul := kemFastMulStmt_safe_and_footprint init.rdi init.rsi init.rdx init.rcx init.readable writable hctxR hioR hioW e4c w4c hI_c4.2
  have hIf4 := swStmtSafe_ifNz_nop_inv (cond := 34) hMul.1 hI_c4.2 hMul.2.1
  refine ⟨⟨swStmtListSafe_of_pure _ _ kemFastCondMulStmts (by decide) e3 w3, ⟨hIf4.1, trivial⟩⟩, ?_⟩
  rw [evalSWStmtList_cons, evalSWStmtList_nil]
  rcases hp4 : evalStoreWorldStmt [] (.ifNz 34 kemFastMulStmt .nop) e4c w4c with ⟨e4, w4⟩
  rw [hp4] at hIf4; dsimp (config := { zeta := false }) only at hIf4
  -- Stage 5: Op4
  rw [swStmtListSafe_append, evalSWStmtList_append_proj, swStmtListSafe_append]
  have hI_c5 := kemFastCond_preserves_inv init.rdi init.rsi init.rdx init.rcx kemFastCondOp4Stmts (by decide) (by decide) e4 w4 hIf4.2
  rcases hc5 : evalSWStmtList kemFastCondOp4Stmts e4 w4 with ⟨e5c, w5c⟩
  rw [hc5] at hI_c5; dsimp (config := { zeta := false }) only at hI_c5
  have hOp4Safe : SWStmtSafe [] init.readable writable kemFastOp4Stmt e5c w5c := by
    unfold kemFastOp4Stmt; rw [swStmtSafe_seq_iff]; exact swStmtListSafe_of_pure _ _ _ (by decide) _ _
  have hIf5 := swStmtSafe_ifNz_nop_inv (cond := 34) hOp4Safe hI_c5.2 (kemFastInv_preserved kemFastOp4Stmt (by decide) e5c w5c hI_c5.2)
  refine ⟨⟨swStmtListSafe_of_pure _ _ kemFastCondOp4Stmts (by decide) e4 w4, ⟨hIf5.1, trivial⟩⟩, ?_⟩
  rw [evalSWStmtList_cons, evalSWStmtList_nil]
  rcases hp5 : evalStoreWorldStmt [] (.ifNz 34 kemFastOp4Stmt .nop) e5c w5c with ⟨e5, w5⟩
  -- Stage 6: Op5
  rw [swStmtListSafe_append]
  refine ⟨swStmtListSafe_of_pure _ _ kemFastCondOp5Stmts (by decide) e5 w5, ?_⟩
  rcases hc6 : evalSWStmtList kemFastCondOp5Stmts e5 w5 with ⟨e6c, w6c⟩
  have hOp5Safe : SWStmtSafe [] init.readable writable kemFastOp5Stmt e6c w6c := by
    unfold kemFastOp5Stmt; rw [swStmtSafe_seq_iff]; exact swStmtListSafe_of_pure _ _ _ (by decide) _ _
  exact ⟨by simp only [SWStmtSafe]; split; exact hOp5Safe; trivial, trivial⟩

/-- **Flagship Hardware Refinement Theorem (`mlkem1024NttFast_ra_pcc_sound`)**:
Proves end-to-end directly on the verbatim 3,182-byte register-allocated x86-64 binary
(`mlkem1024NttFastChunks.flatten`) via `validateRALinked_sound`, over arbitrary `(stackMem0 : Mem)`,
universal `(havoc : RAHavoc)`, and exact inclusive stack bound `post.peakStack ≤ 176`! -/
theorem mlkem1024NttFast_ra_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (halign : init.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttFastEntryPre init writable) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked mlkem1024NttFastChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init stackLimit stackMem0) post ∧
      steps ≤ raCallerStepBound mlkem1024NttFastProg mlkem1024NttFastPlan []
        init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
      LinkedPost mlkem1024NttFastProg mlkem1024NttFastPlan [] init writable stackLimit post := by
  exact validateRALinked_sound
    mlkem1024NttFastProg mlkem1024NttFastPlan [] mlkem1024NttFastChunks
    mlkem1024NttFast_validated init writable stackLimit stackMem0 havoc
    ⟨halign, by simp only [List.map_nil, mlkem1024NttFast_static_stack_bound]; exact hbudget, hdisj,
     by simpa only [List.map_nil] using (mlkem1024NttFast_sw_safe init writable hpre).2, fun _ hc => by cases hc⟩

/-! ### 3.1 Exact Dispatch, Cached-Zeta Soundness & Universal Op Theorems (ML-KEM-1024) -/

private theorem kemFastCondTable_eval {ctx io op arg : BitVec 64} {e : SlotEnv} {st : World}
    (hinv : KemFastInv ctx io op arg e) :
    (evalSWStmtList kemFastCondTableStmts e st).1 34 =
      ((if op == 1#64 then 1#64 else 0#64) ||| (if op == 2#64 then 1#64 else 0#64) |||
       (if op == 3#64 then 1#64 else 0#64) ||| (if op == 10#64 then 1#64 else 0#64)) ∧
    (evalSWStmtList kemFastCondTableStmts e st).1 33 = e 33 := by
  refine ⟨?_, evalSWStmtList_preserves_unwritten 33 kemFastCondTableStmts (by decide) e st⟩
  dsimp only [kemFastCondTableStmts]
  repeat (rw [evalSWList_binOp]; simp only [evalScalarBinOp, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hinv.s2, hinv.s5, hinv.s6, hinv.s7, hinv.s12])
  rw [evalSWStmtList_nil]; simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte]

private theorem kemFastCondRest_eval {ctx io op arg : BitVec 64} {e : SlotEnv} {st : World}
    (hinv : KemFastInv ctx io op arg e) :
    (evalSWStmtList kemFastCondNttStmts e st).1 34 =
      ((if op == 1#64 then 1#64 else 0#64) ||| (if op == 11#64 then 1#64 else 0#64)) ∧
    (evalSWStmtList kemFastCondNttStmts e st).1 33 = e 33 ∧
    (evalSWStmtList kemFastCondInttStmts e st).1 34 =
      ((if op == 2#64 then 1#64 else 0#64) ||| (if op == 12#64 then 1#64 else 0#64)) ∧
    (evalSWStmtList kemFastCondInttStmts e st).1 33 = e 33 ∧
    (evalSWStmtList kemFastCondMulStmts e st).1 34 =
      ((if op == 3#64 then 1#64 else 0#64) ||| (if op == 13#64 then 1#64 else 0#64)) ∧
    (evalSWStmtList kemFastCondMulStmts e st).1 33 = e 33 ∧
    (evalSWStmtList kemFastCondOp4Stmts e st).1 34 = (if op == 4#64 then 1#64 else 0#64) ∧
    (evalSWStmtList kemFastCondOp4Stmts e st).1 33 = e 33 ∧
    (evalSWStmtList kemFastCondOp5Stmts e st).1 34 = (if op == 5#64 then 1#64 else 0#64) ∧
    (evalSWStmtList kemFastCondOp5Stmts e st).1 33 = e 33 := by
  refine ⟨?_, evalSWStmtList_preserves_unwritten 33 kemFastCondNttStmts (by decide) e st,
          ?_, evalSWStmtList_preserves_unwritten 33 kemFastCondInttStmts (by decide) e st,
          ?_, evalSWStmtList_preserves_unwritten 33 kemFastCondMulStmts (by decide) e st,
          ?_, evalSWStmtList_preserves_unwritten 33 kemFastCondOp4Stmts (by decide) e st,
          ?_, evalSWStmtList_preserves_unwritten 33 kemFastCondOp5Stmts (by decide) e st⟩
  · simp only [kemFastCondNttStmts, evalSWList_binOp, evalSWList_copy, evalSWList_load, evalSWList_store, evalSWStmtList_nil, evalScalarBinOp,
      hinv.s2, hinv.s5, hinv.s13, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte]
  · simp only [kemFastCondInttStmts, evalSWList_binOp, evalSWList_copy, evalSWList_load, evalSWList_store, evalSWStmtList_nil, evalScalarBinOp,
      hinv.s2, hinv.s6, hinv.s14, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte]
  · simp only [kemFastCondMulStmts, evalSWList_binOp, evalSWList_copy, evalSWList_load, evalSWList_store, evalSWStmtList_nil, evalScalarBinOp,
      hinv.s2, hinv.s7, hinv.s15, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte]
  · simp only [kemFastCondOp4Stmts, evalSWList_binOp, evalSWList_copy, evalSWList_load, evalSWList_store, evalSWStmtList_nil, evalScalarBinOp,
      hinv.s2, hinv.s8, updateSlot_eq]
  · simp only [kemFastCondOp5Stmts, evalSWList_binOp, evalSWList_copy, evalSWList_load, evalSWList_store, evalSWStmtList_nil, evalScalarBinOp,
      hinv.s2, hinv.s9, updateSlot_eq]

private theorem kemFastTableStmt_defInit_noOp :
    (checkSWStmtDefInit kemNoOpSlots kemFastTableStmt).isSome = true := rfl
private theorem kemFastNttStmt_defInit_noOp :
    (checkSWStmtDefInit kemNoOpSlots kemFastNttStmt).isSome = true := rfl
private theorem kemFastInttStmt_defInit_noOp :
    (checkSWStmtDefInit kemNoOpSlots kemFastInttStmt).isSome = true := rfl
private theorem kemFastMulStmt_defInit_noOp :
    (checkSWStmtDefInit kemNoOpSlots kemFastMulStmt).isSome = true := rfl
private theorem kemFastOp4Stmt_defInit_noOp :
    (checkSWStmtDefInit kemNoOpSlots kemFastOp4Stmt).isSome = true := rfl
private theorem kemFastOp5Stmt_defInit_noOp :
    (checkSWStmtDefInit kemNoOpSlots kemFastOp5Stmt).isSome = true := rfl

private theorem kemFast_eval_stage_agree
    (stmt : StoreWorldStmt) (hnc : raStmtHasCall stmt = false)
    (hdi : (checkSWStmtDefInit kemNoOpSlots stmt).isSome = true)
    {ctx io op1 op2 arg : BitVec 64} {e1 e2 : SlotEnv} {w : World}
    (h1 : KemFastInv ctx io op1 arg e1) (h2 : KemFastInv ctx io op2 arg e2) :
    (evalStoreWorldStmt [] stmt e1 w).2 = (evalStoreWorldStmt [] stmt e2 w).2 := by
  cases hd : checkSWStmtDefInit kemNoOpSlots stmt with
  | none => rw [hd] at hdi; cases hdi
  | some dOut =>
    exact (checkSWStmtDefInit_agree_sound stmt kemNoOpSlots dOut hnc hd e1 e2 w
      (kemFastInv_agree_noOp h1 h2)).1

private theorem kemFastTableStmt_rc0 {ctx io op arg : BitVec 64} (e : SlotEnv) (st : World)
    (hinv : KemFastInv ctx io op arg e) :
    (evalStoreWorldStmt [] kemFastTableStmt e st).1 33 = 0#64 := by
  unfold kemFastTableStmt; rw [evalStoreWorldStmt_seq_eq]
  exact (evalSWStmtList_append_proj_copy_rc0
    [.copy 38 5, .copy 35 4, .forLoop 21 47 kemFastTblL1Body, .copy 35 4, .forLoop 21 47 kemFastTblL2Body]
    33 4 (by decide) e st).trans hinv.s4

private theorem kemFastNttStmt_rc0 {ctx io op arg : BitVec 64} (e : SlotEnv) (st : World)
    (hinv : KemFastInv ctx io op arg e) :
    (evalStoreWorldStmt [] kemFastNttStmt e st).1 33 = 0#64 := by
  unfold kemFastNttStmt; rw [evalStoreWorldStmt_seq_eq]
  exact (evalSWStmtList_append_proj_copy_rc0
    [.copy 43 6, .copy 42 21, .forLoop 11 48 kemFastNttOutBody]
    33 4 (by decide) e st).trans hinv.s4

private theorem kemFastInttStmt_rc0 {ctx io op arg : BitVec 64} (e : SlotEnv) (st : World)
    (hinv : KemFastInv ctx io op arg e) :
    (evalStoreWorldStmt [] kemFastInttStmt e st).1 33 = 0#64 := by
  unfold kemFastInttStmt; rw [evalStoreWorldStmt_seq_eq]
  exact (evalSWStmtList_append_proj_copy_rc0
    [.copy 43 20, .binOp .shl 43 43 5, .copy 42 6, .forLoop 11 48 kemFastInttOutBody,
     .copy 35 4, .forLoop 22 47 kemFastInttScaleBody]
    33 4 (by decide) e st).trans hinv.s4

private theorem kemFastMulStmt_rc0 {ctx io op arg : BitVec 64} (e : SlotEnv) (st : World)
    (hinv : KemFastInv ctx io op arg e) :
    (evalStoreWorldStmt [] kemFastMulStmt e st).1 33 = 0#64 := by
  unfold kemFastMulStmt; rw [evalStoreWorldStmt_seq_eq]
  exact (evalSWStmtList_append_proj_copy_rc0
    [.copy 43 4, .copy 35 4, .copy 36 6, .forLoop 21 47 kemFastMulBody]
    33 4 (by decide) e st).trans hinv.s4

/-- Single-stage opaque evaluator stepping combinator (`kemFast_step_stage`):
steps `condStmts ++ [.ifNz 34 body .nop]` in O(1) without ever unfolding `evalSWForIter`! -/
private theorem kemFast_step_stage
    (condStmts : List StoreWorldStmt) (body : StoreWorldStmt) (flag : Bool)
    (hp : condStmts.all isPureArithStmt = true)
    (hinvCond : kemInvSlots.all (fun s => condStmts.all (fun st => swSlotNotWritten s st)) = true)
    (hinvBody : kemInvSlots.all (fun s => swSlotNotWritten s body) = true)
    (hnc : raStmtHasCall body = false)
    (hdi : (checkSWStmtDefInit kemNoOpSlots body).isSome = true)
    (hrc33Cond : condStmts.all (fun st => swSlotNotWritten 33 st) = true)
    {ctx io op arg : BitVec 64} {e eRef : SlotEnv} {w wRef : World}
    (he : KemFastInv ctx io op arg e) (heRef : KemFastInv ctx io op arg eRef)
    (hwEq : w = wRef)
    (hcond : ((evalSWStmtList condStmts e w).1 34 != 0#64) = flag) :
    KemFastInv ctx io op arg (evalStoreWorldStmt [] (.ifNz 34 body .nop)
      (evalSWStmtList condStmts e w).1 (evalSWStmtList condStmts e w).2).1 ∧
    KemFastInv ctx io op arg (if flag then evalStoreWorldStmt [] body eRef wRef else (eRef, wRef)).1 ∧
    (evalStoreWorldStmt [] (.ifNz 34 body .nop)
      (evalSWStmtList condStmts e w).1 (evalSWStmtList condStmts e w).2).2 =
      (if flag then evalStoreWorldStmt [] body eRef wRef else (eRef, wRef)).2 ∧
    (flag = false → (evalStoreWorldStmt [] (.ifNz 34 body .nop)
      (evalSWStmtList condStmts e w).1 (evalSWStmtList condStmts e w).2).1 33 = e 33) ∧
    (flag = true → (evalStoreWorldStmt [] (.ifNz 34 body .nop)
      (evalSWStmtList condStmts e w).1 (evalSWStmtList condStmts e w).2).1 33 =
      (evalStoreWorldStmt [] body (evalSWStmtList condStmts e w).1 w).1 33) := by
  subst hwEq
  have hI := kemFastCond_preserves_inv ctx io op arg condStmts hp hinvCond e w he
  have hrcC : (evalSWStmtList condStmts e w).1 33 = e 33 :=
    evalSWStmtList_preserves_unwritten 33 condStmts hrc33Cond e w
  rw [hI.1]
  simp only [evalSW_ifNz, hcond]
  cases flag with
  | false =>
    refine ⟨hI.2, heRef, rfl, fun _ => hrcC, (fun h => by cases h)⟩
  | true =>
    refine ⟨kemFastInv_preserved body hinvBody _ w hI.2,
            kemFastInv_preserved body hinvBody eRef w heRef,
            kemFast_eval_stage_agree body hnc hdi hI.2 heRef,
            (fun h => by cases h), fun _ => rfl⟩

private def swCondStep (flag : Bool) (stmt : StoreWorldStmt) (p : SlotEnv × World) : SlotEnv × World :=
  if flag then evalStoreWorldStmt [] stmt p.1 p.2 else p

private theorem swCondStep_true (stmt : StoreWorldStmt) (p : SlotEnv × World) :
    swCondStep true stmt p = evalStoreWorldStmt [] stmt p.1 p.2 := rfl

private theorem swCondStep_false (stmt : StoreWorldStmt) (p : SlotEnv × World) :
    swCondStep false stmt p = p := rfl

private theorem swCondStep_true_pair (stmt : StoreWorldStmt) (e : SlotEnv) (w : World) :
    swCondStep true stmt (e, w) = evalStoreWorldStmt [] stmt e w := rfl

private theorem evalSWProg_eq_of_args (prog : StoreWorldProg) (callees : List LinkEntry)
    {a0 a0' a1 a1' a2 a2' a3 a3' : BitVec 64} {m m' : Mem}
    (h0 : a0 = a0') (h1 : a1 = a1') (h2 : a2 = a2') (h3 : a3 = a3') (hm : m = m') :
    evalStoreWorldProg prog callees a0 a1 a2 a3 m =
    evalStoreWorldProg prog callees a0' a1' a2' a3' m' := by
  subst h0; subst h1; subst h2; subst h3; subst hm; rfl

private theorem kemFastTableStmt_noCall : raStmtHasCall kemFastTableStmt = false := rfl
private theorem kemFastTableStmt_presInv : kemInvSlots.all (fun s => swSlotNotWritten s kemFastTableStmt) = true := rfl
private theorem kemFastNttStmt_noCall : raStmtHasCall kemFastNttStmt = false := rfl
private theorem kemFastInttStmt_noCall : raStmtHasCall kemFastInttStmt = false := rfl
private theorem kemFastMulStmt_noCall : raStmtHasCall kemFastMulStmt = false := rfl

/-- Clean 6-stage opaque pipeline theorem for `mlkem1024NttFastProg`:
NEVER unfolds `evalSWForIter`, compiles in <50ms, and produces tiny 8 MiB `nanoda_bin`-safe proof terms! -/
private theorem kemFast_eval_pipeline
    (ctx io op arg : BitVec 64) (mem0 : Mem)
    (bTbl bNtt bIntt bMul b4 b5 : Bool)
    (hTbl : (((if op == 1#64 then 1#64 else 0#64) ||| (if op == 2#64 then 1#64 else 0#64) |||
              (if op == 3#64 then 1#64 else 0#64) ||| (if op == 10#64 then 1#64 else 0#64)) != 0#64) = bTbl)
    (hNtt : (((if op == 1#64 then 1#64 else 0#64) ||| (if op == 11#64 then 1#64 else 0#64)) != 0#64) = bNtt)
    (hIntt : (((if op == 2#64 then 1#64 else 0#64) ||| (if op == 12#64 then 1#64 else 0#64)) != 0#64) = bIntt)
    (hMul : (((if op == 3#64 then 1#64 else 0#64) ||| (if op == 13#64 then 1#64 else 0#64)) != 0#64) = bMul)
    (h4 : ((if op == 4#64 then 1#64 else 0#64) != 0#64) = b4)
    (h5 : ((if op == 5#64 then 1#64 else 0#64) != 0#64) = b5) :
    (evalStoreWorldProg mlkem1024NttFastProg [] ctx io op arg mem0).2 =
      (swCondStep b5 kemFastOp5Stmt (swCondStep b4 kemFastOp4Stmt (swCondStep bMul kemFastMulStmt
        (swCondStep bIntt kemFastInttStmt (swCondStep bNtt kemFastNttStmt
          (swCondStep bTbl kemFastTableStmt
            ((evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io op arg) { mem := mem0 }).1, { mem := mem0 }))))))).2.mem ∧
    (b4 = false → b5 = false →
      (evalStoreWorldProg mlkem1024NttFastProg [] ctx io op arg mem0).1 =
        if bTbl || bNtt || bIntt || bMul then 0#64 else (-44 : BitVec 64)) ∧
    (bTbl = false → bNtt = false → bIntt = false → bMul = false → b4 = true → b5 = false →
      (evalStoreWorldProg mlkem1024NttFastProg [] ctx io op arg mem0).1 =
        (evalStoreWorldStmt [] kemFastOp4Stmt
          (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io op arg) { mem := mem0 }).1 { mem := mem0 }).1 33) ∧
    (bTbl = false → bNtt = false → bIntt = false → bMul = false → b4 = false → b5 = true →
      (evalStoreWorldProg mlkem1024NttFastProg [] ctx io op arg mem0).1 =
        (evalStoreWorldStmt [] kemFastOp5Stmt
          (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io op arg) { mem := mem0 }).1 { mem := mem0 }).1 33) := by
  -- Forward-only opaque stage chain (ZERO `rcases` on big terms, ZERO `whnf` unfolding of loops!)
  let q0 := evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io op arg) { mem := mem0 }
  have hpre0 := kemFastPrefix_eval ctx io op arg { mem := mem0 }
  have hw0 : q0.2 = { mem := mem0 } := hpre0.1
  have hi0 : KemFastInv ctx io op arg q0.1 := hpre0.2.1
  have hrc0 : q0.1 33 = (-44 : BitVec 64) := hpre0.2.2
  -- Stage 1
  let c1 := evalSWStmtList kemFastCondTableStmts q0.1 q0.2
  let q1 := evalStoreWorldStmt [] (.ifNz 34 kemFastTableStmt .nop) c1.1 c1.2
  let r1 := swCondStep bTbl kemFastTableStmt (q0.1, { mem := mem0 })
  have hc1 := (kemFastCondTable_eval (st := q0.2) hi0).1
  have hS1 := kemFast_step_stage kemFastCondTableStmts kemFastTableStmt bTbl
    (by decide) (by decide) (by decide) (by decide) kemFastTableStmt_defInit_noOp (by decide)
    hi0 hi0 hw0 (by rw [hc1]; exact hTbl)
  have hrc1 : q1.1 33 = if bTbl then 0#64 else (-44 : BitVec 64) := by
    cases bTbl with
    | false => exact (hS1.2.2.2.1 rfl).trans hrc0
    | true =>
      exact (hS1.2.2.2.2 rfl).trans
        (kemFastTableStmt_rc0 _ _ (kemFastCond_preserves_inv ctx io op arg kemFastCondTableStmts (by decide) (by decide) q0.1 q0.2 hi0).2)
  -- Stage 2
  let c2 := evalSWStmtList kemFastCondNttStmts q1.1 q1.2
  let q2 := evalStoreWorldStmt [] (.ifNz 34 kemFastNttStmt .nop) c2.1 c2.2
  let r2 := swCondStep bNtt kemFastNttStmt r1
  have hc2 := (kemFastCondRest_eval (st := q1.2) hS1.1).1
  have hS2 := kemFast_step_stage kemFastCondNttStmts kemFastNttStmt bNtt
    (by decide) (by decide) (by decide) (by decide) kemFastNttStmt_defInit_noOp (by decide)
    hS1.1 hS1.2.1 hS1.2.2.1 (by rw [hc2]; exact hNtt)
  have hrc2 : q2.1 33 = if bTbl || bNtt then 0#64 else (-44 : BitVec 64) := by
    cases bNtt with
    | false => rw [hS2.2.2.2.1 rfl, hrc1]; cases bTbl <;> rfl
    | true =>
      rw [hS2.2.2.2.2 rfl, kemFastNttStmt_rc0 _ _ (kemFastCond_preserves_inv ctx io op arg kemFastCondNttStmts (by decide) (by decide) q1.1 q1.2 hS1.1).2]
      cases bTbl <;> rfl
  -- Stage 3
  let c3 := evalSWStmtList kemFastCondInttStmts q2.1 q2.2
  let q3 := evalStoreWorldStmt [] (.ifNz 34 kemFastInttStmt .nop) c3.1 c3.2
  let r3 := swCondStep bIntt kemFastInttStmt r2
  have hc3 := (kemFastCondRest_eval (st := q2.2) hS2.1).2.2.1
  have hS3 := kemFast_step_stage kemFastCondInttStmts kemFastInttStmt bIntt
    (by decide) (by decide) (by decide) (by decide) kemFastInttStmt_defInit_noOp (by decide)
    hS2.1 hS2.2.1 hS2.2.2.1 (by rw [hc3]; exact hIntt)
  have hrc3 : q3.1 33 = if bTbl || bNtt || bIntt then 0#64 else (-44 : BitVec 64) := by
    cases bIntt with
    | false => rw [hS3.2.2.2.1 rfl, hrc2]; cases bTbl <;> cases bNtt <;> rfl
    | true =>
      rw [hS3.2.2.2.2 rfl, kemFastInttStmt_rc0 _ _ (kemFastCond_preserves_inv ctx io op arg kemFastCondInttStmts (by decide) (by decide) q2.1 q2.2 hS2.1).2]
      cases bTbl <;> cases bNtt <;> rfl
  -- Stage 4
  let c4 := evalSWStmtList kemFastCondMulStmts q3.1 q3.2
  let q4 := evalStoreWorldStmt [] (.ifNz 34 kemFastMulStmt .nop) c4.1 c4.2
  let r4 := swCondStep bMul kemFastMulStmt r3
  have hc4 := (kemFastCondRest_eval (st := q3.2) hS3.1).2.2.2.2.1
  have hS4 := kemFast_step_stage kemFastCondMulStmts kemFastMulStmt bMul
    (by decide) (by decide) (by decide) (by decide) kemFastMulStmt_defInit_noOp (by decide)
    hS3.1 hS3.2.1 hS3.2.2.1 (by rw [hc4]; exact hMul)
  have hrc4 : q4.1 33 = if bTbl || bNtt || bIntt || bMul then 0#64 else (-44 : BitVec 64) := by
    cases bMul with
    | false => rw [hS4.2.2.2.1 rfl, hrc3]; cases bTbl <;> cases bNtt <;> cases bIntt <;> rfl
    | true =>
      rw [hS4.2.2.2.2 rfl, kemFastMulStmt_rc0 _ _ (kemFastCond_preserves_inv ctx io op arg kemFastCondMulStmts (by decide) (by decide) q3.1 q3.2 hS3.1).2]
      cases bTbl <;> cases bNtt <;> cases bIntt <;> rfl
  -- Stage 5
  let c5 := evalSWStmtList kemFastCondOp4Stmts q4.1 q4.2
  let q5 := evalStoreWorldStmt [] (.ifNz 34 kemFastOp4Stmt .nop) c5.1 c5.2
  let r5 := swCondStep b4 kemFastOp4Stmt r4
  have hc5 := (kemFastCondRest_eval (st := q4.2) hS4.1).2.2.2.2.2.2.1
  have hS5 := kemFast_step_stage kemFastCondOp4Stmts kemFastOp4Stmt b4
    (by decide) (by decide) (by decide) (by decide) kemFastOp4Stmt_defInit_noOp (by decide)
    hS4.1 hS4.2.1 hS4.2.2.1 (by rw [hc5]; exact h4)
  -- Stage 6
  let c6 := evalSWStmtList kemFastCondOp5Stmts q5.1 q5.2
  let q6 := evalStoreWorldStmt [] (.ifNz 34 kemFastOp5Stmt .nop) c6.1 c6.2
  let r6 := swCondStep b5 kemFastOp5Stmt r5
  have hc6 := (kemFastCondRest_eval (st := q5.2) hS5.1).2.2.2.2.2.2.2.2.1
  have hS6 := kemFast_step_stage kemFastCondOp5Stmts kemFastOp5Stmt b5
    (by decide) (by decide) (by decide) (by decide) kemFastOp5Stmt_defInit_noOp (by decide)
    hS5.1 hS5.2.1 hS5.2.2.1 (by rw [hc6]; exact h5)
  -- Tie `evalStoreWorldProg mlkem1024NttFastProg` to `(q6.1 33, q6.2.mem)` ONCE!
  have hprog : evalStoreWorldProg mlkem1024NttFastProg [] ctx io op arg mem0 = (q6.1 33, q6.2.mem) := by
    unfold evalStoreWorldProg mlkem1024NttFastProg
    have hstageCons : ∀ (cond : List StoreWorldStmt) (ifS : StoreWorldStmt) (rest : List StoreWorldStmt) (e : SlotEnv) (w : World),
        evalSWStmtList ((cond ++ [ifS]) ++ rest) e w =
          let c := evalSWStmtList cond e w
          let q := evalStoreWorldStmt [] ifS c.1 c.2
          evalSWStmtList rest q.1 q.2 := by
      intro cond ifS rest e w
      rw [evalSWStmtList_append_proj (cond ++ [ifS]) rest e w]
      rw [evalSWStmtList_append_proj cond [ifS] e w]
      rw [evalSWStmtList_cons, evalSWStmtList_nil]
    have hstageLast : ∀ (cond : List StoreWorldStmt) (ifS : StoreWorldStmt) (e : SlotEnv) (w : World),
        evalSWStmtList (cond ++ [ifS]) e w =
          let c := evalSWStmtList cond e w
          evalStoreWorldStmt [] ifS c.1 c.2 := by
      intro cond ifS e w
      rw [evalSWStmtList_append_proj cond [ifS] e w, evalSWStmtList_cons, evalSWStmtList_nil]
    have hbody : evalStoreWorldStmt [] (seqSWStmts kemFastTopStmts) (initSlotEnv ctx io op arg) { mem := mem0 } = q6 := by
      rw [evalStoreWorldStmt_seq_eq]
      have htop : kemFastTopStmts =
          kemFastPrefixStmts ++
          ((kemFastCondTableStmts ++ [.ifNz 34 kemFastTableStmt .nop]) ++
          ((kemFastCondNttStmts ++ [.ifNz 34 kemFastNttStmt .nop]) ++
          ((kemFastCondInttStmts ++ [.ifNz 34 kemFastInttStmt .nop]) ++
          ((kemFastCondMulStmts ++ [.ifNz 34 kemFastMulStmt .nop]) ++
          ((kemFastCondOp4Stmts ++ [.ifNz 34 kemFastOp4Stmt .nop]) ++
           (kemFastCondOp5Stmts ++ [.ifNz 34 kemFastOp5Stmt .nop])))))) := by
        simp only [kemFastTopStmts, List.append_assoc]
      rw [htop, evalSWStmtList_append_proj, hstageCons, hstageCons, hstageCons, hstageCons, hstageCons, hstageLast]
    rw [hbody]
  rw [hprog]
  refine ⟨congrArg World.mem hS6.2.2.1, ?_, ?_, ?_⟩
  · intro hb4 hb5
    exact (hS6.2.2.2.1 hb5).trans ((hS5.2.2.2.1 hb4).trans hrc4)
  · intro hT hN hI hM hb4 hb5
    subst hT; subst hN; subst hI; subst hM; subst hb4; subst hb5
    have hw4eq : q4.2 = { mem := mem0 } := by
      have hr4eq : r4 = (q0.1, { mem := mem0 }) := rfl
      exact hS4.2.2.1.trans (congrArg Prod.snd hr4eq)
    rw [hS6.2.2.2.1 rfl, hS5.2.2.2.2 rfl, hw4eq]
    have h4di : ∀ dOut, checkSWStmtDefInit kemNoOpSlots kemFastOp4Stmt = some dOut → 33 ∈ dOut := by
      intro dOut hd; have hx : (checkSWStmtDefInit kemNoOpSlots kemFastOp4Stmt).map (·.contains 33) = some true := rfl
      rw [hd] at hx; simp only [Option.map_some, Option.some.injEq, List.contains_iff_mem] at hx; exact hx
    cases hd : checkSWStmtDefInit kemNoOpSlots kemFastOp4Stmt with
    | none => have h := kemFastOp4Stmt_defInit_noOp; rw [hd] at h; cases h
    | some dOut =>
      exact (checkSWStmtDefInit_agree_sound kemFastOp4Stmt kemNoOpSlots dOut (by decide) hd _ q0.1 { mem := mem0 }
        (kemFastInv_agree_noOp
          (kemFastCond_preserves_inv ctx io op arg kemFastCondOp4Stmts (by decide) (by decide) q4.1 q4.2 hS4.1).2 hi0)).2
        33 (h4di dOut hd)
  · intro hT hN hI hM hb4 hb5
    subst hT; subst hN; subst hI; subst hM; subst hb4; subst hb5
    have hw5eq : q5.2 = { mem := mem0 } := by
      have hr5eq : r5 = (q0.1, { mem := mem0 }) := rfl
      exact hS5.2.2.1.trans (congrArg Prod.snd hr5eq)
    rw [hS6.2.2.2.2 rfl, hw5eq]
    have h5di : ∀ dOut, checkSWStmtDefInit kemNoOpSlots kemFastOp5Stmt = some dOut → 33 ∈ dOut := by
      intro dOut hd; have hx : (checkSWStmtDefInit kemNoOpSlots kemFastOp5Stmt).map (·.contains 33) = some true := rfl
      rw [hd] at hx; simp only [Option.map_some, Option.some.injEq, List.contains_iff_mem] at hx; exact hx
    cases hd : checkSWStmtDefInit kemNoOpSlots kemFastOp5Stmt with
    | none => have h := kemFastOp5Stmt_defInit_noOp; rw [hd] at h; cases h
    | some dOut =>
      exact (checkSWStmtDefInit_agree_sound kemFastOp5Stmt kemNoOpSlots dOut (by decide) hd _ q0.1 { mem := mem0 }
        (kemFastInv_agree_noOp
          (kemFastCond_preserves_inv ctx io op arg kemFastCondOp5Stmts (by decide) (by decide) q5.1 q5.2 hS5.1).2 hi0)).2
        33 (h5di dOut hd)

/-- **Spec-level Cached-Zeta Equivalence (ML-KEM-1024)**:
Running `op = 10` (init zeta) followed by `op = 11` / `12` / `13` produces the **EXACT SAME**
`(0#64, postMem)` across ALL `2^64` bytes as running self-contained `op = 1` / `2` / `3`! -/
theorem kemFast_spec_cached_op11_eq_op1 (ctx io arg : BitVec 64) (mem0 : Mem) :
    let m10 := (evalStoreWorldProg mlkem1024NttFastProg [] ctx io 10#64 arg mem0).2
    evalStoreWorldProg mlkem1024NttFastProg [] ctx io 11#64 arg m10 =
    evalStoreWorldProg mlkem1024NttFastProg [] ctx io 1#64 arg mem0 := by
  dsimp only
  have h10 := kemFast_eval_pipeline ctx io 10#64 arg mem0 true false false false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := kemFast_eval_pipeline ctx io 1#64 arg mem0 true true false false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 := kemFast_eval_pipeline ctx io 11#64 arg
    (evalStoreWorldProg mlkem1024NttFastProg [] ctx io 10#64 arg mem0).2
    false true false false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10m := h10.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h10m
  have h1m := h1.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true, swCondStep_true_pair] at h1m
  have h11m := h11.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h11m
  have hp10 := (kemFastPrefix_eval ctx io 10#64 arg { mem := mem0 }).2.1
  have hp1  := (kemFastPrefix_eval ctx io 1#64 arg { mem := mem0 }).2.1
  have htblAgree := kemFast_eval_stage_agree kemFastTableStmt kemFastTableStmt_noCall kemFastTableStmt_defInit_noOp (w := { mem := mem0 }) hp10 hp1
  have htblInv1 := kemFastInv_preserved kemFastTableStmt kemFastTableStmt_presInv _ { mem := mem0 } hp1
  have hm10Eq : (evalStoreWorldProg mlkem1024NttFastProg [] ctx io 10#64 arg mem0).2 =
      (evalStoreWorldStmt [] kemFastTableStmt (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 1#64 arg) { mem := mem0 }).1 { mem := mem0 }).2.mem :=
    h10m.trans (congrArg World.mem htblAgree)
  have hworldEq :
      ({ mem := (evalStoreWorldProg mlkem1024NttFastProg [] ctx io 10#64 arg mem0).2 } : World) =
      (evalStoreWorldStmt [] kemFastTableStmt (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 1#64 arg) { mem := mem0 }).1 { mem := mem0 }).2 := by
    cases hst : (evalStoreWorldStmt [] kemFastTableStmt (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 1#64 arg) { mem := mem0 }).1 { mem := mem0 }).2
    simp only [World.mk.injEq]; rw [hm10Eq, hst]
  have hstep : ∀ (w1 w2 : World), w1 = w2 →
      (evalStoreWorldStmt [] kemFastNttStmt
        (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 11#64 arg) w1).1 w1).2.mem =
      (evalStoreWorldStmt [] kemFastNttStmt
        (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 11#64 arg) w2).1 w2).2.mem := by
    intro w1 w2 h; subst h; rfl
  apply Prod.ext
  · exact (h11.2.1 rfl rfl).trans (h1.2.1 rfl rfl).symm
  · refine h11m.trans ((hstep _ _ hworldEq).trans ?_)
    have hp11 := (kemFastPrefix_eval ctx io 11#64 arg (evalStoreWorldStmt [] kemFastTableStmt (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 1#64 arg) { mem := mem0 }).1 { mem := mem0 }).2).2.1
    exact (congrArg World.mem (kemFast_eval_stage_agree kemFastNttStmt kemFastNttStmt_noCall kemFastNttStmt_defInit_noOp hp11 htblInv1)).trans h1m.symm

theorem kemFast_spec_cached_op12_eq_op2 (ctx io arg : BitVec 64) (mem0 : Mem) :
    let m10 := (evalStoreWorldProg mlkem1024NttFastProg [] ctx io 10#64 arg mem0).2
    evalStoreWorldProg mlkem1024NttFastProg [] ctx io 12#64 arg m10 =
    evalStoreWorldProg mlkem1024NttFastProg [] ctx io 2#64 arg mem0 := by
  dsimp only
  have h10 := kemFast_eval_pipeline ctx io 10#64 arg mem0 true false false false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := kemFast_eval_pipeline ctx io 2#64 arg mem0 true false true false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 := kemFast_eval_pipeline ctx io 12#64 arg
    (evalStoreWorldProg mlkem1024NttFastProg [] ctx io 10#64 arg mem0).2
    false false true false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10m := h10.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h10m
  have h2m := h2.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true, swCondStep_false, swCondStep_true_pair] at h2m
  have h12m := h12.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h12m
  have hp10 := (kemFastPrefix_eval ctx io 10#64 arg { mem := mem0 }).2.1
  have hp2  := (kemFastPrefix_eval ctx io 2#64 arg { mem := mem0 }).2.1
  have htblAgree := kemFast_eval_stage_agree kemFastTableStmt kemFastTableStmt_noCall kemFastTableStmt_defInit_noOp (w := { mem := mem0 }) hp10 hp2
  have htblInv2 := kemFastInv_preserved kemFastTableStmt kemFastTableStmt_presInv _ { mem := mem0 } hp2
  have hm10Eq : (evalStoreWorldProg mlkem1024NttFastProg [] ctx io 10#64 arg mem0).2 =
      (evalStoreWorldStmt [] kemFastTableStmt (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 2#64 arg) { mem := mem0 }).1 { mem := mem0 }).2.mem :=
    h10m.trans (congrArg World.mem htblAgree)
  have hworldEq :
      ({ mem := (evalStoreWorldProg mlkem1024NttFastProg [] ctx io 10#64 arg mem0).2 } : World) =
      (evalStoreWorldStmt [] kemFastTableStmt (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 2#64 arg) { mem := mem0 }).1 { mem := mem0 }).2 := by
    cases hst : (evalStoreWorldStmt [] kemFastTableStmt (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 2#64 arg) { mem := mem0 }).1 { mem := mem0 }).2
    simp only [World.mk.injEq]; rw [hm10Eq, hst]
  have hstep : ∀ (w1 w2 : World), w1 = w2 →
      (evalStoreWorldStmt [] kemFastInttStmt
        (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 12#64 arg) w1).1 w1).2.mem =
      (evalStoreWorldStmt [] kemFastInttStmt
        (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 12#64 arg) w2).1 w2).2.mem := by
    intro w1 w2 h; subst h; rfl
  apply Prod.ext
  · exact (h12.2.1 rfl rfl).trans (h2.2.1 rfl rfl).symm
  · refine h12m.trans ((hstep _ _ hworldEq).trans ?_)
    have hp12 := (kemFastPrefix_eval ctx io 12#64 arg (evalStoreWorldStmt [] kemFastTableStmt (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 2#64 arg) { mem := mem0 }).1 { mem := mem0 }).2).2.1
    exact (congrArg World.mem (kemFast_eval_stage_agree kemFastInttStmt kemFastInttStmt_noCall kemFastInttStmt_defInit_noOp hp12 htblInv2)).trans h2m.symm

theorem kemFast_spec_cached_op13_eq_op3 (ctx io arg : BitVec 64) (mem0 : Mem) :
    let m10 := (evalStoreWorldProg mlkem1024NttFastProg [] ctx io 10#64 arg mem0).2
    evalStoreWorldProg mlkem1024NttFastProg [] ctx io 13#64 arg m10 =
    evalStoreWorldProg mlkem1024NttFastProg [] ctx io 3#64 arg mem0 := by
  dsimp only
  have h10 := kemFast_eval_pipeline ctx io 10#64 arg mem0 true false false false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := kemFast_eval_pipeline ctx io 3#64 arg mem0 true false false true false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 := kemFast_eval_pipeline ctx io 13#64 arg
    (evalStoreWorldProg mlkem1024NttFastProg [] ctx io 10#64 arg mem0).2
    false false false true false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10m := h10.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h10m
  have h3m := h3.1
  rw [swCondStep_false, swCondStep_false, swCondStep_true, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h3m
  have h13m := h13.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h13m
  have hp10 := (kemFastPrefix_eval ctx io 10#64 arg { mem := mem0 }).2.1
  have hp3  := (kemFastPrefix_eval ctx io 3#64 arg { mem := mem0 }).2.1
  have htblAgree := kemFast_eval_stage_agree kemFastTableStmt kemFastTableStmt_noCall kemFastTableStmt_defInit_noOp (w := { mem := mem0 }) hp10 hp3
  have htblInv3 := kemFastInv_preserved kemFastTableStmt kemFastTableStmt_presInv _ { mem := mem0 } hp3
  have hm10Eq : (evalStoreWorldProg mlkem1024NttFastProg [] ctx io 10#64 arg mem0).2 =
      (evalStoreWorldStmt [] kemFastTableStmt (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 3#64 arg) { mem := mem0 }).1 { mem := mem0 }).2.mem :=
    h10m.trans (congrArg World.mem htblAgree)
  have hworldEq :
      ({ mem := (evalStoreWorldProg mlkem1024NttFastProg [] ctx io 10#64 arg mem0).2 } : World) =
      (evalStoreWorldStmt [] kemFastTableStmt (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 3#64 arg) { mem := mem0 }).1 { mem := mem0 }).2 := by
    cases hst : (evalStoreWorldStmt [] kemFastTableStmt (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 3#64 arg) { mem := mem0 }).1 { mem := mem0 }).2
    simp only [World.mk.injEq]; rw [hm10Eq, hst]
  have hstep : ∀ (w1 w2 : World), w1 = w2 →
      (evalStoreWorldStmt [] kemFastMulStmt
        (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 13#64 arg) w1).1 w1).2.mem =
      (evalStoreWorldStmt [] kemFastMulStmt
        (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 13#64 arg) w2).1 w2).2.mem := by
    intro w1 w2 h; subst h; rfl
  apply Prod.ext
  · exact (h13.2.1 rfl rfl).trans (h3.2.1 rfl rfl).symm
  · refine h13m.trans ((hstep _ _ hworldEq).trans ?_)
    have hp13 := (kemFastPrefix_eval ctx io 13#64 arg (evalStoreWorldStmt [] kemFastTableStmt (evalSWStmtList kemFastPrefixStmts (initSlotEnv ctx io 3#64 arg) { mem := mem0 }).1 { mem := mem0 }).2).2.1
    exact (congrArg World.mem (kemFast_eval_stage_agree kemFastMulStmt kemFastMulStmt_noCall kemFastMulStmt_defInit_noOp hp13 htblInv3)).trans h3m.symm

/-- **Verbatim Machine-Byte Theorem (`mlkem1024NttFast_x86_bytes_op10_init_zeta`)**:
Executing `op = 10` on the 3,182-byte register-allocated binary returns `0#64`, writes the
exact FIPS 203 `pow17[m] = 17^m mod 3329` and `zeta[k] = 17^{BitRev7(k)} mod 3329` table into
`ctx[0..512)`, leaves EVERY byte outside `ctx[0..512)` (including ALL of `%io`!) completely
untouched, preserves all 6 callee-saved GPRs, and uses `≤ 176 B` stack! -/
theorem mlkem1024NttFast_x86_bytes_op10_init_zeta
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hop : init.rdx = 10#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttFastEntryPre init writable) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked mlkem1024NttFastChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.regs .rax = 0#64 ∧
      post.peakStack ≤ 176 ∧
      let heap := unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem
      MemPreservedOutside init.rdi 512 init.mem0 heap ∧
      (∀ m : Nat, m < 128 →
        (readU16 heap (init.rdi + BitVec.ofNat 64 (2 * m))).toNat = NobleMlKem1024Sem.powModQ 17 m) ∧
      (∀ k : Nat, k < 128 →
        (readU16 heap (init.rdi + 256#64 + BitVec.ofNat 64 (2 * k))).toNat =
          NobleMlKem1024Sem.powModQ 17 (bitRev7 k)) := by
  obtain ⟨steps, post, hexec, _, hlp⟩ :=
    mlkem1024NttFast_ra_pcc_sound init writable stackLimit stackMem0 havoc halign hbudget hdisj hpre
  obtain ⟨hhalt, _, _, hrax, _, hheap, _, _, _, _, _, _, _, hpk⟩ := hlp
  simp only [List.map_nil, mlkem1024NttFast_static_stack_bound] at hrax hheap hpk
  obtain ⟨hctxR, hctxW, _, _⟩ := kemFastEntryPre_spans init writable hpre
  have h10 := kemFast_eval_pipeline init.rdi init.rsi 10#64 init.rcx init.mem0
    true false false false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10m := h10.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h10m
  have hp := kemFastPrefix_eval init.rdi init.rsi 10#64 init.rcx { mem := init.mem0 }
  have htbl := kemFastTableStmt_safe_and_exact init.rdi init.rsi 10#64 init.rcx
    init.readable writable hctxR hctxW _ { mem := init.mem0 } hp.2.1
  rcases hres : evalStoreWorldStmt [] kemFastTableStmt
      (evalSWStmtList kemFastPrefixStmts (initSlotEnv init.rdi init.rsi 10#64 init.rcx) { mem := init.mem0 }).1
      { mem := init.mem0 } with ⟨eTbl, stTbl⟩
  rw [hres] at h10m htbl
  dsimp only at h10m htbl
  have hheapEq : unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem = stTbl.mem := by
    funext a
    rw [hheap a, hop, h10m]
  refine ⟨steps, post, hexec, hhalt, ?_, hpk, ?_, ?_, ?_⟩
  · rw [hrax, hop]; exact h10.2.1 rfl rfl
  · rw [hheapEq]; exact htbl.2.2.2.1
  · rw [hheapEq]; exact htbl.2.2.2.2.1
  · rw [hheapEq]; exact htbl.2.2.2.2.2

/-- **Verbatim Machine-Byte Theorem (`mlkem1024NttFast_x86_bytes_cached_op11_eq_op1`)**:
Executing `op = 10` (init zeta) followed by `op = 11` (cached-zeta Forward NTT) on the 3,182-byte
register-allocated binary preserves the entire `%ctx[0..512)` zeta table read-only AND produces
the **EXACT SAME** return value (`0#64`) and heap memory across ALL `2^64` bytes as executing
self-contained `op = 1`! -/
theorem mlkem1024NttFast_x86_bytes_cached_op11_eq_op1
    (init10 : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc10 havoc11 havoc1 : RAHavoc)
    (hop10 : init10.rdx = 10#64)
    (hdisjBuf : DisjointSpan init10.rdi 512 init10.rsi 512)
    (halign : init10.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init10.rsp0 stackLimit init10.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttFastEntryPre init10 writable) :
    ∃ (s10 : Nat) (p10 : RALinkedState) (s11 : Nat) (p11 : RALinkedState) (s1 : Nat) (p1 : RALinkedState),
      let heap10 := unifiedToHeapMem init10.rsp0 stackLimit init10.mem0 p10.mem
      let init11 := { init10 with rdx := 11#64, mem0 := heap10 }
      let init1  := { init10 with rdx := 1#64 }
      let heap11 := unifiedToHeapMem init11.rsp0 stackLimit init11.mem0 p11.mem
      let heap1  := unifiedToHeapMem init1.rsp0 stackLimit init1.mem0 p1.mem
      ExecRALinked mlkem1024NttFastChunks.flatten [] init10.readable writable havoc10 s10
        (mkInitialRAState init10 stackLimit stackMem0) p10 ∧
      ExecRALinked mlkem1024NttFastChunks.flatten [] init11.readable writable havoc11 s11
        (mkInitialRAState init11 stackLimit stackMem0) p11 ∧
      ExecRALinked mlkem1024NttFastChunks.flatten [] init1.readable writable havoc1 s1
        (mkInitialRAState init1 stackLimit stackMem0) p1 ∧
      p10.regs .rax = 0#64 ∧ p11.regs .rax = 0#64 ∧ p1.regs .rax = 0#64 ∧
      (∀ off : Nat, off < 512 → heap11 (init10.rdi + BitVec.ofNat 64 off) = heap10 (init10.rdi + BitVec.ofNat 64 off)) ∧
      (∀ a : BitVec 64, heap11 a = heap1 a) ∧
      p10.peakStack ≤ 176 ∧ p11.peakStack ≤ 176 ∧ p1.peakStack ≤ 176 := by
  obtain ⟨s10, p10, hex10, _, hlp10⟩ :=
    mlkem1024NttFast_ra_pcc_sound init10 writable stackLimit stackMem0 havoc10 halign hbudget hdisj hpre
  let heap10 := unifiedToHeapMem init10.rsp0 stackLimit init10.mem0 p10.mem
  let init11 : MemAbiInitState := { init10 with rdx := 11#64, mem0 := heap10 }
  let init1  : MemAbiInitState := { init10 with rdx := 1#64 }
  have hpre11 := kemFastEntryPre_with_op_mem hpre 11#64 heap10
  have hpre1  := kemFastEntryPre_with_op_mem hpre 1#64 init10.mem0
  obtain ⟨s11, p11, hex11, _, hlp11⟩ :=
    mlkem1024NttFast_ra_pcc_sound init11 writable stackLimit stackMem0 havoc11 halign hbudget hdisj hpre11
  obtain ⟨s1, p1, hex1, _, hlp1⟩ :=
    mlkem1024NttFast_ra_pcc_sound init1 writable stackLimit stackMem0 havoc1 halign hbudget hdisj hpre1
  obtain ⟨_, _, _, hrax10, _, hheap10, _, _, _, _, _, _, _, hpk10⟩ := hlp10
  obtain ⟨_, _, _, hrax11, _, hheap11, _, _, _, _, _, _, _, hpk11⟩ := hlp11
  obtain ⟨_, _, _, hrax1, _, hheap1, _, _, _, _, _, _, _, hpk1⟩ := hlp1
  simp only [List.map_nil, mlkem1024NttFast_static_stack_bound] at hrax10 hheap10 hpk10 hrax11 hheap11 hpk11 hrax1 hheap1 hpk1
  have hheap10Eq : heap10 = (evalStoreWorldProg mlkem1024NttFastProg [] init10.rdi init10.rsi 10#64 init10.rcx init10.mem0).2 := by
    funext a
    exact (hheap10 a).trans (congrFun (congrArg Prod.snd (evalSWProg_eq_of_args mlkem1024NttFastProg [] rfl rfl hop10 rfl rfl)) a)
  have hprog10 := evalSWProg_eq_of_args mlkem1024NttFastProg [] (rfl : init10.rdi = init10.rdi) (rfl : init10.rsi = init10.rsi) hop10 (rfl : init10.rcx = init10.rcx) (rfl : init10.mem0 = init10.mem0)
  have hprogARaw := evalSWProg_eq_of_args mlkem1024NttFastProg []
    (show init11.rdi = init10.rdi from rfl)
    (show init11.rsi = init10.rsi from rfl)
    (show init11.rdx = 11#64 from rfl)
    (show init11.rcx = init10.rcx from rfl)
    (show init11.mem0 = heap10 from rfl)
  have hprogA := evalSWProg_eq_of_args mlkem1024NttFastProg []
    (show init11.rdi = init10.rdi from rfl)
    (show init11.rsi = init10.rsi from rfl)
    (show init11.rdx = 11#64 from rfl)
    (show init11.rcx = init10.rcx from rfl)
    (show init11.mem0 = (evalStoreWorldProg mlkem1024NttFastProg [] init10.rdi init10.rsi 10#64 init10.rcx init10.mem0).2 from hheap10Eq)
  have hprogB := evalSWProg_eq_of_args mlkem1024NttFastProg []
    (show init1.rdi = init10.rdi from rfl)
    (show init1.rsi = init10.rsi from rfl)
    (show init1.rdx = 1#64 from rfl)
    (show init1.rcx = init10.rcx from rfl)
    (show init1.mem0 = init10.mem0 from rfl)
  have heqSpec := kemFast_spec_cached_op11_eq_op1 init10.rdi init10.rsi init10.rcx init10.mem0
  have h10p := kemFast_eval_pipeline init10.rdi init10.rsi 10#64 init10.rcx init10.mem0
    true false false false false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11p := kemFast_eval_pipeline init10.rdi init10.rsi 11#64 init10.rcx heap10
    false true false false false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1p := kemFast_eval_pipeline init10.rdi init10.rsi 1#64 init10.rcx init10.mem0
    true true false false false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11m := h11p.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h11m
  obtain ⟨hctxR, _, hioR, hioW⟩ := kemFastEntryPre_spans init10 writable hpre
  have hfp := kemFastNttStmt_safe_and_footprint init10.rdi init10.rsi 11#64 init10.rcx
    init10.readable writable hctxR hioR hioW _ { mem := heap10 }
    (kemFastPrefix_eval init10.rdi init10.rsi 11#64 init10.rcx { mem := heap10 }).2.1
  rcases hres : evalStoreWorldStmt [] kemFastNttStmt
      (evalSWStmtList kemFastPrefixStmts (initSlotEnv init10.rdi init10.rsi 11#64 init10.rcx) { mem := heap10 }).1
      { mem := heap10 } with ⟨eOp, stOp⟩
  rw [hres] at h11m hfp
  dsimp only at h11m hfp
  refine ⟨s10, p10, s11, p11, s1, p1, hex10, hex11, hex1, ?_, ?_, ?_, ?_, ?_, hpk10, hpk11, hpk1⟩
  · exact hrax10.trans ((congrArg Prod.fst hprog10).trans (h10p.2.1 rfl rfl))
  · exact hrax11.trans ((congrArg Prod.fst hprogARaw).trans (h11p.2.1 rfl rfl))
  · exact hrax1.trans ((congrArg Prod.fst hprogB).trans (h1p.2.1 rfl rfl))
  · intro off hoff
    have hstep := (hheap11 (init10.rdi + BitVec.ofNat 64 off)).trans (congrFun (congrArg Prod.snd hprogARaw) _)
    rw [hstep, h11m]
    exact memPreservedOutside_disjoint hfp.2.2.2
      (fun i j hi hj heq => hdisjBuf j i hj hi heq.symm) off hoff
  · intro a
    exact (hheap11 a).trans ((congrFun (congrArg Prod.snd (hprogA.trans (heqSpec.trans hprogB.symm))) a).trans (hheap1 a).symm)

/-- **Verbatim Machine-Byte Theorem (`mlkem1024NttFast_x86_bytes_cached_op12_eq_op2`)**:
Cached-zeta Inverse NTT (`op = 10` then `op = 12`) preserves `%ctx[0..512)` read-only AND agrees
across ALL `2^64` bytes with self-contained `op = 2`! -/
theorem mlkem1024NttFast_x86_bytes_cached_op12_eq_op2
    (init10 : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc10 havoc12 havoc2 : RAHavoc)
    (hop10 : init10.rdx = 10#64)
    (hdisjBuf : DisjointSpan init10.rdi 512 init10.rsi 512)
    (halign : init10.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init10.rsp0 stackLimit init10.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttFastEntryPre init10 writable) :
    ∃ (s10 : Nat) (p10 : RALinkedState) (s12 : Nat) (p12 : RALinkedState) (s2 : Nat) (p2 : RALinkedState),
      let heap10 := unifiedToHeapMem init10.rsp0 stackLimit init10.mem0 p10.mem
      let init12 := { init10 with rdx := 12#64, mem0 := heap10 }
      let init2  := { init10 with rdx := 2#64 }
      let heap12 := unifiedToHeapMem init12.rsp0 stackLimit init12.mem0 p12.mem
      let heap2  := unifiedToHeapMem init2.rsp0 stackLimit init2.mem0 p2.mem
      ExecRALinked mlkem1024NttFastChunks.flatten [] init10.readable writable havoc10 s10
        (mkInitialRAState init10 stackLimit stackMem0) p10 ∧
      ExecRALinked mlkem1024NttFastChunks.flatten [] init12.readable writable havoc12 s12
        (mkInitialRAState init12 stackLimit stackMem0) p12 ∧
      ExecRALinked mlkem1024NttFastChunks.flatten [] init2.readable writable havoc2 s2
        (mkInitialRAState init2 stackLimit stackMem0) p2 ∧
      p10.regs .rax = 0#64 ∧ p12.regs .rax = 0#64 ∧ p2.regs .rax = 0#64 ∧
      (∀ off : Nat, off < 512 → heap12 (init10.rdi + BitVec.ofNat 64 off) = heap10 (init10.rdi + BitVec.ofNat 64 off)) ∧
      (∀ a : BitVec 64, heap12 a = heap2 a) ∧
      p10.peakStack ≤ 176 ∧ p12.peakStack ≤ 176 ∧ p2.peakStack ≤ 176 := by
  obtain ⟨s10, p10, hex10, _, hlp10⟩ :=
    mlkem1024NttFast_ra_pcc_sound init10 writable stackLimit stackMem0 havoc10 halign hbudget hdisj hpre
  let heap10 := unifiedToHeapMem init10.rsp0 stackLimit init10.mem0 p10.mem
  let init12 : MemAbiInitState := { init10 with rdx := 12#64, mem0 := heap10 }
  let init2  : MemAbiInitState := { init10 with rdx := 2#64 }
  have hpre12 := kemFastEntryPre_with_op_mem hpre 12#64 heap10
  have hpre2  := kemFastEntryPre_with_op_mem hpre 2#64 init10.mem0
  obtain ⟨s12, p12, hex12, _, hlp12⟩ :=
    mlkem1024NttFast_ra_pcc_sound init12 writable stackLimit stackMem0 havoc12 halign hbudget hdisj hpre12
  obtain ⟨s2, p2, hex2, _, hlp2⟩ :=
    mlkem1024NttFast_ra_pcc_sound init2 writable stackLimit stackMem0 havoc2 halign hbudget hdisj hpre2
  obtain ⟨_, _, _, hrax10, _, hheap10, _, _, _, _, _, _, _, hpk10⟩ := hlp10
  obtain ⟨_, _, _, hrax12, _, hheap12, _, _, _, _, _, _, _, hpk12⟩ := hlp12
  obtain ⟨_, _, _, hrax2, _, hheap2, _, _, _, _, _, _, _, hpk2⟩ := hlp2
  simp only [List.map_nil, mlkem1024NttFast_static_stack_bound] at hrax10 hheap10 hpk10 hrax12 hheap12 hpk12 hrax2 hheap2 hpk2
  have hheap10Eq : heap10 = (evalStoreWorldProg mlkem1024NttFastProg [] init10.rdi init10.rsi 10#64 init10.rcx init10.mem0).2 := by
    funext a
    exact (hheap10 a).trans (congrFun (congrArg Prod.snd (evalSWProg_eq_of_args mlkem1024NttFastProg [] rfl rfl hop10 rfl rfl)) a)
  have hprog10 := evalSWProg_eq_of_args mlkem1024NttFastProg [] (rfl : init10.rdi = init10.rdi) (rfl : init10.rsi = init10.rsi) hop10 (rfl : init10.rcx = init10.rcx) (rfl : init10.mem0 = init10.mem0)
  have hprogARaw := evalSWProg_eq_of_args mlkem1024NttFastProg []
    (show init12.rdi = init10.rdi from rfl)
    (show init12.rsi = init10.rsi from rfl)
    (show init12.rdx = 12#64 from rfl)
    (show init12.rcx = init10.rcx from rfl)
    (show init12.mem0 = heap10 from rfl)
  have hprogA := evalSWProg_eq_of_args mlkem1024NttFastProg []
    (show init12.rdi = init10.rdi from rfl)
    (show init12.rsi = init10.rsi from rfl)
    (show init12.rdx = 12#64 from rfl)
    (show init12.rcx = init10.rcx from rfl)
    (show init12.mem0 = (evalStoreWorldProg mlkem1024NttFastProg [] init10.rdi init10.rsi 10#64 init10.rcx init10.mem0).2 from hheap10Eq)
  have hprogB := evalSWProg_eq_of_args mlkem1024NttFastProg []
    (show init2.rdi = init10.rdi from rfl)
    (show init2.rsi = init10.rsi from rfl)
    (show init2.rdx = 2#64 from rfl)
    (show init2.rcx = init10.rcx from rfl)
    (show init2.mem0 = init10.mem0 from rfl)
  have heqSpec := kemFast_spec_cached_op12_eq_op2 init10.rdi init10.rsi init10.rcx init10.mem0
  have h10p := kemFast_eval_pipeline init10.rdi init10.rsi 10#64 init10.rcx init10.mem0
    true false false false false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12p := kemFast_eval_pipeline init10.rdi init10.rsi 12#64 init10.rcx heap10
    false false true false false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2p := kemFast_eval_pipeline init10.rdi init10.rsi 2#64 init10.rcx init10.mem0
    true false true false false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12m := h12p.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h12m
  obtain ⟨hctxR, _, hioR, hioW⟩ := kemFastEntryPre_spans init10 writable hpre
  have hfp := kemFastInttStmt_safe_and_footprint init10.rdi init10.rsi 12#64 init10.rcx
    init10.readable writable hctxR hioR hioW _ { mem := heap10 }
    (kemFastPrefix_eval init10.rdi init10.rsi 12#64 init10.rcx { mem := heap10 }).2.1
  rcases hres : evalStoreWorldStmt [] kemFastInttStmt
      (evalSWStmtList kemFastPrefixStmts (initSlotEnv init10.rdi init10.rsi 12#64 init10.rcx) { mem := heap10 }).1
      { mem := heap10 } with ⟨eOp, stOp⟩
  rw [hres] at h12m hfp
  dsimp only at h12m hfp
  refine ⟨s10, p10, s12, p12, s2, p2, hex10, hex12, hex2, ?_, ?_, ?_, ?_, ?_, hpk10, hpk12, hpk2⟩
  · exact hrax10.trans ((congrArg Prod.fst hprog10).trans (h10p.2.1 rfl rfl))
  · exact hrax12.trans ((congrArg Prod.fst hprogARaw).trans (h12p.2.1 rfl rfl))
  · exact hrax2.trans ((congrArg Prod.fst hprogB).trans (h2p.2.1 rfl rfl))
  · intro off hoff
    have hstep := (hheap12 (init10.rdi + BitVec.ofNat 64 off)).trans (congrFun (congrArg Prod.snd hprogARaw) _)
    rw [hstep, h12m]
    exact memPreservedOutside_disjoint hfp.2.2.2
      (fun i j hi hj heq => hdisjBuf j i hj hi heq.symm) off hoff
  · intro a
    exact (hheap12 a).trans ((congrFun (congrArg Prod.snd (hprogA.trans (heqSpec.trans hprogB.symm))) a).trans (hheap2 a).symm)

/-- **Verbatim Machine-Byte Theorem (`mlkem1024NttFast_x86_bytes_cached_op13_eq_op3`)**:
Cached-zeta MultiplyNTTs (`op = 10` then `op = 13`) preserves `%ctx[0..512)` read-only AND agrees
across ALL `2^64` bytes with self-contained `op = 3`! -/
theorem mlkem1024NttFast_x86_bytes_cached_op13_eq_op3
    (init10 : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc10 havoc13 havoc3 : RAHavoc)
    (hop10 : init10.rdx = 10#64)
    (hdisjBuf : DisjointSpan init10.rdi 512 init10.rsi 1536)
    (halign : init10.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init10.rsp0 stackLimit init10.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttFastEntryPre init10 writable) :
    ∃ (s10 : Nat) (p10 : RALinkedState) (s13 : Nat) (p13 : RALinkedState) (s3 : Nat) (p3 : RALinkedState),
      let heap10 := unifiedToHeapMem init10.rsp0 stackLimit init10.mem0 p10.mem
      let init13 := { init10 with rdx := 13#64, mem0 := heap10 }
      let init3  := { init10 with rdx := 3#64 }
      let heap13 := unifiedToHeapMem init13.rsp0 stackLimit init13.mem0 p13.mem
      let heap3  := unifiedToHeapMem init3.rsp0 stackLimit init3.mem0 p3.mem
      ExecRALinked mlkem1024NttFastChunks.flatten [] init10.readable writable havoc10 s10
        (mkInitialRAState init10 stackLimit stackMem0) p10 ∧
      ExecRALinked mlkem1024NttFastChunks.flatten [] init13.readable writable havoc13 s13
        (mkInitialRAState init13 stackLimit stackMem0) p13 ∧
      ExecRALinked mlkem1024NttFastChunks.flatten [] init3.readable writable havoc3 s3
        (mkInitialRAState init3 stackLimit stackMem0) p3 ∧
      p10.regs .rax = 0#64 ∧ p13.regs .rax = 0#64 ∧ p3.regs .rax = 0#64 ∧
      (∀ off : Nat, off < 512 → heap13 (init10.rdi + BitVec.ofNat 64 off) = heap10 (init10.rdi + BitVec.ofNat 64 off)) ∧
      (∀ a : BitVec 64, heap13 a = heap3 a) ∧
      p10.peakStack ≤ 176 ∧ p13.peakStack ≤ 176 ∧ p3.peakStack ≤ 176 := by
  obtain ⟨s10, p10, hex10, _, hlp10⟩ :=
    mlkem1024NttFast_ra_pcc_sound init10 writable stackLimit stackMem0 havoc10 halign hbudget hdisj hpre
  let heap10 := unifiedToHeapMem init10.rsp0 stackLimit init10.mem0 p10.mem
  let init13 : MemAbiInitState := { init10 with rdx := 13#64, mem0 := heap10 }
  let init3  : MemAbiInitState := { init10 with rdx := 3#64 }
  have hpre13 := kemFastEntryPre_with_op_mem hpre 13#64 heap10
  have hpre3  := kemFastEntryPre_with_op_mem hpre 3#64 init10.mem0
  obtain ⟨s13, p13, hex13, _, hlp13⟩ :=
    mlkem1024NttFast_ra_pcc_sound init13 writable stackLimit stackMem0 havoc13 halign hbudget hdisj hpre13
  obtain ⟨s3, p3, hex3, _, hlp3⟩ :=
    mlkem1024NttFast_ra_pcc_sound init3 writable stackLimit stackMem0 havoc3 halign hbudget hdisj hpre3
  obtain ⟨_, _, _, hrax10, _, hheap10, _, _, _, _, _, _, _, hpk10⟩ := hlp10
  obtain ⟨_, _, _, hrax13, _, hheap13, _, _, _, _, _, _, _, hpk13⟩ := hlp13
  obtain ⟨_, _, _, hrax3, _, hheap3, _, _, _, _, _, _, _, hpk3⟩ := hlp3
  simp only [List.map_nil, mlkem1024NttFast_static_stack_bound] at hrax10 hheap10 hpk10 hrax13 hheap13 hpk13 hrax3 hheap3 hpk3
  have hheap10Eq : heap10 = (evalStoreWorldProg mlkem1024NttFastProg [] init10.rdi init10.rsi 10#64 init10.rcx init10.mem0).2 := by
    funext a
    exact (hheap10 a).trans (congrFun (congrArg Prod.snd (evalSWProg_eq_of_args mlkem1024NttFastProg [] rfl rfl hop10 rfl rfl)) a)
  have hprog10 := evalSWProg_eq_of_args mlkem1024NttFastProg [] (rfl : init10.rdi = init10.rdi) (rfl : init10.rsi = init10.rsi) hop10 (rfl : init10.rcx = init10.rcx) (rfl : init10.mem0 = init10.mem0)
  have hprogARaw := evalSWProg_eq_of_args mlkem1024NttFastProg []
    (show init13.rdi = init10.rdi from rfl)
    (show init13.rsi = init10.rsi from rfl)
    (show init13.rdx = 13#64 from rfl)
    (show init13.rcx = init10.rcx from rfl)
    (show init13.mem0 = heap10 from rfl)
  have hprogA := evalSWProg_eq_of_args mlkem1024NttFastProg []
    (show init13.rdi = init10.rdi from rfl)
    (show init13.rsi = init10.rsi from rfl)
    (show init13.rdx = 13#64 from rfl)
    (show init13.rcx = init10.rcx from rfl)
    (show init13.mem0 = (evalStoreWorldProg mlkem1024NttFastProg [] init10.rdi init10.rsi 10#64 init10.rcx init10.mem0).2 from hheap10Eq)
  have hprogB := evalSWProg_eq_of_args mlkem1024NttFastProg []
    (show init3.rdi = init10.rdi from rfl)
    (show init3.rsi = init10.rsi from rfl)
    (show init3.rdx = 3#64 from rfl)
    (show init3.rcx = init10.rcx from rfl)
    (show init3.mem0 = init10.mem0 from rfl)
  have heqSpec := kemFast_spec_cached_op13_eq_op3 init10.rdi init10.rsi init10.rcx init10.mem0
  have h10p := kemFast_eval_pipeline init10.rdi init10.rsi 10#64 init10.rcx init10.mem0
    true false false false false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13p := kemFast_eval_pipeline init10.rdi init10.rsi 13#64 init10.rcx heap10
    false false false true false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3p := kemFast_eval_pipeline init10.rdi init10.rsi 3#64 init10.rcx init10.mem0
    true false false true false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13m := h13p.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h13m
  obtain ⟨hctxR, _, hioR, hioW⟩ := kemFastEntryPre_spans init10 writable hpre
  have hfp := kemFastMulStmt_safe_and_footprint init10.rdi init10.rsi 13#64 init10.rcx
    init10.readable writable hctxR hioR hioW _ { mem := heap10 }
    (kemFastPrefix_eval init10.rdi init10.rsi 13#64 init10.rcx { mem := heap10 }).2.1
  rcases hres : evalStoreWorldStmt [] kemFastMulStmt
      (evalSWStmtList kemFastPrefixStmts (initSlotEnv init10.rdi init10.rsi 13#64 init10.rcx) { mem := heap10 }).1
      { mem := heap10 } with ⟨eOp, stOp⟩
  rw [hres] at h13m hfp
  dsimp only at h13m hfp
  refine ⟨s10, p10, s13, p13, s3, p3, hex10, hex13, hex3, ?_, ?_, ?_, ?_, ?_, hpk10, hpk13, hpk3⟩
  · exact hrax10.trans ((congrArg Prod.fst hprog10).trans (h10p.2.1 rfl rfl))
  · exact hrax13.trans ((congrArg Prod.fst hprogARaw).trans (h13p.2.1 rfl rfl))
  · exact hrax3.trans ((congrArg Prod.fst hprogB).trans (h3p.2.1 rfl rfl))
  · intro off hoff
    have hstep := (hheap13 (init10.rdi + BitVec.ofNat 64 off)).trans (congrFun (congrArg Prod.snd hprogARaw) _)
    rw [hstep, h13m]
    exact memPreservedOutside_disjoint hfp.2.2.2
      (fun i j hi hj heq => hdisjBuf j i hj hi heq.symm) off hoff
  · intro a
    exact (hheap13 a).trans ((congrFun (congrArg Prod.snd (hprogA.trans (heqSpec.trans hprogB.symm))) a).trans (hheap3 a).symm)

/-- **Verbatim Machine-Byte Fail-Closed Invalid Op (`mlkem1024NttFast_x86_bytes_unknown_op_fail_closed`)**:
For EVERY `op ∉ {1, 2, 3, 4, 5, 10, 11, 12, 13}`, returns `-44#64` with ZERO memory mutation! -/
theorem mlkem1024NttFast_x86_bytes_unknown_op_fail_closed
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hunk : init.rdx ≠ 1#64 ∧ init.rdx ≠ 2#64 ∧ init.rdx ≠ 3#64 ∧ init.rdx ≠ 4#64 ∧
            init.rdx ≠ 5#64 ∧ init.rdx ≠ 10#64 ∧ init.rdx ≠ 11#64 ∧ init.rdx ≠ 12#64 ∧
            init.rdx ≠ 13#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttFastEntryPre init writable) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked mlkem1024NttFastChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.regs .rax = (-44 : BitVec 64) ∧
      (∀ a : BitVec 64, unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem a = init.mem0 a) ∧
      post.peakStack ≤ 176 := by
  obtain ⟨steps, post, hexec, _, hlp⟩ :=
    mlkem1024NttFast_ra_pcc_sound init writable stackLimit stackMem0 havoc halign hbudget hdisj hpre
  obtain ⟨hhalt, _, _, hrax, _, hheap, _, _, _, _, _, _, _, hpk⟩ := hlp
  simp only [List.map_nil, mlkem1024NttFast_static_stack_bound] at hrax hheap hpk
  rcases hunk with ⟨h1, h2, h3, h4, h5, h10, h11, h12, h13⟩
  have hb1 : (init.rdx == 1#64) = false := beq_false_of_ne h1
  have hb2 : (init.rdx == 2#64) = false := beq_false_of_ne h2
  have hb3 : (init.rdx == 3#64) = false := beq_false_of_ne h3
  have hb4 : (init.rdx == 4#64) = false := beq_false_of_ne h4
  have hb5 : (init.rdx == 5#64) = false := beq_false_of_ne h5
  have hb10 : (init.rdx == 10#64) = false := beq_false_of_ne h10
  have hb11 : (init.rdx == 11#64) = false := beq_false_of_ne h11
  have hb12 : (init.rdx == 12#64) = false := beq_false_of_ne h12
  have hb13 : (init.rdx == 13#64) = false := beq_false_of_ne h13
  have hp := kemFast_eval_pipeline init.rdi init.rsi init.rdx init.rcx init.mem0
    false false false false false false
    (by simp [hb1, hb2, hb3, hb10]) (by simp [hb1, hb11]) (by simp [hb2, hb12])
    (by simp [hb3, hb13]) (by simp [hb4]) (by simp [hb5])
  have hpm := hp.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false] at hpm
  refine ⟨steps, post, hexec, hhalt, ?_, ?_, hpk⟩
  · rw [hrax]; exact hp.2.1 rfl rfl
  · intro a; rw [hheap a, hpm]

/-- **Verbatim Machine-Byte Universal Barrett Reduction (`op = 5`)**:
For EVERY `0 ≤ arg < 2^28`, returns exact `arg % 3329` with ZERO memory mutation! -/
theorem mlkem1024NttFast_x86_bytes_op5_barrettReduce_eq
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hop : init.rdx = 5#64)
    (harg : init.rcx.toNat < 2 ^ 28)
    (halign : init.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttFastEntryPre init writable) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked mlkem1024NttFastChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.regs .rax = BitVec.ofNat 64 (init.rcx.toNat % 3329) ∧
      (∀ a : BitVec 64, unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem a = init.mem0 a) ∧
      post.peakStack ≤ 176 := by
  obtain ⟨steps, post, hexec, _, hlp⟩ :=
    mlkem1024NttFast_ra_pcc_sound init writable stackLimit stackMem0 havoc halign hbudget hdisj hpre
  obtain ⟨hhalt, _, _, hrax, _, hheap, _, _, _, _, _, _, _, hpk⟩ := hlp
  simp only [List.map_nil, mlkem1024NttFast_static_stack_bound] at hrax hheap hpk
  have hp := kemFast_eval_pipeline init.rdi init.rsi 5#64 init.rcx init.mem0
    false false false false false true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpm := hp.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at hpm
  have hi0 := (kemFastPrefix_eval init.rdi init.rsi 5#64 init.rcx { mem := init.mem0 }).2.1
  have hOp5Mem : ∀ e, (evalStoreWorldStmt [] kemFastOp5Stmt e { mem := init.mem0 }).2 = { mem := init.mem0 } := by
    intro e; unfold kemFastOp5Stmt; rw [evalStoreWorldStmt_seq_eq]; exact evalSWStmtList_pure_mem _ (by decide) e _
  refine ⟨steps, post, hexec, hhalt, ?_, ?_, hpk⟩
  · rw [hrax, hop, hp.2.2.2 rfl rfl rfl rfl rfl rfl]
    unfold kemFastOp5Stmt
    rw [evalStoreWorldStmt_seq_eq]
    repeat (rw [evalSWList_binOp]; simp only [evalScalarBinOp, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hi0.s3, hi0.s18, hi0.s26, hi0.s28])
    rw [evalSWStmtList_nil]; simp only [updateSlot_apply, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have h1 : (init.rcx * 330282857#64).toNat = init.rcx.toNat * 330282857 := by
      rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
    have h2 : ((init.rcx * 330282857#64) >>> ((40#64).toNat % 64)).toNat = init.rcx.toNat / 3329 := by
      rw [BitVec.toNat_ushiftRight, h1]
      exact kemExactBarrett40_quot_eq init.rcx.toNat harg
    have h3 : (((init.rcx * 330282857#64) >>> ((40#64).toNat % 64)) * 3329#64).toNat =
              (init.rcx.toNat / 3329) * 3329 := by
      rw [BitVec.toNat_mul, h2]; simp only [BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_sub, h3]
    simp only [BitVec.toNat_ofNat]
    omega
  · intro a; rw [hheap a, hop, hpm, hOp5Mem]

/-- **Verbatim Machine-Byte Universal Montgomery Reduction (`op = 4`)**:
For EVERY `0 ≤ arg < 3329 * 65536`, returns exact `NobleMlKem1024Sem.montReduce arg`
(`< 3329`, `(res * 65536) % 3329 = arg % 3329`) with ZERO memory mutation! -/
theorem mlkem1024NttFast_x86_bytes_op4_montReduce_eq
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hop : init.rdx = 4#64)
    (harg : init.rcx.toNat < 3329 * 65536)
    (halign : init.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttFastEntryPre init writable) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked mlkem1024NttFastChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.regs .rax = BitVec.ofNat 64 (NobleMlKem1024Sem.montReduce init.rcx.toNat) ∧
      (∀ a : BitVec 64, unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem a = init.mem0 a) ∧
      post.peakStack ≤ 176 := by
  obtain ⟨steps, post, hexec, _, hlp⟩ :=
    mlkem1024NttFast_ra_pcc_sound init writable stackLimit stackMem0 havoc halign hbudget hdisj hpre
  obtain ⟨hhalt, _, _, hrax, _, hheap, _, _, _, _, _, _, _, hpk⟩ := hlp
  simp only [List.map_nil, mlkem1024NttFast_static_stack_bound] at hrax hheap hpk
  have hp := kemFast_eval_pipeline init.rdi init.rsi 4#64 init.rcx init.mem0
    false false false false true false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpm := hp.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at hpm
  have hi0 := (kemFastPrefix_eval init.rdi init.rsi 4#64 init.rcx { mem := init.mem0 }).2.1
  have hOp4Mem : ∀ e, (evalStoreWorldStmt [] kemFastOp4Stmt e { mem := init.mem0 }).2 = { mem := init.mem0 } := by
    intro e; unfold kemFastOp4Stmt; rw [evalStoreWorldStmt_seq_eq]; exact evalSWStmtList_pure_mem _ (by decide) e _
  refine ⟨steps, post, hexec, hhalt, ?_, ?_, hpk⟩
  · rw [hrax, hop, hp.2.2.1 rfl rfl rfl rfl rfl rfl]
    unfold kemFastOp4Stmt
    rw [evalStoreWorldStmt_seq_eq]
    repeat (rw [evalSWList_binOp]; simp only [evalScalarBinOp, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hi0.s3, hi0.s16, hi0.s25, hi0.s26, hi0.s29])
    rw [evalSWStmtList_nil]; simp only [updateSlot_apply, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    unfold NobleMlKem1024Sem.montReduce NobleMlKem1024Sem.q NobleMlKem1024Sem.montQInv
    have hm1 : (init.rcx * 3327#64).toNat = init.rcx.toNat * 3327 := by
      rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
    have hmEq : ((init.rcx * 3327#64) &&& 0xffff#64).toNat = (init.rcx.toNat * 3327) % 65536 := by
      rw [BitVec.toNat_and, hm1]
      change (init.rcx.toNat * 3327) &&& (2 ^ 16 - 1) = (init.rcx.toNat * 3327) % 2 ^ 16
      exact Nat.and_two_pow_sub_one_eq_mod (init.rcx.toNat * 3327) 16
    have hmLt : (init.rcx.toNat * 3327) % 65536 < 65536 := Nat.mod_lt _ (by decide)
    have hmulQ : (((init.rcx * 3327#64) &&& 0xffff#64) * 3329#64).toNat = ((init.rcx.toNat * 3327) % 65536) * 3329 := by
      rw [BitVec.toNat_mul, hmEq]; simp only [BitVec.toNat_ofNat]; omega
    have haddQ : (init.rcx + ((init.rcx * 3327#64) &&& 0xffff#64) * 3329#64).toNat =
        init.rcx.toNat + ((init.rcx.toNat * 3327) % 65536) * 3329 := by
      rw [BitVec.toNat_add, hmulQ]; omega
    have htEq : ((init.rcx + ((init.rcx * 3327#64) &&& 0xffff#64) * 3329#64) >>> ((16#64).toNat % 64)).toNat =
                (init.rcx.toNat + ((init.rcx.toNat * 3327) % 65536) * 3329) / 65536 := by
      rw [BitVec.toNat_ushiftRight, haddQ]
      change (init.rcx.toNat + ((init.rcx.toNat * 3327) % 65536) * 3329) >>> 16 =
             (init.rcx.toNat + ((init.rcx.toNat * 3327) % 65536) * 3329) / 2 ^ 16
      exact Nat.shiftRight_eq_div_pow _ 16
    let tBv := (init.rcx + ((init.rcx * 3327#64) &&& 0xffff#64) * 3329#64) >>> ((16#64).toNat % 64)
    let tNat := (init.rcx.toNat + ((init.rcx.toNat * 3327) % 65536) * 3329) / 65536
    have htLt : tNat < 6658 := by omega
    change (tBv - (if BitVec.ule 3329#64 tBv then 1#64 else 0#64) * 3329#64).toNat =
      (BitVec.ofNat 64 (if tNat ≥ 3329 then tNat - 3329 else tNat)).toNat
    by_cases hge : 3329 ≤ tNat
    · have hule : BitVec.ule 3329#64 tBv = true := by
        simp only [BitVec.ule, show tBv.toNat = tNat from htEq, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
      rw [hule, if_pos rfl, if_pos hge, BitVec.toNat_sub, BitVec.toNat_mul]
      change (2 ^ 64 - ((1#64).toNat * (3329#64).toNat) % 2 ^ 64 + tBv.toNat) % 2 ^ 64 = (BitVec.ofNat 64 (tNat - 3329)).toNat
      rw [show tBv.toNat = tNat from htEq]
      simp only [BitVec.toNat_ofNat]; omega
    · have hule : BitVec.ule 3329#64 tBv = false := by
        simp only [BitVec.ule, show tBv.toNat = tNat from htEq, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
      rw [hule, if_neg (by decide), if_neg hge, BitVec.toNat_sub, BitVec.toNat_mul]
      change (2 ^ 64 - ((0#64).toNat * (3329#64).toNat) % 2 ^ 64 + tBv.toNat) % 2 ^ 64 = (BitVec.ofNat 64 tNat).toNat
      rw [show tBv.toNat = tNat from htEq]
      simp only [BitVec.toNat_ofNat]; omega
  · intro a; rw [hheap a, hop, hpm, hOp4Mem]


/-! ============================================================================
    SECTION 4: ML-DSA-87 Fast Register-Allocated NTT (`ml_dsa87_ntt_fast.nssa`)
               — `SWProgSafe`, `validateRALinked_sound`, Exact FIPS 204 `op = 10`
                 Montgomery Zeta Table, Cached-Zeta Equivalence (`op = 10 -> 11/12/13`),
                 Universal `op = 4`/`5`, and Fail-Closed Invalid Op (`-44`)
============================================================================ -/

private structure DsaFastInv (ctx io op arg : BitVec 64) (e : SlotEnv) : Prop where
  s0  : e 0 = ctx
  s1  : e 1 = io
  s2  : e 2 = op
  s3  : e 3 = arg
  s4  : e 4 = 0#64
  s5  : e 5 = 1#64
  s6  : e 6 = 2#64
  s7  : e 7 = 3#64
  s8  : e 8 = 4#64
  s9  : e 9 = 5#64
  s10 : e 10 = 6#64
  s11 : e 11 = 7#64
  s12 : e 12 = 8#64
  s13 : e 13 = 10#64
  s14 : e 14 = 11#64
  s15 : e 15 = 12#64
  s16 : e 16 = 13#64
  s17 : e 17 = 32#64
  s18 : e 18 = 54#64
  s19 : e 19 = 63#64
  s20 : e 20 = 128#64
  s21 : e 21 = 255#64
  s22 : e 22 = 256#64
  s23 : e 23 = 1024#64
  s24 : e 24 = 2048#64
  s25 : e 25 = 0xffffffff#64
  s26 : e 26 = 8380417#64
  s27 : e 27 = 4236238847#64
  s28 : e 28 = 4193792#64
  s29 : e 29 = 2365951#64
  s30 : e 30 = 2091667#64
  s31 : e 31 = 16382#64
  s32 : e 32 = 2149582593#64
  s33 : e 33 = ctx + 1024#64
  s34 : e 34 = io + 1024#64
  s35 : e 35 = io + 2048#64

private def dsaInvSlots : List Nat := List.range 36

private def dsaNoOpSlots : List Nat := [0, 1, 3] ++ (List.range 32).map (· + 4)

private theorem dsaFastInv_update_ge36 {ctx io op arg : BitVec 64} {e : SlotEnv}
    (h : DsaFastInv ctx io op arg e) {s : Nat} (hs : 36 ≤ s) {v : BitVec 64} :
    DsaFastInv ctx io op arg (updateSlot e s v) := by
  have hne : ∀ k < 36, updateSlot e s v k = e k := fun k hk => updateSlot_ne (by omega)
  exact ⟨(hne 0 (by omega)).trans h.s0, (hne 1 (by omega)).trans h.s1,
         (hne 2 (by omega)).trans h.s2, (hne 3 (by omega)).trans h.s3,
         (hne 4 (by omega)).trans h.s4, (hne 5 (by omega)).trans h.s5,
         (hne 6 (by omega)).trans h.s6, (hne 7 (by omega)).trans h.s7,
         (hne 8 (by omega)).trans h.s8, (hne 9 (by omega)).trans h.s9,
         (hne 10 (by omega)).trans h.s10, (hne 11 (by omega)).trans h.s11,
         (hne 12 (by omega)).trans h.s12, (hne 13 (by omega)).trans h.s13,
         (hne 14 (by omega)).trans h.s14, (hne 15 (by omega)).trans h.s15,
         (hne 16 (by omega)).trans h.s16, (hne 17 (by omega)).trans h.s17,
         (hne 18 (by omega)).trans h.s18, (hne 19 (by omega)).trans h.s19,
         (hne 20 (by omega)).trans h.s20, (hne 21 (by omega)).trans h.s21,
         (hne 22 (by omega)).trans h.s22, (hne 23 (by omega)).trans h.s23,
         (hne 24 (by omega)).trans h.s24, (hne 25 (by omega)).trans h.s25,
         (hne 26 (by omega)).trans h.s26, (hne 27 (by omega)).trans h.s27,
         (hne 28 (by omega)).trans h.s28, (hne 29 (by omega)).trans h.s29,
         (hne 30 (by omega)).trans h.s30, (hne 31 (by omega)).trans h.s31,
         (hne 32 (by omega)).trans h.s32, (hne 33 (by omega)).trans h.s33,
         (hne 34 (by omega)).trans h.s34, (hne 35 (by omega)).trans h.s35⟩

private theorem dsaFastInv_of_agree {ctx io op arg : BitVec 64} {e1 e2 : SlotEnv}
    (h1 : DsaFastInv ctx io op arg e1) (hag : ∀ k < 36, e2 k = e1 k) :
    DsaFastInv ctx io op arg e2 :=
  ⟨(hag 0 (by omega)).trans h1.s0, (hag 1 (by omega)).trans h1.s1,
   (hag 2 (by omega)).trans h1.s2, (hag 3 (by omega)).trans h1.s3,
   (hag 4 (by omega)).trans h1.s4, (hag 5 (by omega)).trans h1.s5,
   (hag 6 (by omega)).trans h1.s6, (hag 7 (by omega)).trans h1.s7,
   (hag 8 (by omega)).trans h1.s8, (hag 9 (by omega)).trans h1.s9,
   (hag 10 (by omega)).trans h1.s10, (hag 11 (by omega)).trans h1.s11,
   (hag 12 (by omega)).trans h1.s12, (hag 13 (by omega)).trans h1.s13,
   (hag 14 (by omega)).trans h1.s14, (hag 15 (by omega)).trans h1.s15,
   (hag 16 (by omega)).trans h1.s16, (hag 17 (by omega)).trans h1.s17,
   (hag 18 (by omega)).trans h1.s18, (hag 19 (by omega)).trans h1.s19,
   (hag 20 (by omega)).trans h1.s20, (hag 21 (by omega)).trans h1.s21,
   (hag 22 (by omega)).trans h1.s22, (hag 23 (by omega)).trans h1.s23,
   (hag 24 (by omega)).trans h1.s24, (hag 25 (by omega)).trans h1.s25,
   (hag 26 (by omega)).trans h1.s26, (hag 27 (by omega)).trans h1.s27,
   (hag 28 (by omega)).trans h1.s28, (hag 29 (by omega)).trans h1.s29,
   (hag 30 (by omega)).trans h1.s30, (hag 31 (by omega)).trans h1.s31,
   (hag 32 (by omega)).trans h1.s32, (hag 33 (by omega)).trans h1.s33,
   (hag 34 (by omega)).trans h1.s34, (hag 35 (by omega)).trans h1.s35⟩

private theorem dsaFastInv_preserved {ctx io op arg : BitVec 64} (stmt : StoreWorldStmt)
    (hcheck : dsaInvSlots.all (fun s => swSlotNotWritten s stmt) = true)
    (e : SlotEnv) (w : World) (hinv : DsaFastInv ctx io op arg e) :
    DsaFastInv ctx io op arg (evalStoreWorldStmt [] stmt e w).1 := by
  apply dsaFastInv_of_agree hinv
  intro k hk
  have hmem : k ∈ dsaInvSlots := by simp [dsaInvSlots, hk]
  have hnw : swSlotNotWritten k stmt = true := (List.all_eq_true.mp hcheck) k hmem
  exact evalStoreWorldStmt_preserves_unwritten [] stmt k hnw e w

private theorem dsaFastInv_agree_noOp {ctx io op1 op2 arg : BitVec 64} {e1 e2 : SlotEnv}
    (h1 : DsaFastInv ctx io op1 arg e1) (h2 : DsaFastInv ctx io op2 arg e2) :
    ∀ s, s ∈ dsaNoOpSlots → e1 s = e2 s := by
  intro s hs
  simp only [dsaNoOpSlots, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hs
  rcases hs with ((rfl | rfl | rfl) | ⟨k, hk, rfl⟩)
  · exact h1.s0.trans h2.s0.symm
  · exact h1.s1.trans h2.s1.symm
  · exact h1.s3.trans h2.s3.symm
  · match k with
    | 0  => exact h1.s4.trans h2.s4.symm
    | 1  => exact h1.s5.trans h2.s5.symm
    | 2  => exact h1.s6.trans h2.s6.symm
    | 3  => exact h1.s7.trans h2.s7.symm
    | 4  => exact h1.s8.trans h2.s8.symm
    | 5  => exact h1.s9.trans h2.s9.symm
    | 6  => exact h1.s10.trans h2.s10.symm
    | 7  => exact h1.s11.trans h2.s11.symm
    | 8  => exact h1.s12.trans h2.s12.symm
    | 9  => exact h1.s13.trans h2.s13.symm
    | 10 => exact h1.s14.trans h2.s14.symm
    | 11 => exact h1.s15.trans h2.s15.symm
    | 12 => exact h1.s16.trans h2.s16.symm
    | 13 => exact h1.s17.trans h2.s17.symm
    | 14 => exact h1.s18.trans h2.s18.symm
    | 15 => exact h1.s19.trans h2.s19.symm
    | 16 => exact h1.s20.trans h2.s20.symm
    | 17 => exact h1.s21.trans h2.s21.symm
    | 18 => exact h1.s22.trans h2.s22.symm
    | 19 => exact h1.s23.trans h2.s23.symm
    | 20 => exact h1.s24.trans h2.s24.symm
    | 21 => exact h1.s25.trans h2.s25.symm
    | 22 => exact h1.s26.trans h2.s26.symm
    | 23 => exact h1.s27.trans h2.s27.symm
    | 24 => exact h1.s28.trans h2.s28.symm
    | 25 => exact h1.s29.trans h2.s29.symm
    | 26 => exact h1.s30.trans h2.s30.symm
    | 27 => exact h1.s31.trans h2.s31.symm
    | 28 => exact h1.s32.trans h2.s32.symm
    | 29 => exact h1.s33.trans h2.s33.symm
    | 30 => exact h1.s34.trans h2.s34.symm
    | 31 => exact h1.s35.trans h2.s35.symm
    | _ + 32 => omega

private theorem dsaFastPrefix_eval (ctx io op arg : BitVec 64) (st : World) :
    (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io op arg) st).2 = st ∧
    DsaFastInv ctx io op arg (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io op arg) st).1 ∧
    (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io op arg) st).1 36 = (-44 : BitVec 64) := by
  refine ⟨rfl, ?_, rfl⟩
  exact
    { s0 := rfl, s1 := rfl, s2 := rfl, s3 := rfl, s4 := rfl, s5 := rfl, s6 := rfl,
      s7 := rfl, s8 := rfl, s9 := rfl, s10 := rfl, s11 := rfl, s12 := rfl, s13 := rfl,
      s14 := rfl, s15 := rfl, s16 := rfl, s17 := rfl, s18 := rfl, s19 := rfl, s20 := rfl,
      s21 := rfl, s22 := rfl, s23 := rfl, s24 := rfl, s25 := rfl, s26 := rfl, s27 := rfl,
      s28 := rfl, s29 := rfl, s30 := rfl, s31 := rfl, s32 := rfl, s33 := rfl, s34 := rfl,
      s35 := rfl }

/-- Exact 64-bit unsigned Montgomery reduction matching `NobleMlDsa87Sem.montReduce` for all `a < 8380417 * 2^32`. -/
private theorem dsaFastMontReduce_bv (a : BitVec 64) (ha : a.toNat < 8380417 * 2 ^ 32) :
    let u1 := (a * 4236238847#64) &&& 0xffffffff#64
    let t := (a + u1 * 8380417#64) >>> ((32#64).toNat % 64)
    t - (if BitVec.ule 8380417#64 t then 1#64 else 0#64) * 8380417#64 =
    BitVec.ofNat 64 (NobleMlDsa87Sem.montReduce a.toNat) := by
  dsimp only
  apply BitVec.eq_of_toNat_eq
  unfold NobleMlDsa87Sem.montReduce NobleMlDsa87Sem.q NobleMlDsa87Sem.montQInv
  have hmEq : ((a * 4236238847#64) &&& 0xffffffff#64).toNat = (a.toNat * 4236238847) % (2 ^ 32) := by
    rw [BitVec.toNat_and, BitVec.toNat_mul]
    simp only [BitVec.toNat_ofNat]
    have hmask : ((a.toNat * 4236238847) % 2 ^ 64) &&& (2 ^ 32 - 1) = ((a.toNat * 4236238847) % 2 ^ 64) % 2 ^ 32 :=
      Nat.and_two_pow_sub_one_eq_mod _ 32
    change ((a.toNat * 4236238847) % 2 ^ 64) &&& (2 ^ 32 - 1) = (a.toNat * 4236238847) % 2 ^ 32
    rw [hmask]
    omega
  have hmLt : (a.toNat * 4236238847) % (2 ^ 32) < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hmulQ : (((a * 4236238847#64) &&& 0xffffffff#64) * 8380417#64).toNat =
      ((a.toNat * 4236238847) % (2 ^ 32)) * 8380417 := by
    rw [BitVec.toNat_mul, hmEq]; simp only [BitVec.toNat_ofNat]; omega
  have haddQ : (a + ((a * 4236238847#64) &&& 0xffffffff#64) * 8380417#64).toNat =
      a.toNat + ((a.toNat * 4236238847) % (2 ^ 32)) * 8380417 := by
    rw [BitVec.toNat_add, hmulQ]; omega
  have htEq : ((a + ((a * 4236238847#64) &&& 0xffffffff#64) * 8380417#64) >>> ((32#64).toNat % 64)).toNat =
      (a.toNat + ((a.toNat * 4236238847) % (2 ^ 32)) * 8380417) / (2 ^ 32) := by
    rw [BitVec.toNat_ushiftRight, haddQ]
    change (a.toNat + ((a.toNat * 4236238847) % (2 ^ 32)) * 8380417) >>> 32 =
           (a.toNat + ((a.toNat * 4236238847) % (2 ^ 32)) * 8380417) / (2 ^ 32)
    exact Nat.shiftRight_eq_div_pow _ 32
  let tBv := (a + ((a * 4236238847#64) &&& 0xffffffff#64) * 8380417#64) >>> ((32#64).toNat % 64)
  let tNat := (a.toNat + ((a.toNat * 4236238847) % (2 ^ 32)) * 8380417) / (2 ^ 32)
  have htLt : tNat < 2 * 8380417 := by omega
  change (tBv - (if BitVec.ule 8380417#64 tBv then 1#64 else 0#64) * 8380417#64).toNat =
    (BitVec.ofNat 64 (if tNat ≥ 8380417 then tNat - 8380417 else tNat)).toNat
  by_cases hge : 8380417 ≤ tNat
  · have hule : BitVec.ule 8380417#64 tBv = true := by
      simp only [BitVec.ule, show tBv.toNat = tNat from htEq, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    rw [hule, if_pos rfl, if_pos hge, BitVec.toNat_sub, BitVec.toNat_mul]
    change (2 ^ 64 - ((1#64).toNat * (8380417#64).toNat) % 2 ^ 64 + tBv.toNat) % 2 ^ 64 =
      (BitVec.ofNat 64 (tNat - 8380417)).toNat
    rw [show tBv.toNat = tNat from htEq]
    simp only [BitVec.toNat_ofNat]; omega
  · have hule : BitVec.ule 8380417#64 tBv = false := by
      simp only [BitVec.ule, show tBv.toNat = tNat from htEq, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    rw [hule, if_neg (by decide), if_neg hge, BitVec.toNat_sub, BitVec.toNat_mul]
    change (2 ^ 64 - ((0#64).toNat * (8380417#64).toNat) % 2 ^ 64 + tBv.toNat) % 2 ^ 64 =
      (BitVec.ofNat 64 tNat).toNat
    rw [show tBv.toNat = tNat from htEq]
    simp only [BitVec.toNat_ofNat]; omega

/-- Exact Montgomery multiplication step for FIPS 204 zeta powers:
for any `x < 8380417`, `montReduce (x * 2091667) = (x * 1753) % 8380417`,
since `2091667 = (1753 * 2^32) % 8380417` and `(2^32 * 8265825) % 8380417 = 1`! -/
private theorem dsaFastMontMulZetaStep (x : Nat) (hx : x < 8380417) :
    NobleMlDsa87Sem.montReduce (x * 2091667) = (x * 1753) % 8380417 := by
  have hlt : x * 2091667 < NobleMlDsa87Sem.q * (2 ^ 32) := by
    unfold NobleMlDsa87Sem.q; omega
  have hredLt : NobleMlDsa87Sem.montReduce (x * 2091667) < 8380417 :=
    NobleMlDsa87Sem.montReduce_lt_q (x * 2091667) hlt
  have hmod : (NobleMlDsa87Sem.montReduce (x * 2091667) * (2 ^ 32)) % 8380417 = (x * 2091667) % 8380417 :=
    NobleMlDsa87Sem.montReduce_mod_eq (x * 2091667) hlt
  have hcongr : (NobleMlDsa87Sem.montReduce (x * 2091667) * (2 ^ 32) * 8265825) % 8380417 =
      (x * 2091667 * 8265825) % 8380417 := by
    rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
  have h1 : (NobleMlDsa87Sem.montReduce (x * 2091667) * (2 ^ 32) * 8265825) % 8380417 =
      NobleMlDsa87Sem.montReduce (x * 2091667) := by
    rw [Nat.mul_assoc, Nat.mul_mod, show (2 ^ 32 * 8265825) % 8380417 = 1 by decide,
        Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hredLt]
  have h2 : (x * 2091667 * 8265825) % 8380417 = (x * 1753) % 8380417 := by
    rw [Nat.mul_assoc, Nat.mul_mod, show (2091667 * 8265825) % 8380417 = 1753 % 8380417 by decide, ← Nat.mul_mod]
  rw [← h1, hcongr, h2]

/-- Exact Montgomery-form power of `1753` mod `8380417`: `(1753^m * 2^32) % 8380417`. -/
private def dsaPowZetaMont (m : Nat) : Nat :=
  (NobleMlDsa87Sem.powModQ 1753 m * (2 ^ 32)) % 8380417

private theorem dsaPowZetaMont_zero : dsaPowZetaMont 0 = 4193792 := by decide

private theorem dsaPowZetaMont_lt (m : Nat) : dsaPowZetaMont m < 8380417 :=
  Nat.mod_lt _ (by decide)

private theorem dsaPowZetaMont_succ (m : Nat) :
    (dsaPowZetaMont m * 1753) % 8380417 = dsaPowZetaMont (m + 1) := by
  unfold dsaPowZetaMont
  simp only [NobleMlDsa87Sem.powModQ, NobleMlDsa87Sem.q]
  have h1 : (((NobleMlDsa87Sem.powModQ 1753 m * 2 ^ 32) % 8380417) * 1753) % 8380417 =
      (NobleMlDsa87Sem.powModQ 1753 m * 2 ^ 32 * 1753) % 8380417 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h2 : (((NobleMlDsa87Sem.powModQ 1753 m * 1753) % 8380417) * 2 ^ 32) % 8380417 =
      (NobleMlDsa87Sem.powModQ 1753 m * 1753 * 2 ^ 32) % 8380417 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h1, h2]
  congr 1; rw [Nat.mul_right_comm]

private theorem dsaFastBitRev8_bv (k : Nat) (hk : k < 256) :
    let kv := BitVec.ofNat 64 k
    ((((((((kv &&& 1#64) <<< ((7#64).toNat % 64)) |||
      (((kv >>> ((1#64).toNat % 64)) &&& 1#64) <<< ((6#64).toNat % 64))) |||
      (((kv >>> ((2#64).toNat % 64)) &&& 1#64) <<< ((5#64).toNat % 64))) |||
      (((kv >>> ((3#64).toNat % 64)) &&& 1#64) <<< ((4#64).toNat % 64))) |||
      (((kv >>> ((4#64).toNat % 64)) &&& 1#64) <<< ((3#64).toNat % 64))) |||
      (((kv >>> ((5#64).toNat % 64)) &&& 1#64) <<< ((2#64).toNat % 64))) |||
      (((kv >>> ((6#64).toNat % 64)) &&& 1#64) <<< ((1#64).toNat % 64))) |||
      ((kv >>> ((7#64).toNat % 64)) &&& 1#64) =
    BitVec.ofNat 64 (bitRev8 k) := by
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hbit : ∀ s : Nat, s < 8 →
      ((BitVec.ofNat 64 k >>> s) &&& 1#64).toNat = (k >>> s) &&& 1 := by
    intro s _
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
  have hsh : ∀ s sh : Nat, s < 8 → sh < 8 →
      (((BitVec.ofNat 64 k >>> s) &&& 1#64) <<< sh).toNat = ((k >>> s) &&& 1) <<< sh := by
    intro s sh hs hsh
    rw [BitVec.toNat_shiftLeft, hbit s hs]
    have hb : (k >>> s) &&& 1 ≤ 1 := Nat.and_le_right
    have hp : 2 ^ sh ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : ((k >>> s) &&& 1) <<< sh < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hb hp) (by decide)
    exact Nat.mod_eq_of_lt hlt
  have h0 : (((BitVec.ofNat 64 k &&& 1#64) <<< 7)).toNat = (k &&& 1) <<< 7 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
    have hb : k &&& 1 ≤ 1 := Nat.and_le_right
    have hlt : (k &&& 1) <<< 7 < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hb) (by decide)
    exact Nat.mod_eq_of_lt hlt
  have hmod : bitRev8 k < 2 ^ 64 := Nat.lt_trans (bitRev8_lt_256 k) (by decide)
  change (((((((((BitVec.ofNat 64 k &&& 1#64) <<< 7) |||
      (((BitVec.ofNat 64 k >>> 1) &&& 1#64) <<< 6)) |||
      (((BitVec.ofNat 64 k >>> 2) &&& 1#64) <<< 5)) |||
      (((BitVec.ofNat 64 k >>> 3) &&& 1#64) <<< 4)) |||
      (((BitVec.ofNat 64 k >>> 4) &&& 1#64) <<< 3)) |||
      (((BitVec.ofNat 64 k >>> 5) &&& 1#64) <<< 2)) |||
      (((BitVec.ofNat 64 k >>> 6) &&& 1#64) <<< 1)) |||
      ((BitVec.ofNat 64 k >>> 7) &&& 1#64)).toNat = (BitVec.ofNat 64 (bitRev8 k)).toNat
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hmod]
  dsimp only [bitRev8]
  rw [hbit 7 (by omega), hsh 6 1 (by omega) (by omega), hsh 5 2 (by omega) (by omega),
      hsh 4 3 (by omega) (by omega), hsh 3 4 (by omega) (by omega),
      hsh 2 5 (by omega) (by omega), hsh 1 6 (by omega) (by omega), h0]

private theorem dsaFastTableStmt_safe_and_exact
    (ctx io op arg : BitVec 64) (r w : List MemRange)
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 2048) r)
    (hctxW : spanInRanges ctx (BitVec.ofNat 64 2048) w)
    (e : SlotEnv) (st : World) (hinv : DsaFastInv ctx io op arg e) :
    SWStmtSafe [] r w dsaFastTableStmt e st ∧
    let (e1, st1) := evalStoreWorldStmt [] dsaFastTableStmt e st
    DsaFastInv ctx io op arg e1 ∧
    e1 36 = 0#64 ∧
    MemPreservedOutside ctx 2048 st.mem st1.mem ∧
    (∀ m : Nat, m < 256 →
      (readU32 st1.mem (ctx + BitVec.ofNat 64 (4 * m))).toNat = dsaPowZetaMont m) ∧
    (∀ k : Nat, k < 256 →
      (readU32 st1.mem (ctx + 1024#64 + BitVec.ofNat 64 (4 * k))).toNat = dsaPowZetaMont (bitRev8 k)) := by
  -- Loop 1: write `pow_zeta_R[m]` at `ctx + 4*m` for `m = 0..255`
  let L1Inv : Nat → SlotEnv → World → Prop := fun m env wr =>
    DsaFastInv ctx io op arg env ∧
    env 38 = BitVec.ofNat 64 (4 * m) ∧
    env 41 = BitVec.ofNat 64 (dsaPowZetaMont m) ∧
    MemPreservedOutside ctx 2048 st.mem wr.mem ∧
    (∀ i : Nat, i < m → (readU32 wr.mem (ctx + BitVec.ofNat 64 (4 * i))).toNat = dsaPowZetaMont i)
  have h1 : evalStoreWorldStmt [] (.copy 41 28) e st = (updateSlot e 41 4193792#64, st) := by
    simp only [evalSW_copy, hinv.s28]
  have h2 : evalStoreWorldStmt [] (.copy 38 4) (updateSlot e 41 4193792#64) st =
      (updateSlot (updateSlot e 41 4193792#64) 38 0#64, st) := by
    simp only [evalSW_copy, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hinv.s4]
  let eL1Init := updateSlot (updateSlot e 41 4193792#64) 38 0#64
  have hL1Init : L1Inv 0 (updateSlot eL1Init 50 0#64) st :=
    ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 hinv (by omega)) (by omega)) (by omega),
     by simp only [eL1Init, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     by simp only [eL1Init, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, dsaPowZetaMont_zero],
     memPreservedOutside_refl _ _ _, fun _ hi => by omega⟩
  have hL1 := swForLoop_safe_and_inv 22 50 256 L1Inv dsaFastTblL1Body r w (e := eL1Init) (st := st)
    (by simp only [eL1Init, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hinv.s22]; rfl) (by decide)
    hL1Init
    (by
      intro m env wr hm hI
      rcases hI with ⟨hi0, hjbo, ht, hpres, hpow⟩
      have hfit : (4 * m) + 4 ≤ 2048 := by omega
      have hfitBv : (env 38).toNat + 4 ≤ 2048 := by
        rw [hjbo]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * m < 2 ^ 64)]; omega
      have hsSafe : inAnyRangeSpanB (ctx + BitVec.ofNat 64 (4 * m)) 4 w = true := by
        have hsp := spanInRanges_sub_offset hctxW (by decide) (by decide) (env 38) 4 (by decide) hfitBv
        rwa [hjbo] at hsp
      have hbodySafe : SWStmtSafe [] r w dsaFastTblL1Body env wr := by
        unfold dsaFastTblL1Body
        rw [swStmtSafe_seq_iff]
        rw [swSafeList_store]
        refine ⟨⟨trivial, ?_⟩, ?_⟩
        · rw [hi0.s0, hjbo]; exact hsSafe
        · repeat (rw [swSafeList_binOp]; refine ⟨trivial, ?_⟩)
          trivial
      refine ⟨hbodySafe, ?_⟩
      unfold dsaFastTblL1Body
      rw [evalStoreWorldStmt_seq_eq]
      rw [evalSWList_store]
      repeat (rw [evalSWList_binOp]; simp only [evalScalarBinOp, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte,
        hi0.s8, hi0.s17, hi0.s25, hi0.s26, hi0.s27, hi0.s30, hjbo, ht])
      rw [evalSWStmtList_nil]
      have hjboNext : BitVec.ofNat 64 (4 * m) + 4#64 = BitVec.ofNat 64 (4 * (m + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hprodNat : (BitVec.ofNat 64 (dsaPowZetaMont m) * 2091667#64).toNat = dsaPowZetaMont m * 2091667 := by
        have hpm := dsaPowZetaMont_lt m
        rw [BitVec.toNat_mul]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dsaPowZetaMont m < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 2091667 < 2 ^ 64)]
        exact Nat.mod_eq_of_lt (by omega)
      have hprodLt : (BitVec.ofNat 64 (dsaPowZetaMont m) * 2091667#64).toNat < 8380417 * 2 ^ 32 := by
        have hpm := dsaPowZetaMont_lt m; rw [hprodNat]; omega
      have htNext :
          (((BitVec.ofNat 64 (dsaPowZetaMont m) * 2091667#64 +
            ((BitVec.ofNat 64 (dsaPowZetaMont m) * 2091667#64 * 4236238847#64) &&& 0xffffffff#64) * 8380417#64) >>>
            ((32#64).toNat % 64)) -
          (if BitVec.ule 8380417#64
              ((BitVec.ofNat 64 (dsaPowZetaMont m) * 2091667#64 +
                ((BitVec.ofNat 64 (dsaPowZetaMont m) * 2091667#64 * 4236238847#64) &&& 0xffffffff#64) * 8380417#64) >>>
                ((32#64).toNat % 64))
            then 1#64 else 0#64) * 8380417#64) =
          BitVec.ofNat 64 (dsaPowZetaMont (m + 1)) := by
        rw [dsaFastMontReduce_bv _ hprodLt, hprodNat, dsaFastMontMulZetaStep _ (dsaPowZetaMont_lt m),
            dsaPowZetaMont_succ]
      have hmemStep : MemPreservedOutside ctx 2048 wr.mem
          (writeStoreWidth wr.mem (env 0 + BitVec.ofNat 64 (4 * m)) .u32 (BitVec.ofNat 64 (dsaPowZetaMont m))) := by
        rw [hi0.s0]
        exact writeU32_preserves_outside ctx 2048 wr.mem (4 * m) hfit _
      dsimp only [L1Inv]
      refine ⟨?_, ?_, ?_, memPreservedOutside_trans hpres hmemStep, ?_⟩
      · exact dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36
          (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36
            (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 hi0 (by omega)) (by omega))
              (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
      · simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hjboNext]
      · simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, htNext]
      · intro i hi
        simp only [writeStoreWidth, hi0.s0]
        by_cases heq : i = m
        · subst heq
          rw [readU32_writeU32_same]
          have hlt32 : dsaPowZetaMont i < 2 ^ 32 := Nat.lt_trans (dsaPowZetaMont_lt i) (by decide)
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
            Nat.mod_eq_of_lt (Nat.lt_trans hlt32 (by decide) : dsaPowZetaMont i < 2 ^ 64),
            Nat.mod_eq_of_lt hlt32]
        · rw [readU32_writeU32_off_ne ctx wr.mem (4 * i) (4 * m) (by omega) (by omega) (by omega)]
          exact hpow i (by omega))
  let rL1 := evalStoreWorldStmt [] (.forLoop 22 50 dsaFastTblL1Body) eL1Init st
  rcases hL1 with ⟨hL1Safe, hiL1, _, _, hpresL1, hpowAll⟩
  have h3 : evalStoreWorldStmt [] (.copy 38 4) rL1.1 rL1.2 = (updateSlot rL1.1 38 0#64, rL1.2) := by
    simp only [evalSW_copy]; rw [hiL1.s4]
  -- Loop 2: write `zeta_mont[k] = pow_zeta_R[bitRev8 k]` at `ctx + 1024 + 4*k` for `k = 0..255`
  let L2Inv : Nat → SlotEnv → World → Prop := fun k env wr =>
    DsaFastInv ctx io op arg env ∧
    env 38 = BitVec.ofNat 64 (4 * k) ∧
    env 50 = BitVec.ofNat 64 k ∧
    MemPreservedOutside ctx 2048 st.mem wr.mem ∧
    (∀ m : Nat, m < 256 → (readU32 wr.mem (ctx + BitVec.ofNat 64 (4 * m))).toNat = dsaPowZetaMont m) ∧
    (∀ i : Nat, i < k → (readU32 wr.mem (ctx + 1024#64 + BitVec.ofNat 64 (4 * i))).toNat = dsaPowZetaMont (bitRev8 i))
  let eL2Init := updateSlot rL1.1 38 0#64
  have hL2Init : L2Inv 0 (updateSlot eL2Init 50 0#64) rL1.2 :=
    ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 hiL1 (by omega)) (by omega),
     by simp only [eL2Init, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     by simp only [updateSlot_eq],
     hpresL1, hpowAll, fun _ hi => by omega⟩
  have hL2 := swForLoop_safe_and_inv 22 50 256 L2Inv dsaFastTblL2Body r w (e := eL2Init) (st := rL1.2)
    (by simp only [eL2Init, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [hiL1.s22]; rfl) (by decide)
    hL2Init
    (by
      intro k env wr hk hI
      rcases hI with ⟨hi0, hjbo, hkslot, hpres, hpow, hzeta⟩
      let brPure : List StoreWorldStmt := [
        .binOp .band 42 50 5, .binOp .shl 41 42 11,
        .binOp .shr 42 50 5, .binOp .band 42 42 5, .binOp .shl 42 42 10, .binOp .bor 41 41 42,
        .binOp .shr 42 50 6, .binOp .band 42 42 5, .binOp .shl 42 42 9, .binOp .bor 41 41 42,
        .binOp .shr 42 50 7, .binOp .band 42 42 5, .binOp .shl 42 42 8, .binOp .bor 41 41 42,
        .binOp .shr 42 50 8, .binOp .band 42 42 5, .binOp .shl 42 42 7, .binOp .bor 41 41 42,
        .binOp .shr 42 50 9, .binOp .band 42 42 5, .binOp .shl 42 42 6, .binOp .bor 41 41 42,
        .binOp .shr 42 50 10, .binOp .band 42 42 5, .binOp .shl 42 42 5, .binOp .bor 41 41 42,
        .binOp .shr 42 50 11, .binOp .band 42 42 5, .binOp .bor 41 41 42,
        .binOp .shl 41 41 6
      ]
      let brTail : List StoreWorldStmt := [
        .load .ram .u32 42 0 41,
        .store .ram .u32 33 38 42,
        .binOp .add 38 38 8
      ]
      have hbodySplit : dsaFastTblL2Body = seqSWStmts (brPure ++ brTail) := rfl
      have hbrSafe : swStmtListSafe r w brPure env wr := by
        dsimp only [brPure]; repeat (rw [swSafeList_binOp]; refine ⟨trivial, ?_⟩); trivial
      have hbrEval : (evalSWStmtList brPure env wr).2 = wr ∧
          DsaFastInv ctx io op arg (evalSWStmtList brPure env wr).1 ∧
          (evalSWStmtList brPure env wr).1 38 = BitVec.ofNat 64 (4 * k) ∧
          (evalSWStmtList brPure env wr).1 41 = BitVec.ofNat 64 (4 * bitRev8 k) := by
        have hbrM : (evalSWStmtList brPure env wr).2 = wr := evalSWStmtList_pure_mem brPure (by decide) env wr
        have hbrInv : DsaFastInv ctx io op arg (evalSWStmtList brPure env wr).1 := by
          apply dsaFastInv_of_agree hi0
          intro s hs
          have hnw : brPure.all (fun st => swSlotNotWritten s st) = true := by
            have hall : dsaInvSlots.all (fun s => brPure.all (fun st => swSlotNotWritten s st)) = true := by decide
            exact (List.all_eq_true.mp hall) s (by simp [dsaInvSlots, hs])
          exact evalSWStmtList_preserves_unwritten s brPure hnw env wr
        have hbr38 : (evalSWStmtList brPure env wr).1 38 = BitVec.ofNat 64 (4 * k) := by
          rw [evalSWStmtList_preserves_unwritten 38 brPure (by decide) env wr, hjbo]
        have hbr41 : (evalSWStmtList brPure env wr).1 41 = BitVec.ofNat 64 (4 * bitRev8 k) := by
          dsimp only [brPure]
          repeat (rw [evalSWList_binOp]; simp only [evalScalarBinOp, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte,
            hi0.s5, hi0.s6, hi0.s7, hi0.s8, hi0.s9, hi0.s10, hi0.s11, hkslot])
          rw [evalSWStmtList_nil]; simp only [updateSlot_apply, ↓reduceIte]
          rw [dsaFastBitRev8_bv k hk]
          apply BitVec.eq_of_toNat_eq
          have hlt := bitRev8_lt_256 k
          rw [show (2#64).toNat % 64 = 2 from rfl]
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : bitRev8 k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 4 * bitRev8 k < 2 ^ 64),
            Nat.shiftLeft_eq]
          omega
        exact ⟨hbrM, hbrInv, hbr38, hbr41⟩
      rcases hbrEval with ⟨hbrM, hbrInv, hbr38, hbr41⟩
      have hbrLt := bitRev8_lt_256 k
      have hldOff : (BitVec.ofNat 64 (4 * bitRev8 k)).toNat + 4 ≤ 2048 := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * bitRev8 k < 2 ^ 64)]; omega
      have hldSafe : inAnyRangeSpanB (ctx + BitVec.ofNat 64 (4 * bitRev8 k)) 4 r = true :=
        spanInRanges_sub_offset hctxR (by decide) (by decide) _ 4 (by decide) hldOff
      have hstOff : 1024 + (BitVec.ofNat 64 (4 * k)).toNat + 4 ≤ 2048 := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64)]; omega
      have hstSafe : inAnyRangeSpanB ((ctx + 1024#64) + BitVec.ofNat 64 (4 * k)) 4 w = true :=
        spanInRanges_ptrPlus_sub_offset hctxW (by decide) (by decide) 1024 _ 4 (by decide) hstOff
      have htailSafe : swStmtListSafe r w brTail (evalSWStmtList brPure env wr).1 wr := by
        dsimp only [brTail]
        rw [swSafeList_load, swSafeList_store, swSafeList_binOp]
        refine ⟨⟨trivial, ?_⟩, ⟨trivial, ?_⟩, trivial, trivial⟩
        · rw [hbrInv.s0, hbr41]; exact hldSafe
        · simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hbrInv.s33, hbr38]; exact hstSafe
      have hbodySafe : SWStmtSafe [] r w dsaFastTblL2Body env wr := by
        rw [hbodySplit, swStmtSafe_seq_iff, swStmtListSafe_append, hbrM]
        exact ⟨hbrSafe, htailSafe⟩
      refine ⟨hbodySafe, ?_⟩
      rw [hbodySplit, evalStoreWorldStmt_seq_eq, evalSWStmtList_append_proj]
      rcases hB : evalSWStmtList brPure env wr with ⟨eB, wB⟩
      rw [hB] at hbrM hbrInv hbr38 hbr41
      dsimp (config := { zeta := false }) only at hbrM hbrInv hbr38 hbr41
      rw [hbrM]
      dsimp only [brTail]
      rw [evalSWList_load, evalSWList_store, evalSWList_binOp, evalSWStmtList_nil]
      simp only [evalScalarBinOp, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte,
        hbrInv.s0, hbrInv.s8, hbrInv.s33, hbr38, hbr41]
      have hjboNext : BitVec.ofNat 64 (4 * k) + 4#64 = BitVec.ofNat 64 (4 * (k + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hkNext : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have haddr : (ctx + 1024#64) + BitVec.ofNat 64 (4 * k) = ctx + BitVec.ofNat 64 (1024 + 4 * k) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hmemStep : MemPreservedOutside ctx 2048 wr.mem
          (writeStoreWidth wr.mem ((ctx + 1024#64) + BitVec.ofNat 64 (4 * k)) .u32
            (readLoadWidth wr.mem (ctx + BitVec.ofNat 64 (4 * bitRev8 k)) .u32)) := by
        rw [haddr]
        exact writeU32_preserves_outside ctx 2048 wr.mem (1024 + 4 * k) (by omega) _
      dsimp only [L2Inv]
      refine ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 hbrInv (by omega)) (by omega)) (by omega),
              by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hjboNext],
              by simp only [updateSlot_eq, hkNext],
              memPreservedOutside_trans hpres hmemStep, ?_, ?_⟩
      · intro m hm
        simp only [writeStoreWidth]
        rw [haddr, readU32_writeU32_off_ne ctx wr.mem (4 * m) (1024 + 4 * k) (by omega) (by omega) (by omega)]
        exact hpow m hm
      · intro i hi
        simp only [writeStoreWidth, readLoadWidth]
        have haddrI : ctx + 1024#64 + BitVec.ofNat 64 (4 * i) = ctx + BitVec.ofNat 64 (1024 + 4 * i) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [haddr, haddrI]
        by_cases heq : i = k
        · subst heq
          rw [readU32_writeU32_same]
          have htr : (BitVec.extractLsb' 0 32 (BitVec.zeroExtend 64 (readU32 wr.mem (ctx + BitVec.ofNat 64 (4 * bitRev8 i))))).toNat =
              (readU32 wr.mem (ctx + BitVec.ofNat 64 (4 * bitRev8 i))).toNat := by
            simp only [BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
              Nat.shiftRight_zero,
              Nat.mod_eq_of_lt (Nat.lt_trans (readU32 _ _).isLt (by decide) : (readU32 _ _).toNat < 2 ^ 64),
              Nat.mod_eq_of_lt (readU32 _ _).isLt]
          rw [htr]
          exact hpow (bitRev8 i) (bitRev8_lt_256 i)
        · rw [readU32_writeU32_off_ne ctx wr.mem (1024 + 4 * i) (1024 + 4 * k) (by omega) (by omega) (by omega)]
          rw [← haddrI]; exact hzeta i (by omega))
  rcases hL2 with ⟨hL2Safe, hL2End⟩
  rcases hL2End with ⟨hiL2, _, _, hpresL2, hpowFinal, hzetaFinal⟩
  unfold dsaFastTableStmt
  rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
  rw [swStmtListSafe_cons, h1, swStmtListSafe_cons, h2, swStmtListSafe_cons]
  rw [evalSWStmtList_cons, h1, evalSWStmtList_cons, h2, evalSWStmtList_cons]
  change (SWStmtSafe [] r w (.copy 41 28) e st ∧
          SWStmtSafe [] r w (.copy 38 4) (updateSlot e 41 4193792#64) st ∧
          SWStmtSafe [] r w (.forLoop 22 50 dsaFastTblL1Body) eL1Init st ∧
          swStmtListSafe r w [.copy 38 4, .forLoop 22 50 dsaFastTblL2Body, .copy 36 4] rL1.1 rL1.2) ∧ _
  rw [swStmtListSafe_cons, h3, swStmtListSafe_cons, swStmtListSafe_cons, swStmtListSafe_nil]
  rw [evalSWStmtList_cons, h3, evalSWStmtList_cons, evalSWStmtList_cons, evalSWStmtList_nil]
  refine ⟨⟨trivial, trivial, hL1Safe, trivial, hL2Safe, trivial, trivial⟩, ?_⟩
  simp only [evalSW_copy, updateSlot_eq]
  exact ⟨dsaFastInv_update_ge36 hiL2 (by omega), hiL2.s4, hpresL2, hpowFinal, hzetaFinal⟩

private theorem dsaFastNttStmt_safe_and_footprint
    (ctx io op arg : BitVec 64) (r w : List MemRange)
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 2048) r)
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : DsaFastInv ctx io op arg e) :
    SWStmtSafe [] r w dsaFastNttStmt e st ∧
    let (e1, st1) := evalStoreWorldStmt [] dsaFastNttStmt e st
    DsaFastInv ctx io op arg e1 ∧
    e1 36 = 0#64 ∧
    MemPreservedOutside io 1024 st.mem st1.mem := by
  unfold dsaFastNttStmt
  rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
  have h1 : evalStoreWorldStmt [] (.copy 46 8) e st = (updateSlot e 46 4#64, st) := by
    simp only [evalSW_copy, hinv.s8]
  have h2 : evalStoreWorldStmt [] (.copy 45 20) (updateSlot e 46 4#64) st =
      (updateSlot (updateSlot e 46 4#64) 45 128#64, st) := by
    simp only [evalSW_copy, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hinv.s20]
  let e0 := updateSlot (updateSlot e 46 4#64) 45 128#64
  let OuterInv : Nat → SlotEnv → World → Prop := fun s env wr =>
    DsaFastInv ctx io op arg env ∧
    env 51 = BitVec.ofNat 64 s ∧
    env 45 = BitVec.ofNat 64 (128 / 2 ^ s) ∧
    env 46 = BitVec.ofNat 64 (4 * 2 ^ s) ∧
    MemPreservedOutside io 1024 st.mem wr.mem
  have hOInit : OuterInv 0 (updateSlot e0 51 0#64) st :=
    ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 hinv (by omega)) (by omega)) (by omega),
     by simp only [updateSlot_eq],
     by simp only [e0, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     by simp only [e0, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     memPreservedOutside_refl _ _ _⟩
  have houter := swForLoop_safe_and_inv 12 51 8 OuterInv dsaFastNttOutBody r w (e := e0) (st := st)
    (by simp only [e0, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hinv.s12]; rfl) (by decide)
    hOInit
    (by
      intro s env wr hs hO
      rcases hO with ⟨hiO, hsO, hlenO, hziO, hpresO⟩
      have hpow2 : 2 ^ s ≤ 128 := by change 2 ^ s ≤ 2 ^ 7; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hlenProd : 2 ^ s * (128 / 2 ^ s) = 128 := by
        have hdvd : 2 ^ s ∣ 2 ^ 7 := Nat.pow_dvd_pow 2 (by omega)
        exact Nat.mul_div_cancel' hdvd
      have hlenLe : 128 / 2 ^ s ≤ 128 := Nat.div_le_self 128 _
      have hlenPos : 1 ≤ 128 / 2 ^ s := by
        have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
        rw [← Nat.mul_le_mul_left_iff hpos, hlenProd, Nat.mul_one]
        exact hpow2
      unfold dsaFastNttOutBody
      rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
      have hlb : BitVec.ofNat 64 (128 / 2 ^ s) <<< ((2#64).toNat % 64) = BitVec.ofNat 64 (4 * (128 / 2 ^ s)) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (2#64).toNat % 64 = 2 from rfl]
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      have hsb : BitVec.ofNat 64 (128 / 2 ^ s) <<< ((3#64).toNat % 64) = BitVec.ofNat 64 (8 * (128 / 2 ^ s)) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (3#64).toNat % 64 = 3 from rfl]
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      have hnb : 1#64 <<< ((BitVec.ofNat 64 s).toNat % 64) = BitVec.ofNat 64 (2 ^ s) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt (by omega : s < 64),
          Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.shiftLeft_eq, Nat.one_mul,
          Nat.mod_eq_of_lt (by omega : 2 ^ s < 2 ^ 64)]
      have hM1 : evalStoreWorldStmt [] (.binOp .shl 47 45 6) env wr =
          (updateSlot env 47 (BitVec.ofNat 64 (4 * (128 / 2 ^ s))), wr) := by
        simp only [evalSW_binOp, evalScalarBinOp, hlenO, hiO.s6, hlb]
      let eM1 := updateSlot env 47 (BitVec.ofNat 64 (4 * (128 / 2 ^ s)))
      have hM2 : evalStoreWorldStmt [] (.binOp .shl 48 45 7) eM1 wr =
          (updateSlot eM1 48 (BitVec.ofNat 64 (8 * (128 / 2 ^ s))), wr) := by
        simp only [evalSW_binOp, evalScalarBinOp, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenO, hiO.s7, hsb]
      let eM2 := updateSlot eM1 48 (BitVec.ofNat 64 (8 * (128 / 2 ^ s)))
      have hM3 : evalStoreWorldStmt [] (.binOp .shl 49 5 51) eM2 wr =
          (updateSlot eM2 49 (BitVec.ofNat 64 (2 ^ s)), wr) := by
        simp only [evalSW_binOp, evalScalarBinOp, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hiO.s5, hsO, hnb]
      let eM3 := updateSlot eM2 49 (BitVec.ofNat 64 (2 ^ s))
      let MidInv : Nat → SlotEnv → World → Prop := fun b eM wM =>
        DsaFastInv ctx io op arg eM ∧
        eM 51 = BitVec.ofNat 64 s ∧
        eM 52 = BitVec.ofNat 64 b ∧
        eM 45 = BitVec.ofNat 64 (128 / 2 ^ s) ∧
        eM 47 = BitVec.ofNat 64 (4 * (128 / 2 ^ s)) ∧
        eM 48 = BitVec.ofNat 64 (8 * (128 / 2 ^ s)) ∧
        eM 49 = BitVec.ofNat 64 (2 ^ s) ∧
        eM 46 = BitVec.ofNat 64 (4 * (2 ^ s + b)) ∧
        MemPreservedOutside io 1024 st.mem wM.mem
      have hMInit : MidInv 0 (updateSlot eM3 52 0#64) wr :=
        ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 hiO (by omega)) (by omega)) (by omega)) (by omega),
         by simp only [eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsO],
         by simp only [updateSlot_eq],
         by simp only [eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenO],
         by simp only [eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
         by simp only [eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
         by simp only [eM3, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
         by simp only [eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hziO, Nat.add_zero],
         hpresO⟩
      have hmid := swForLoop_safe_and_inv 49 52 (2 ^ s) MidInv dsaFastNttMidBody r w (e := eM3) (st := wr)
        (by simp only [eM3, updateSlot_eq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)) (by omega)
        hMInit
        (by
          intro b eM wM hb hM
          rcases hM with ⟨hiM, hsM, hbM, hlenM, hlbM, hsbM, hnbM, hziM, hpresM⟩
          unfold dsaFastNttMidBody
          rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
          have hziFit : 1024 + (BitVec.ofNat 64 (4 * (2 ^ s + b))).toNat + 4 ≤ 2048 := by
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * (2 ^ s + b) < 2 ^ 64)]; omega
          have hs_ld : SWStmtSafe [] r w (.load .ram .u32 44 33 46) eM wM := by
            refine ⟨rfl, ?_⟩
            rw [hiM.s33, hziM]
            exact spanInRanges_ptrPlus_sub_offset hctxR (by decide) (by decide) 1024 _ 4 (by decide) hziFit
          let eI1 := updateSlot eM 44 (readLoadWidth wM.mem ((ctx + 1024#64) + BitVec.ofNat 64 (4 * (2 ^ s + b))) .u32)
          have hI1_w : evalStoreWorldStmt [] (.load .ram .u32 44 33 46) eM wM = (eI1, wM) := by
            simp only [evalStoreWorldStmt, hiM.s33, hziM, eI1]
          have hziNext : BitVec.ofNat 64 (4 * (2 ^ s + b)) + 4#64 = BitVec.ofNat 64 (4 * (2 ^ s + (b + 1))) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          let eI2 := updateSlot eI1 46 (BitVec.ofNat 64 (4 * (2 ^ s + (b + 1))))
          have hI2 : evalStoreWorldStmt [] (.binOp .add 46 46 8) eI1 wM = (eI2, wM) := by
            simp only [evalSW_binOp, evalScalarBinOp, eI1, eI2, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hziM, hiM.s8, hziNext]
          have hjb0 : BitVec.ofNat 64 b * BitVec.ofNat 64 (8 * (128 / 2 ^ s)) = BitVec.ofNat 64 (b * (8 * (128 / 2 ^ s))) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
            have hmulLt : b * (8 * (128 / 2 ^ s)) ≤ 1024 := by
              have h1 : b * (8 * (128 / 2 ^ s)) < 2 ^ s * (8 * (128 / 2 ^ s)) :=
                Nat.mul_lt_mul_of_pos_right hb (by omega)
              have h2 : 2 ^ s * (8 * (128 / 2 ^ s)) = 8 * (2 ^ s * (128 / 2 ^ s)) := by
                rw [Nat.mul_left_comm]
              omega
            rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 8 * (128 / 2 ^ s) < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : b * (8 * (128 / 2 ^ s)) < 2 ^ 64)]
          let eI3 := updateSlot eI2 38 (BitVec.ofNat 64 (b * (8 * (128 / 2 ^ s))))
          have hI3 : evalStoreWorldStmt [] (.binOp .mul 38 52 48) eI2 wM = (eI3, wM) := by
            simp only [evalSW_binOp, evalScalarBinOp, eI2, eI1, eI3, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hbM, hsbM, hjb0]
          have hjlb0 : BitVec.ofNat 64 (b * (8 * (128 / 2 ^ s))) + BitVec.ofNat 64 (4 * (128 / 2 ^ s)) =
              BitVec.ofNat 64 (b * (8 * (128 / 2 ^ s)) + 4 * (128 / 2 ^ s)) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            have hmulLt : b * (8 * (128 / 2 ^ s)) < 1024 := by
              have h1 : b * (8 * (128 / 2 ^ s)) < 2 ^ s * (8 * (128 / 2 ^ s)) :=
                Nat.mul_lt_mul_of_pos_right hb (by omega)
              have h2 : 2 ^ s * (8 * (128 / 2 ^ s)) = 8 * (2 ^ s * (128 / 2 ^ s)) := by
                rw [Nat.mul_left_comm]
              omega
            omega
          let eI4 := updateSlot eI3 39 (BitVec.ofNat 64 (b * (8 * (128 / 2 ^ s)) + 4 * (128 / 2 ^ s)))
          have hI4 : evalStoreWorldStmt [] (.binOp .add 39 38 47) eI3 wM = (eI4, wM) := by
            simp only [evalSW_binOp, evalScalarBinOp, eI3, eI2, eI1, eI4, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlbM, hjlb0]
          let InInv : Nat → SlotEnv → World → Prop := fun j eI wI =>
            DsaFastInv ctx io op arg eI ∧
            eI 38 = BitVec.ofNat 64 (b * (8 * (128 / 2 ^ s)) + 4 * j) ∧
            eI 39 = BitVec.ofNat 64 (b * (8 * (128 / 2 ^ s)) + 4 * (128 / 2 ^ s) + 4 * j) ∧
            eI 45 = BitVec.ofNat 64 (128 / 2 ^ s) ∧
            eI 46 = BitVec.ofNat 64 (4 * (2 ^ s + (b + 1))) ∧
            eI 47 = BitVec.ofNat 64 (4 * (128 / 2 ^ s)) ∧
            eI 48 = BitVec.ofNat 64 (8 * (128 / 2 ^ s)) ∧
            eI 49 = BitVec.ofNat 64 (2 ^ s) ∧
            eI 51 = BitVec.ofNat 64 s ∧
            eI 52 = BitVec.ofNat 64 b ∧
            MemPreservedOutside io 1024 st.mem wI.mem
          have hIInit : InInv 0 (updateSlot eI4 50 0#64) wM :=
            ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36
              (dsaFastInv_update_ge36 hiM (by omega)) (by omega)) (by omega)) (by omega)) (by omega),
             by simp only [eI4, eI3, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, Nat.mul_zero, Nat.add_zero],
             by simp only [eI4, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, Nat.mul_zero, Nat.add_zero],
             by simp only [eI4, eI3, eI2, eI1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenM],
             by simp only [eI4, eI3, eI2, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
             by simp only [eI4, eI3, eI2, eI1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlbM],
             by simp only [eI4, eI3, eI2, eI1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsbM],
             by simp only [eI4, eI3, eI2, eI1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hnbM],
             by simp only [eI4, eI3, eI2, eI1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsM],
             by simp only [eI4, eI3, eI2, eI1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hbM],
             hpresM⟩
          have hinner := swForLoop_safe_and_inv 45 50 (128 / 2 ^ s) InInv dsaFastNttInBody r w (e := eI4) (st := wM)
            (by simp only [eI4, eI3, eI2, eI1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenM, BitVec.toNat_ofNat]
                exact Nat.mod_eq_of_lt (by omega)) (by omega)
            hIInit
            (by
              intro j eI wI hj hIn
              rcases hIn with ⟨hiI, hjboI, hjlboI, hlenI, hziI, hlbI, hsbI, hnbI, hsI, hbI, hpresI⟩
              have hbBound : (b + 1) * (8 * (128 / 2 ^ s)) ≤ 1024 := by
                have h1 : (b + 1) * (8 * (128 / 2 ^ s)) ≤ 2 ^ s * (8 * (128 / 2 ^ s)) :=
                  Nat.mul_le_mul_right _ (by omega)
                have h2 : 2 ^ s * (8 * (128 / 2 ^ s)) = 8 * (2 ^ s * (128 / 2 ^ s)) := by
                  rw [Nat.mul_left_comm]
                omega
              have hjboBound : b * (8 * (128 / 2 ^ s)) + 4 * j + 4 ≤ 1024 := by
                have : (b + 1) * (8 * (128 / 2 ^ s)) = b * (8 * (128 / 2 ^ s)) + 8 * (128 / 2 ^ s) := by
                  rw [Nat.add_mul, Nat.one_mul]
                omega
              have hjlboBound : b * (8 * (128 / 2 ^ s)) + 4 * (128 / 2 ^ s) + 4 * j + 4 ≤ 1024 := by
                have : (b + 1) * (8 * (128 / 2 ^ s)) = b * (8 * (128 / 2 ^ s)) + 8 * (128 / 2 ^ s) := by
                  rw [Nat.add_mul, Nat.one_mul]
                omega
              let keepIn : List Nat := dsaInvSlots ++ [38, 39, 44, 45, 46, 47, 48, 49, 51, 52]
              have hCore := flatBody_safe_and_preserves r w io 1024 keepIn dsaFastNttInCore (by decide) eI eI wI (fun _ _ => rfl)
                (by
                  intro lw dst base idx hmem
                  simp only [dsaFastNttInCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> try cases h
                  · rw [hiI.s1, hjboI]
                    exact spanInRanges_sub_offset hioR (by decide) (by decide) _ 4 (by decide)
                      (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b * (8 * (128 / 2 ^ s)) + 4 * j < 2 ^ 64)]; omega)
                  · rw [hiI.s1, hjlboI]
                    exact spanInRanges_sub_offset hioR (by decide) (by decide) _ 4 (by decide)
                      (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b * (8 * (128 / 2 ^ s)) + 4 * (128 / 2 ^ s) + 4 * j < 2 ^ 64)]; omega))
                (by
                  intro sw base idx val hmem
                  simp only [dsaFastNttInCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> try cases h
                  · refine ⟨?_, fun m v => ?_⟩
                    · rw [hiI.s1, hjlboI]
                      exact spanInRanges_sub_offset hioW (by decide) (by decide) _ 4 (by decide)
                        (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b * (8 * (128 / 2 ^ s)) + 4 * (128 / 2 ^ s) + 4 * j < 2 ^ 64)]; omega)
                    · rw [hiI.s1, hjlboI]; exact writeU32_preserves_outside io 1024 m _ hjlboBound _
                  · refine ⟨?_, fun m v => ?_⟩
                    · rw [hiI.s1, hjboI]
                      exact spanInRanges_sub_offset hioW (by decide) (by decide) _ 4 (by decide)
                        (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b * (8 * (128 / 2 ^ s)) + 4 * j < 2 ^ 64)]; omega)
                    · rw [hiI.s1, hjboI]; exact writeU32_preserves_outside io 1024 m _ hjboBound _)
              rcases hCore with ⟨hCSafe, hCPres, hCKeep⟩
              have hInvC : DsaFastInv ctx io op arg (evalSWStmtList dsaFastNttInCore eI wI).1 :=
                dsaFastInv_of_agree hiI (fun k hk => hCKeep k (by simp [keepIn, dsaInvSlots, hk]))
              have hK : ∀ k, k ∈ [38, 39, 45, 46, 47, 48, 49, 51, 52] →
                  (evalSWStmtList dsaFastNttInCore eI wI).1 k = eI k :=
                fun k hk => hCKeep k (by simp only [keepIn, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; right; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
              unfold dsaFastNttInBody
              rw [swStmtSafe_seq_iff, swStmtListSafe_append, evalStoreWorldStmt_seq_eq, evalSWStmtList_append_proj]
              rcases hC : evalSWStmtList dsaFastNttInCore eI wI with ⟨eC, wC⟩
              rw [hC] at hCPres hInvC hK
              dsimp (config := { zeta := false }) only at hCPres hInvC hK
              have hTailSafe : swStmtListSafe r w dsaFastNttInTail eC wC := by
                dsimp only [dsaFastNttInTail]; repeat (rw [swSafeList_binOp]; refine ⟨trivial, ?_⟩); trivial
              have hTailMem : (evalSWStmtList dsaFastNttInTail eC wC).2 = wC :=
                evalSWStmtList_pure_mem dsaFastNttInTail (by decide) eC wC
              refine ⟨⟨hCSafe, hTailSafe⟩, ?_⟩
              rw [hTailMem]
              dsimp only [InInv]
              simp only [dsaFastNttInTail, evalSWList_binOp, evalSWStmtList_nil, evalScalarBinOp,
                updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hInvC.s8, hK 38 (by decide), hK 39 (by decide),
                hK 45 (by decide), hK 46 (by decide), hK 47 (by decide), hK 48 (by decide), hK 49 (by decide),
                hK 51 (by decide), hK 52 (by decide), hjboI, hjlboI, hlenI, hziI, hlbI, hsbI, hnbI, hsI, hbI]
              have hjboNext : BitVec.ofNat 64 (b * (8 * (128 / 2 ^ s)) + 4 * j) + 4#64 =
                              BitVec.ofNat 64 (b * (8 * (128 / 2 ^ s)) + 4 * (j + 1)) := by
                apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              have hjlboNext : BitVec.ofNat 64 (b * (8 * (128 / 2 ^ s)) + 4 * (128 / 2 ^ s) + 4 * j) + 4#64 =
                               BitVec.ofNat 64 (b * (8 * (128 / 2 ^ s)) + 4 * (128 / 2 ^ s) + 4 * (j + 1)) := by
                apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              exact ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 hInvC (by omega)) (by omega)) (by omega),
                     hjboNext, hjlboNext, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
                     memPreservedOutside_trans hpresI hCPres⟩)
          rcases hinner with ⟨hInSafe, hiEnd, _, _, hlenE, hziE, hlbE, hsbE, hnbE, hsE, _, hpresE⟩
          rw [swStmtListSafe_cons, hI1_w, swStmtListSafe_cons, hI2, swStmtListSafe_cons, hI3,
              swStmtListSafe_cons, hI4, swStmtListSafe_cons, swStmtListSafe_nil]
          rw [evalSWStmtList_cons, hI1_w, evalSWStmtList_cons, hI2, evalSWStmtList_cons, hI3,
              evalSWStmtList_cons, hI4, evalSWStmtList_cons, evalSWStmtList_nil]
          have hbNext : BitVec.ofNat 64 b + 1#64 = BitVec.ofNat 64 (b + 1) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          refine ⟨⟨hs_ld, trivial, trivial, trivial, hInSafe, trivial⟩, ?_⟩
          exact ⟨dsaFastInv_update_ge36 hiEnd (by omega),
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsE],
                 by simp only [updateSlot_eq, hbNext],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlbE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsbE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hnbE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hziE], hpresE⟩)
      rcases hmid with ⟨hMidSafe, hiM, hsM, _, hlenM, _, _, _, hziM, hpresM⟩
      rw [swStmtListSafe_cons, hM1, swStmtListSafe_cons, hM2, swStmtListSafe_cons, hM3,
          swStmtListSafe_cons, swStmtListSafe_cons, swStmtListSafe_nil]
      rw [evalSWStmtList_cons, hM1, evalSWStmtList_cons, hM2, evalSWStmtList_cons, hM3,
          evalSWStmtList_cons, evalSWStmtList_cons, evalSWStmtList_nil]
      refine ⟨⟨trivial, trivial, trivial, hMidSafe, trivial, trivial⟩, ?_⟩
      have hsNext : BitVec.ofNat 64 s + 1#64 = BitVec.ofNat 64 (s + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hlenNext : BitVec.ofNat 64 (128 / 2 ^ s) >>> ((1#64).toNat % 64) = BitVec.ofNat 64 (128 / 2 ^ (s + 1)) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (1#64).toNat % 64 = 1 from rfl]
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 128 / 2 ^ s < 2 ^ 64),
          Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]
        exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self 128 _) (by decide : 128 < 2 ^ 64))).symm
      have hziNext : 4 * (2 ^ s + 2 ^ s) = 4 * 2 ^ (s + 1) := by rw [Nat.pow_succ]; omega
      rcases hresM : evalStoreWorldStmt [] (.forLoop 49 52 dsaFastNttMidBody) eM3 wr with ⟨eMid, wMid⟩
      rw [hresM] at hiM hsM hlenM hziM hpresM
      dsimp only at hiM hsM hlenM hziM hpresM
      dsimp only [OuterInv]
      simp only [evalSW_binOp, evalScalarBinOp, hiM.s5, hlenM, hlenNext]
      exact ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 hiM (by omega)) (by omega),
             by simp only [updateSlot_eq, hsNext],
             by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
             by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hziM, hziNext], hpresM⟩)
  rcases houter with ⟨hOSafe, hiEnd, _, _, _, hpresEnd⟩
  rw [swStmtListSafe_cons, h1, swStmtListSafe_cons, h2, swStmtListSafe_cons, swStmtListSafe_cons, swStmtListSafe_nil]
  rw [evalSWStmtList_cons, h1, evalSWStmtList_cons, h2, evalSWStmtList_cons, evalSWStmtList_cons, evalSWStmtList_nil]
  refine ⟨⟨trivial, trivial, hOSafe, trivial, trivial⟩, ?_⟩
  simp only [evalSW_copy, updateSlot_eq]
  exact ⟨dsaFastInv_update_ge36 hiEnd (by omega), hiEnd.s4, hpresEnd⟩

private theorem dsaFastInttStmt_safe_and_footprint
    (ctx io op arg : BitVec 64) (r w : List MemRange)
    (hctxR : spanInRanges ctx (BitVec.ofNat 64 2048) r)
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : DsaFastInv ctx io op arg e) :
    SWStmtSafe [] r w dsaFastInttStmt e st ∧
    let (e1, st1) := evalStoreWorldStmt [] dsaFastInttStmt e st
    DsaFastInv ctx io op arg e1 ∧
    e1 36 = 0#64 ∧
    MemPreservedOutside io 1024 st.mem st1.mem := by
  unfold dsaFastInttStmt
  rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
  have h1 : evalStoreWorldStmt [] (.copy 46 21) e st = (updateSlot e 46 255#64, st) := by
    simp only [evalSW_copy, hinv.s21]
  have h2 : evalStoreWorldStmt [] (.binOp .shl 46 46 6) (updateSlot e 46 255#64) st =
      (updateSlot (updateSlot e 46 255#64) 46 1020#64, st) := by
    simp only [evalSW_binOp, evalScalarBinOp, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hinv.s6]; rfl
  let e12 := updateSlot (updateSlot e 46 255#64) 46 1020#64
  have h3 : evalStoreWorldStmt [] (.copy 45 5) e12 st = (updateSlot e12 45 1#64, st) := by
    simp only [evalSW_copy, e12, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hinv.s5]
  let e0 := updateSlot e12 45 1#64
  let OuterInv : Nat → SlotEnv → World → Prop := fun s env wr =>
    DsaFastInv ctx io op arg env ∧
    env 51 = BitVec.ofNat 64 s ∧
    env 45 = BitVec.ofNat 64 (2 ^ s) ∧
    env 46 = BitVec.ofNat 64 (4 * (2 ^ (8 - s) - 1)) ∧
    MemPreservedOutside io 1024 st.mem wr.mem
  have hOInit : OuterInv 0 (updateSlot e0 51 0#64) st :=
    ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 hinv (by omega)) (by omega)) (by omega)) (by omega),
     by simp only [updateSlot_eq],
     by simp only [e0, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     by simp only [e0, e12, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     memPreservedOutside_refl _ _ _⟩
  have houter := swForLoop_safe_and_inv 12 51 8 OuterInv dsaFastInttOutBody r w (e := e0) (st := st)
    (by simp only [e0, e12, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hinv.s12]; rfl) (by decide)
    hOInit
    (by
      intro s env wr hs hO
      rcases hO with ⟨hiO, hsO, hlenO, hziO, hpresO⟩
      have hpowS : 2 ^ s ≤ 128 := by change 2 ^ s ≤ 2 ^ 7; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hpowInv : 2 ^ (7 - s) ≤ 128 := by change 2 ^ (7 - s) ≤ 2 ^ 7; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hpow8 : 2 ^ (8 - s) = 2 * 2 ^ (7 - s) := by
        rw [show 8 - s = (7 - s) + 1 by omega, Nat.pow_succ]; omega
      have hpowPos : 0 < 2 ^ s := Nat.two_pow_pos s
      have hprod : 2 ^ (7 - s) * (2 ^ s) = 128 := by
        rw [← Nat.pow_add, show (7 - s) + s = 7 by omega]
      unfold dsaFastInttOutBody
      rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
      have hlb : BitVec.ofNat 64 (2 ^ s) <<< ((2#64).toNat % 64) = BitVec.ofNat 64 (4 * 2 ^ s) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (2#64).toNat % 64 = 2 from rfl]
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      have hsb : BitVec.ofNat 64 (2 ^ s) <<< ((3#64).toNat % 64) = BitVec.ofNat 64 (8 * 2 ^ s) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (3#64).toNat % 64 = 3 from rfl]
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      have hsub7 : 7#64 - BitVec.ofNat 64 s = BitVec.ofNat 64 (7 - s) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hnb : 1#64 <<< ((BitVec.ofNat 64 (7 - s)).toNat % 64) = BitVec.ofNat 64 (2 ^ (7 - s)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 7 - s < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 7 - s < 64),
          Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.shiftLeft_eq, Nat.one_mul,
          Nat.mod_eq_of_lt (by omega : 2 ^ (7 - s) < 2 ^ 64)]
      have hM1 : evalStoreWorldStmt [] (.binOp .shl 47 45 6) env wr =
          (updateSlot env 47 (BitVec.ofNat 64 (4 * 2 ^ s)), wr) := by
        simp only [evalSW_binOp, evalScalarBinOp, hlenO, hiO.s6, hlb]
      let eM1 := updateSlot env 47 (BitVec.ofNat 64 (4 * 2 ^ s))
      have hM2 : evalStoreWorldStmt [] (.binOp .shl 48 45 7) eM1 wr =
          (updateSlot eM1 48 (BitVec.ofNat 64 (8 * 2 ^ s)), wr) := by
        simp only [evalSW_binOp, evalScalarBinOp, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenO, hiO.s7, hsb]
      let eM2 := updateSlot eM1 48 (BitVec.ofNat 64 (8 * 2 ^ s))
      have hM3 : evalStoreWorldStmt [] (.binOp .sub 42 11 51) eM2 wr =
          (updateSlot eM2 42 (BitVec.ofNat 64 (7 - s)), wr) := by
        simp only [evalSW_binOp, evalScalarBinOp, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hiO.s11, hsO, hsub7]
      let eM3 := updateSlot eM2 42 (BitVec.ofNat 64 (7 - s))
      have hM4 : evalStoreWorldStmt [] (.binOp .shl 49 5 42) eM3 wr =
          (updateSlot eM3 49 (BitVec.ofNat 64 (2 ^ (7 - s))), wr) := by
        simp only [evalSW_binOp, evalScalarBinOp, eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hiO.s5, hnb]
      let eM4 := updateSlot eM3 49 (BitVec.ofNat 64 (2 ^ (7 - s)))
      let MidInv : Nat → SlotEnv → World → Prop := fun b eM wM =>
        DsaFastInv ctx io op arg eM ∧
        eM 51 = BitVec.ofNat 64 s ∧
        eM 52 = BitVec.ofNat 64 b ∧
        eM 45 = BitVec.ofNat 64 (2 ^ s) ∧
        eM 47 = BitVec.ofNat 64 (4 * 2 ^ s) ∧
        eM 48 = BitVec.ofNat 64 (8 * 2 ^ s) ∧
        eM 49 = BitVec.ofNat 64 (2 ^ (7 - s)) ∧
        eM 46 = BitVec.ofNat 64 (4 * (2 ^ (8 - s) - 1 - b)) ∧
        MemPreservedOutside io 1024 st.mem wM.mem
      have hMInit : MidInv 0 (updateSlot eM4 52 0#64) wr :=
        ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36
          (dsaFastInv_update_ge36 hiO (by omega)) (by omega)) (by omega)) (by omega)) (by omega),
         by simp only [eM4, eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsO],
         by simp only [updateSlot_eq],
         by simp only [eM4, eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenO],
         by simp only [eM4, eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
         by simp only [eM4, eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
         by simp only [eM4, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
         by simp only [eM4, eM3, eM2, eM1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hziO, Nat.sub_zero],
         hpresO⟩
      have hmid := swForLoop_safe_and_inv 49 52 (2 ^ (7 - s)) MidInv dsaFastInttMidBody r w (e := eM4) (st := wr)
        (by simp only [eM4, updateSlot_eq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)) (by omega)
        hMInit
        (by
          intro b eM wM hb hM
          rcases hM with ⟨hiM, hsM, hbM, hlenM, hlbM, hsbM, hnbM, hziM, hpresM⟩
          unfold dsaFastInttMidBody
          rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
          have hziPos : 1 ≤ 2 ^ (8 - s) - 1 - b := by omega
          have hziFit : 1024 + (BitVec.ofNat 64 (4 * (2 ^ (8 - s) - 1 - b))).toNat + 4 ≤ 2048 := by
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * (2 ^ (8 - s) - 1 - b) < 2 ^ 64)]; omega
          have hs_ld : SWStmtSafe [] r w (.load .ram .u32 44 33 46) eM wM := by
            refine ⟨rfl, ?_⟩
            rw [hiM.s33, hziM]
            exact spanInRanges_ptrPlus_sub_offset hctxR (by decide) (by decide) 1024 _ 4 (by decide) hziFit
          let eI1 := updateSlot eM 44 (readLoadWidth wM.mem ((ctx + 1024#64) + BitVec.ofNat 64 (4 * (2 ^ (8 - s) - 1 - b))) .u32)
          have hI1_w : evalStoreWorldStmt [] (.load .ram .u32 44 33 46) eM wM = (eI1, wM) := by
            simp only [evalStoreWorldStmt, hiM.s33, hziM, eI1]
          have hziNext : BitVec.ofNat 64 (4 * (2 ^ (8 - s) - 1 - b)) - 4#64 =
              BitVec.ofNat 64 (4 * (2 ^ (8 - s) - 1 - (b + 1))) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          let eI2 := updateSlot eI1 46 (BitVec.ofNat 64 (4 * (2 ^ (8 - s) - 1 - (b + 1))))
          have hI2 : evalStoreWorldStmt [] (.binOp .sub 46 46 8) eI1 wM = (eI2, wM) := by
            simp only [evalSW_binOp, evalScalarBinOp, eI1, eI2, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hziM, hiM.s8, hziNext]
          have hjb0 : BitVec.ofNat 64 b * BitVec.ofNat 64 (8 * 2 ^ s) = BitVec.ofNat 64 (b * (8 * 2 ^ s)) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
            have hmulLt : b * (8 * 2 ^ s) < 1024 := by
              have h1 : b * (8 * 2 ^ s) < 2 ^ (7 - s) * (8 * 2 ^ s) := Nat.mul_lt_mul_of_pos_right hb (by omega)
              have h2 : 2 ^ (7 - s) * (8 * 2 ^ s) = 8 * (2 ^ (7 - s) * 2 ^ s) := by rw [Nat.mul_left_comm]
              omega
            rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * 2 ^ s < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : b * (8 * 2 ^ s) < 2 ^ 64)]
          let eI3 := updateSlot eI2 38 (BitVec.ofNat 64 (b * (8 * 2 ^ s)))
          have hI3 : evalStoreWorldStmt [] (.binOp .mul 38 52 48) eI2 wM = (eI3, wM) := by
            simp only [evalSW_binOp, evalScalarBinOp, eI2, eI1, eI3, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hbM, hsbM, hjb0]
          have hjlb0 : BitVec.ofNat 64 (b * (8 * 2 ^ s)) + BitVec.ofNat 64 (4 * 2 ^ s) =
              BitVec.ofNat 64 (b * (8 * 2 ^ s) + 4 * 2 ^ s) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            have hmulLt : b * (8 * 2 ^ s) < 1024 := by
              have h1 : b * (8 * 2 ^ s) < 2 ^ (7 - s) * (8 * 2 ^ s) := Nat.mul_lt_mul_of_pos_right hb (by omega)
              have h2 : 2 ^ (7 - s) * (8 * 2 ^ s) = 8 * (2 ^ (7 - s) * 2 ^ s) := by rw [Nat.mul_left_comm]
              omega
            omega
          let eI4 := updateSlot eI3 39 (BitVec.ofNat 64 (b * (8 * 2 ^ s) + 4 * 2 ^ s))
          have hI4 : evalStoreWorldStmt [] (.binOp .add 39 38 47) eI3 wM = (eI4, wM) := by
            simp only [evalSW_binOp, evalScalarBinOp, eI3, eI2, eI1, eI4, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlbM, hjlb0]
          let InInv : Nat → SlotEnv → World → Prop := fun j eI wI =>
            DsaFastInv ctx io op arg eI ∧
            eI 38 = BitVec.ofNat 64 (b * (8 * 2 ^ s) + 4 * j) ∧
            eI 39 = BitVec.ofNat 64 (b * (8 * 2 ^ s) + 4 * 2 ^ s + 4 * j) ∧
            eI 45 = BitVec.ofNat 64 (2 ^ s) ∧
            eI 46 = BitVec.ofNat 64 (4 * (2 ^ (8 - s) - 1 - (b + 1))) ∧
            eI 47 = BitVec.ofNat 64 (4 * 2 ^ s) ∧
            eI 48 = BitVec.ofNat 64 (8 * 2 ^ s) ∧
            eI 49 = BitVec.ofNat 64 (2 ^ (7 - s)) ∧
            eI 51 = BitVec.ofNat 64 s ∧
            eI 52 = BitVec.ofNat 64 b ∧
            MemPreservedOutside io 1024 st.mem wI.mem
          have hIInit : InInv 0 (updateSlot eI4 50 0#64) wM :=
            ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36
              (dsaFastInv_update_ge36 hiM (by omega)) (by omega)) (by omega)) (by omega)) (by omega),
             by simp only [eI4, eI3, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, Nat.mul_zero, Nat.add_zero],
             by simp only [eI4, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, Nat.mul_zero, Nat.add_zero],
             by simp only [eI4, eI3, eI2, eI1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenM],
             by simp only [eI4, eI3, eI2, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
             by simp only [eI4, eI3, eI2, eI1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlbM],
             by simp only [eI4, eI3, eI2, eI1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsbM],
             by simp only [eI4, eI3, eI2, eI1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hnbM],
             by simp only [eI4, eI3, eI2, eI1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsM],
             by simp only [eI4, eI3, eI2, eI1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hbM],
             hpresM⟩
          have hinner := swForLoop_safe_and_inv 45 50 (2 ^ s) InInv dsaFastInttInBody r w (e := eI4) (st := wM)
            (by simp only [eI4, eI3, eI2, eI1, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenM, BitVec.toNat_ofNat]
                exact Nat.mod_eq_of_lt (by omega)) (by omega)
            hIInit
            (by
              intro j eI wI hj hIn
              rcases hIn with ⟨hiI, hjboI, hjlboI, hlenI, hziI, hlbI, hsbI, hnbI, hsI, hbI, hpresI⟩
              have hbBound : (b + 1) * (8 * 2 ^ s) ≤ 1024 := by
                have h1 : (b + 1) * (8 * 2 ^ s) ≤ 2 ^ (7 - s) * (8 * 2 ^ s) := Nat.mul_le_mul_right _ (by omega)
                have h2 : 2 ^ (7 - s) * (8 * 2 ^ s) = 8 * (2 ^ (7 - s) * 2 ^ s) := by rw [Nat.mul_left_comm]
                omega
              have hjboBound : b * (8 * 2 ^ s) + 4 * j + 4 ≤ 1024 := by
                have : (b + 1) * (8 * 2 ^ s) = b * (8 * 2 ^ s) + 8 * 2 ^ s := by rw [Nat.add_mul, Nat.one_mul]
                omega
              have hjlboBound : b * (8 * 2 ^ s) + 4 * 2 ^ s + 4 * j + 4 ≤ 1024 := by
                have : (b + 1) * (8 * 2 ^ s) = b * (8 * 2 ^ s) + 8 * 2 ^ s := by rw [Nat.add_mul, Nat.one_mul]
                omega
              let keepIn : List Nat := dsaInvSlots ++ [38, 39, 44, 45, 46, 47, 48, 49, 51, 52]
              have hCore := flatBody_safe_and_preserves r w io 1024 keepIn dsaFastInttInCore (by decide) eI eI wI (fun _ _ => rfl)
                (by
                  intro lw dst base idx hmem
                  simp only [dsaFastInttInCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> try cases h
                  · rw [hiI.s1, hjboI]
                    exact spanInRanges_sub_offset hioR (by decide) (by decide) _ 4 (by decide)
                      (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b * (8 * 2 ^ s) + 4 * j < 2 ^ 64)]; omega)
                  · rw [hiI.s1, hjlboI]
                    exact spanInRanges_sub_offset hioR (by decide) (by decide) _ 4 (by decide)
                      (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b * (8 * 2 ^ s) + 4 * 2 ^ s + 4 * j < 2 ^ 64)]; omega))
                (by
                  intro sw base idx val hmem
                  simp only [dsaFastInttInCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> try cases h
                  · refine ⟨?_, fun m v => ?_⟩
                    · rw [hiI.s1, hjboI]
                      exact spanInRanges_sub_offset hioW (by decide) (by decide) _ 4 (by decide)
                        (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b * (8 * 2 ^ s) + 4 * j < 2 ^ 64)]; omega)
                    · rw [hiI.s1, hjboI]; exact writeU32_preserves_outside io 1024 m _ hjboBound _
                  · refine ⟨?_, fun m v => ?_⟩
                    · rw [hiI.s1, hjlboI]
                      exact spanInRanges_sub_offset hioW (by decide) (by decide) _ 4 (by decide)
                        (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b * (8 * 2 ^ s) + 4 * 2 ^ s + 4 * j < 2 ^ 64)]; omega)
                    · rw [hiI.s1, hjlboI]; exact writeU32_preserves_outside io 1024 m _ hjlboBound _)
              rcases hCore with ⟨hCSafe, hCPres, hCKeep⟩
              have hInvC : DsaFastInv ctx io op arg (evalSWStmtList dsaFastInttInCore eI wI).1 :=
                dsaFastInv_of_agree hiI (fun k hk => hCKeep k (by simp [keepIn, dsaInvSlots, hk]))
              have hK : ∀ k, k ∈ [38, 39, 45, 46, 47, 48, 49, 51, 52] →
                  (evalSWStmtList dsaFastInttInCore eI wI).1 k = eI k :=
                fun k hk => hCKeep k (by simp only [keepIn, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; right; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
              unfold dsaFastInttInBody
              rw [swStmtSafe_seq_iff, swStmtListSafe_append, evalStoreWorldStmt_seq_eq, evalSWStmtList_append_proj]
              rcases hC : evalSWStmtList dsaFastInttInCore eI wI with ⟨eC, wC⟩
              rw [hC] at hCPres hInvC hK
              dsimp (config := { zeta := false }) only at hCPres hInvC hK
              have hTailSafe : swStmtListSafe r w dsaFastInttInTail eC wC := by
                dsimp only [dsaFastInttInTail]; repeat (rw [swSafeList_binOp]; refine ⟨trivial, ?_⟩); trivial
              have hTailMem : (evalSWStmtList dsaFastInttInTail eC wC).2 = wC :=
                evalSWStmtList_pure_mem dsaFastInttInTail (by decide) eC wC
              refine ⟨⟨hCSafe, hTailSafe⟩, ?_⟩
              rw [hTailMem]
              dsimp only [InInv]
              simp only [dsaFastInttInTail, evalSWList_binOp, evalSWStmtList_nil, evalScalarBinOp,
                updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hInvC.s8, hK 38 (by decide), hK 39 (by decide),
                hK 45 (by decide), hK 46 (by decide), hK 47 (by decide), hK 48 (by decide), hK 49 (by decide),
                hK 51 (by decide), hK 52 (by decide), hjboI, hjlboI, hlenI, hziI, hlbI, hsbI, hnbI, hsI, hbI]
              have hjboNext : BitVec.ofNat 64 (b * (8 * 2 ^ s) + 4 * j) + 4#64 =
                              BitVec.ofNat 64 (b * (8 * 2 ^ s) + 4 * (j + 1)) := by
                apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              have hjlboNext : BitVec.ofNat 64 (b * (8 * 2 ^ s) + 4 * 2 ^ s + 4 * j) + 4#64 =
                               BitVec.ofNat 64 (b * (8 * 2 ^ s) + 4 * 2 ^ s + 4 * (j + 1)) := by
                apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              exact ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 (dsaFastInv_update_ge36 hInvC (by omega)) (by omega)) (by omega),
                     hjboNext, hjlboNext, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
                     memPreservedOutside_trans hpresI hCPres⟩)
          rcases hinner with ⟨hInSafe, hiEnd, _, _, hlenE, hziE, hlbE, hsbE, hnbE, hsE, _, hpresE⟩
          rw [swStmtListSafe_cons, hI1_w, swStmtListSafe_cons, hI2, swStmtListSafe_cons, hI3,
              swStmtListSafe_cons, hI4, swStmtListSafe_cons, swStmtListSafe_nil]
          rw [evalSWStmtList_cons, hI1_w, evalSWStmtList_cons, hI2, evalSWStmtList_cons, hI3,
              evalSWStmtList_cons, hI4, evalSWStmtList_cons, evalSWStmtList_nil]
          have hbNext : BitVec.ofNat 64 b + 1#64 = BitVec.ofNat 64 (b + 1) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          refine ⟨⟨hs_ld, trivial, trivial, trivial, hInSafe, trivial⟩, ?_⟩
          exact ⟨dsaFastInv_update_ge36 hiEnd (by omega),
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsE],
                 by simp only [updateSlot_eq, hbNext],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlenE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hlbE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hsbE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hnbE],
                 by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hziE], hpresE⟩)
      rcases hmid with ⟨hMidSafe, hiM, hsM, _, hlenM, _, _, _, hziM, hpresM⟩
      rw [swStmtListSafe_cons, hM1, swStmtListSafe_cons, hM2, swStmtListSafe_cons, hM3,
          swStmtListSafe_cons, hM4, swStmtListSafe_cons, swStmtListSafe_cons, swStmtListSafe_nil]
      rw [evalSWStmtList_cons, hM1, evalSWStmtList_cons, hM2, evalSWStmtList_cons, hM3,
          evalSWStmtList_cons, hM4, evalSWStmtList_cons, evalSWStmtList_cons, evalSWStmtList_nil]
      refine ⟨⟨trivial, trivial, trivial, trivial, hMidSafe, trivial, trivial⟩, ?_⟩
      have hsNext : BitVec.ofNat 64 s + 1#64 = BitVec.ofNat 64 (s + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hlenNext : BitVec.ofNat 64 (2 ^ s) <<< ((1#64).toNat % 64) = BitVec.ofNat 64 (2 ^ (s + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_succ]; omega
      have hziNext : 4 * (2 ^ (8 - s) - 1 - 2 ^ (7 - s)) = 4 * (2 ^ (8 - (s + 1)) - 1) := by
        have hsub : 8 - (s + 1) = 7 - s := by omega
        rw [hsub, hpow8]; omega
      rcases hresM : evalStoreWorldStmt [] (.forLoop 49 52 dsaFastInttMidBody) eM4 wr with ⟨eMid, wMid⟩
      rw [hresM] at hiM hsM hlenM hziM hpresM
      dsimp only at hiM hsM hlenM hziM hpresM
      dsimp only [OuterInv]
      simp only [evalSW_binOp, evalScalarBinOp, hiM.s5, hlenM, hlenNext]
      exact ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 hiM (by omega)) (by omega),
             by simp only [updateSlot_eq, hsNext],
             by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
             by simp only [updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hziM, hziNext], hpresM⟩)
  let rO := evalStoreWorldStmt [] (.forLoop 12 51 dsaFastInttOutBody) e0 st
  rcases houter with ⟨hOSafe, hiOEnd, _, _, _, hpresOEnd⟩
  have h4 : evalStoreWorldStmt [] (.copy 38 4) rO.1 rO.2 = (updateSlot rO.1 38 0#64, rO.2) := by
    simp only [evalSW_copy]; rw [hiOEnd.s4]
  let eS0 := updateSlot rO.1 38 0#64
  -- Final 256-element scaling loop
  let ScaleInv : Nat → SlotEnv → World → Prop := fun k eS wS =>
    DsaFastInv ctx io op arg eS ∧
    eS 38 = BitVec.ofNat 64 (4 * k) ∧
    MemPreservedOutside io 1024 st.mem wS.mem
  have hSInit : ScaleInv 0 (updateSlot eS0 50 0#64) rO.2 :=
    ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 hiOEnd (by omega)) (by omega),
     by simp only [eS0, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     hpresOEnd⟩
  have hscale := swForLoop_safe_and_inv 22 50 256 ScaleInv dsaFastInttScaleBody r w (e := eS0) (st := rO.2)
    (by simp only [eS0, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte]; rw [hiOEnd.s22]; rfl) (by decide)
    hSInit
    (by
      intro k eS wS hk hS
      rcases hS with ⟨hiS, hjboS, hpresS⟩
      let keepS : List Nat := dsaInvSlots ++ [38]
      have hCore := flatBody_safe_and_preserves r w io 1024 keepS dsaFastInttScaleCore (by decide) eS eS wS (fun _ _ => rfl)
        (by
          intro lw dst base idx hmem
          simp only [dsaFastInttScaleCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> try cases h
          rw [hiS.s1, hjboS]
          exact spanInRanges_sub_offset hioR (by decide) (by decide) _ 4 (by decide)
            (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64)]; omega))
        (by
          intro sw base idx val hmem
          simp only [dsaFastInttScaleCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> try cases h
          refine ⟨?_, fun m v => ?_⟩
          · rw [hiS.s1, hjboS]
            exact spanInRanges_sub_offset hioW (by decide) (by decide) _ 4 (by decide)
              (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64)]; omega)
          · rw [hiS.s1, hjboS]; exact writeU32_preserves_outside io 1024 m _ (by omega) _)
      rcases hCore with ⟨hCSafe, hCPres, hCKeep⟩
      have hInvC : DsaFastInv ctx io op arg (evalSWStmtList dsaFastInttScaleCore eS wS).1 :=
        dsaFastInv_of_agree hiS (fun s hs => hCKeep s (by simp [keepS, dsaInvSlots, hs]))
      have hC38 : (evalSWStmtList dsaFastInttScaleCore eS wS).1 38 = BitVec.ofNat 64 (4 * k) := by
        rw [hCKeep 38 (by simp [keepS]), hjboS]
      unfold dsaFastInttScaleBody
      rw [swStmtSafe_seq_iff, swStmtListSafe_append, evalStoreWorldStmt_seq_eq, evalSWStmtList_append_proj]
      rcases hC : evalSWStmtList dsaFastInttScaleCore eS wS with ⟨eC, wC⟩
      rw [hC] at hCPres hInvC hC38
      dsimp (config := { zeta := false }) only at hCPres hInvC hC38
      have hTailSafe : swStmtListSafe r w dsaFastInttScaleTail eC wC := by
        dsimp only [dsaFastInttScaleTail]; rw [swSafeList_binOp]; exact ⟨trivial, trivial⟩
      have hTailMem : (evalSWStmtList dsaFastInttScaleTail eC wC).2 = wC :=
        evalSWStmtList_pure_mem dsaFastInttScaleTail (by decide) eC wC
      refine ⟨⟨hCSafe, hTailSafe⟩, ?_⟩
      rw [hTailMem]
      dsimp only [ScaleInv]
      simp only [dsaFastInttScaleTail, evalSWList_binOp, evalSWStmtList_nil, evalScalarBinOp,
        updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hInvC.s8, hC38]
      have hjboNext : BitVec.ofNat 64 (4 * k) + 4#64 = BitVec.ofNat 64 (4 * (k + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      exact ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 hInvC (by omega)) (by omega),
             hjboNext, memPreservedOutside_trans hpresS hCPres⟩)
  rcases hscale with ⟨hSSafe, hiSEnd, _, hpresSEnd⟩
  rw [swStmtListSafe_cons, h1, swStmtListSafe_cons, h2, swStmtListSafe_cons, h3, swStmtListSafe_cons]
  rw [evalSWStmtList_cons, h1, evalSWStmtList_cons, h2, evalSWStmtList_cons, h3, evalSWStmtList_cons]
  change (SWStmtSafe [] r w (.copy 46 21) e st ∧
          SWStmtSafe [] r w (.binOp .shl 46 46 6) (updateSlot e 46 255#64) st ∧
          SWStmtSafe [] r w (.copy 45 5) e12 st ∧
          SWStmtSafe [] r w (.forLoop 12 51 dsaFastInttOutBody) e0 st ∧
          swStmtListSafe r w [.copy 38 4, .forLoop 22 50 dsaFastInttScaleBody, .copy 36 4] rO.1 rO.2) ∧ _
  rw [swStmtListSafe_cons, h4, swStmtListSafe_cons, swStmtListSafe_cons, swStmtListSafe_nil]
  rw [evalSWStmtList_cons, h4, evalSWStmtList_cons, evalSWStmtList_cons, evalSWStmtList_nil]
  refine ⟨⟨trivial, trivial, trivial, hOSafe, trivial, hSSafe, trivial, trivial⟩, ?_⟩
  simp only [evalSW_copy, updateSlot_eq]
  exact ⟨dsaFastInv_update_ge36 hiSEnd (by omega), hiSEnd.s4, hpresSEnd⟩

private theorem dsaFastMulStmt_safe_and_footprint
    (ctx io op arg : BitVec 64) (r w : List MemRange)
    (hioR : spanInRanges io (BitVec.ofNat 64 4096) r)
    (hioW : spanInRanges io (BitVec.ofNat 64 4096) w)
    (e : SlotEnv) (st : World) (hinv : DsaFastInv ctx io op arg e) :
    SWStmtSafe [] r w dsaFastMulStmt e st ∧
    let (e1, st1) := evalStoreWorldStmt [] dsaFastMulStmt e st
    DsaFastInv ctx io op arg e1 ∧
    e1 36 = 0#64 ∧
    MemPreservedOutside io 3072 st.mem st1.mem := by
  unfold dsaFastMulStmt
  rw [swStmtSafe_seq_iff, evalStoreWorldStmt_seq_eq]
  have h1 : evalStoreWorldStmt [] (.copy 38 4) e st = (updateSlot e 38 0#64, st) := by
    simp only [evalSW_copy, hinv.s4]
  let e0 := updateSlot e 38 0#64
  let MulInv : Nat → SlotEnv → World → Prop := fun k eM wM =>
    DsaFastInv ctx io op arg eM ∧
    eM 38 = BitVec.ofNat 64 (4 * k) ∧
    MemPreservedOutside io 3072 st.mem wM.mem
  have hMInit : MulInv 0 (updateSlot e0 50 0#64) st :=
    ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 hinv (by omega)) (by omega),
     by simp only [e0, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte],
     memPreservedOutside_refl _ _ _⟩
  have hmul := swForLoop_safe_and_inv 22 50 256 MulInv dsaFastMulBody r w (e := e0) (st := st)
    (by simp only [e0, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hinv.s22]; rfl) (by decide)
    hMInit
    (by
      intro k eM wM hk hM
      rcases hM with ⟨hiM, hjboM, hpresM⟩
      let keepM : List Nat := dsaInvSlots ++ [38]
      have hCore := flatBody_safe_and_preserves r w io 3072 keepM dsaFastMulCore (by decide) eM eM wM (fun _ _ => rfl)
        (by
          intro lw dst base idx hmem
          simp only [dsaFastMulCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> try cases h
          · rw [hiM.s1, hjboM]
            exact spanInRanges_sub_offset hioR (by decide) (by decide) _ 4 (by decide)
              (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64)]; omega)
          · rw [hiM.s34, hjboM]
            exact spanInRanges_ptrPlus_sub_offset hioR (by decide) (by decide) 1024 _ 4 (by decide)
              (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64)]; omega))
        (by
          intro sw base idx val hmem
          simp only [dsaFastMulCore, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> try cases h
          refine ⟨?_, fun m v => ?_⟩
          · rw [hiM.s35, hjboM]
            exact spanInRanges_ptrPlus_sub_offset hioW (by decide) (by decide) 2048 _ 4 (by decide)
              (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64)]; omega)
          · rw [hiM.s35, hjboM]
            have haddr : (io + 2048#64) + BitVec.ofNat 64 (4 * k) = io + BitVec.ofNat 64 (2048 + 4 * k) := by
              rw [BitVec.add_assoc]; congr 1
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [haddr]
            exact writeU32_preserves_outside io 3072 m (2048 + 4 * k) (by omega) _)
      rcases hCore with ⟨hCSafe, hCPres, hCKeep⟩
      have hInvC : DsaFastInv ctx io op arg (evalSWStmtList dsaFastMulCore eM wM).1 :=
        dsaFastInv_of_agree hiM (fun s hs => hCKeep s (by simp [keepM, dsaInvSlots, hs]))
      have hC38 : (evalSWStmtList dsaFastMulCore eM wM).1 38 = BitVec.ofNat 64 (4 * k) := by
        rw [hCKeep 38 (by simp [keepM]), hjboM]
      unfold dsaFastMulBody dsaFastMulHead
      simp only [List.nil_append]
      rw [swStmtSafe_seq_iff, swStmtListSafe_append, evalStoreWorldStmt_seq_eq, evalSWStmtList_append_proj]
      rcases hC : evalSWStmtList dsaFastMulCore eM wM with ⟨eC, wC⟩
      rw [hC] at hCPres hInvC hC38
      dsimp (config := { zeta := false }) only at hCPres hInvC hC38
      have hTailSafe : swStmtListSafe r w dsaFastMulTail eC wC := by
        dsimp only [dsaFastMulTail]; rw [swSafeList_binOp]; exact ⟨trivial, trivial⟩
      have hTailMem : (evalSWStmtList dsaFastMulTail eC wC).2 = wC :=
        evalSWStmtList_pure_mem dsaFastMulTail (by decide) eC wC
      refine ⟨⟨hCSafe, hTailSafe⟩, ?_⟩
      rw [hTailMem]
      dsimp only [MulInv]
      simp only [dsaFastMulTail, evalSWList_binOp, evalSWStmtList_nil, evalScalarBinOp,
        updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hInvC.s8, hC38]
      have hjboNext : BitVec.ofNat 64 (4 * k) + 4#64 = BitVec.ofNat 64 (4 * (k + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      exact ⟨dsaFastInv_update_ge36 (dsaFastInv_update_ge36 hInvC (by omega)) (by omega),
             hjboNext, memPreservedOutside_trans hpresM hCPres⟩)
  rcases hmul with ⟨hMSafe, hiEnd, _, hpresEnd⟩
  rw [swStmtListSafe_cons, h1, swStmtListSafe_cons, swStmtListSafe_cons, swStmtListSafe_nil]
  rw [evalSWStmtList_cons, h1, evalSWStmtList_cons, evalSWStmtList_cons, evalSWStmtList_nil]
  refine ⟨⟨trivial, hMSafe, trivial, trivial⟩, ?_⟩
  simp only [evalSW_copy, updateSlot_eq]
  exact ⟨dsaFastInv_update_ge36 hiEnd (by omega), hiEnd.s4, hpresEnd⟩

private theorem dsaFastEntryPre_spans (init : MemAbiInitState) (writable : List MemRange)
    (hpre : SWEntryPreSat mlDsa87NttFastEntryPre init writable) :
    spanInRanges init.rdi (BitVec.ofNat 64 2048) init.readable ∧
    spanInRanges init.rdi (BitVec.ofNat 64 2048) writable ∧
    spanInRanges init.rsi (BitVec.ofNat 64 4096) init.readable ∧
    spanInRanges init.rsi (BitVec.ofNat 64 4096) writable := by
  have h0 := hpre.2.1 (0, 2048) (by simp [mlDsa87NttFastEntryPre])
  have h1 := hpre.2.1 (1, 4096) (by simp [mlDsa87NttFastEntryPre])
  simp only [argAt4] at h0 h1
  exact ⟨h0.2.1, h0.2.2, h1.2.1, h1.2.2⟩

private theorem dsaFastEntryPre_with_op_mem {init : MemAbiInitState} {writable : List MemRange}
    (hpre : SWEntryPreSat mlDsa87NttFastEntryPre init writable) (op' : BitVec 64) (mem' : Mem) :
    SWEntryPreSat mlDsa87NttFastEntryPre { init with rdx := op', mem0 := mem' } writable := by
  rcases hpre with ⟨hr, hw, hrs, hwt, hab⟩
  refine ⟨fun p hp => by simp [mlDsa87NttFastEntryPre] at hp,
          fun p hp => ?_,
          fun p hp => by simp [mlDsa87NttFastEntryPre] at hp,
          fun p hp => by simp [mlDsa87NttFastEntryPre] at hp,
          fun p hp => by simp [mlDsa87NttFastEntryPre] at hp⟩
  have h := hw p hp
  simp only [mlDsa87NttFastEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact h

private theorem dsaFastCond_preserves_inv (ctx io op arg : BitVec 64)
    (ss : List StoreWorldStmt)
    (hp : ss.all isPureArithStmt = true)
    (hinvCheck : dsaInvSlots.all (fun s => ss.all (fun st => swSlotNotWritten s st)) = true)
    (e : SlotEnv) (st : World) (hinv : DsaFastInv ctx io op arg e) :
    (evalSWStmtList ss e st).2 = st ∧
    DsaFastInv ctx io op arg (evalSWStmtList ss e st).1 := by
  refine ⟨evalSWStmtList_pure_mem ss hp e st, dsaFastInv_of_agree hinv (fun k hk => ?_)⟩
  have hnw : ss.all (fun st => swSlotNotWritten k st) = true :=
    (List.all_eq_true.mp hinvCheck) k (by simp [dsaInvSlots, hk])
  exact evalSWStmtList_preserves_unwritten k ss hnw e st

/-- `SWProgSafe` for `mlDsa87NttFastProg` over EVERY input `(ctx, io, op, arg, mem0)` satisfying
`mlDsa87NttFastEntryPre`! -/
theorem mlDsa87NttFast_sw_safe (init : MemAbiInitState) (writable : List MemRange)
    (hpre : SWEntryPreSat mlDsa87NttFastEntryPre init writable) :
    SWProgSafe mlDsa87NttFastProg [] init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable := by
  obtain ⟨hctxR, hctxW, hioR, hioW⟩ := dsaFastEntryPre_spans init writable hpre
  refine ⟨mlDsa87NttFast_defInit, ?_⟩
  unfold mlDsa87NttFastProg
  dsimp only
  rw [swStmtSafe_seq_iff]
  have htop : dsaFastTopStmts =
      dsaFastPrefixStmts ++
      ((dsaFastCondTableStmts ++ [.ifNz 37 dsaFastTableStmt .nop]) ++
      ((dsaFastCondNttStmts ++ [.ifNz 37 dsaFastNttStmt .nop]) ++
      ((dsaFastCondInttStmts ++ [.ifNz 37 dsaFastInttStmt .nop]) ++
      ((dsaFastCondMulStmts ++ [.ifNz 37 dsaFastMulStmt .nop]) ++
      ((dsaFastCondOp4Stmts ++ [.ifNz 37 dsaFastOp4Stmt .nop]) ++
       (dsaFastCondOp5Stmts ++ [.ifNz 37 dsaFastOp5Stmt .nop])))))) := by
    simp only [dsaFastTopStmts, List.append_assoc]
  rw [htop]
  have hStage : ∀ (condStmts : List StoreWorldStmt) (body : StoreWorldStmt) (rest : List StoreWorldStmt)
      (e : SlotEnv) (st : World),
      condStmts.all isPureArithStmt = true →
      dsaInvSlots.all (fun s => condStmts.all (fun st => swSlotNotWritten s st)) = true →
      DsaFastInv init.rdi init.rsi init.rdx init.rcx e →
      (∀ e' st', DsaFastInv init.rdi init.rsi init.rdx init.rcx e' →
        SWStmtSafe [] init.readable writable body e' st' ∧
        DsaFastInv init.rdi init.rsi init.rdx init.rcx (evalStoreWorldStmt [] body e' st').1) →
      (∀ e' st', DsaFastInv init.rdi init.rsi init.rdx init.rcx e' →
        swStmtListSafe init.readable writable rest e' st') →
      swStmtListSafe init.readable writable ((condStmts ++ [.ifNz 37 body .nop]) ++ rest) e st := by
    intro condStmts body rest e st hp hinvC he hbody hrest
    rw [swStmtListSafe_append, swStmtListSafe_append, swStmtListSafe_cons, swStmtListSafe_nil]
    have hcsafe : swStmtListSafe init.readable writable condStmts e st :=
      swStmtListSafe_of_pure init.readable writable condStmts hp e st
    have hcInv := (dsaFastCond_preserves_inv init.rdi init.rsi init.rdx init.rcx condStmts hp hinvC e st he).2
    let eC := (evalSWStmtList condStmts e st).1
    let stC := (evalSWStmtList condStmts e st).2
    have hbrSafe : SWStmtSafe [] init.readable writable (.ifNz 37 body .nop) eC stC := by
      simp only [SWStmtSafe]
      split
      · exact (hbody eC stC hcInv).1
      · trivial
    have hbrInv : DsaFastInv init.rdi init.rsi init.rdx init.rcx
        (evalStoreWorldStmt [] (.ifNz 37 body .nop) eC stC).1 := by
      rw [evalSW_ifNz]
      split
      · exact (hbody eC stC hcInv).2
      · exact hcInv
    refine ⟨⟨hcsafe, hbrSafe, trivial⟩, ?_⟩
    rw [evalSWStmtList_append_proj, evalSWStmtList_cons, evalSWStmtList_nil]
    exact hrest _ _ hbrInv
  rw [swStmtListSafe_append]
  have hpreSafe : swStmtListSafe init.readable writable dsaFastPrefixStmts
      (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } :=
    swStmtListSafe_of_pure init.readable writable dsaFastPrefixStmts (by decide) _ _
  have hi0 := (dsaFastPrefix_eval init.rdi init.rsi init.rdx init.rcx { mem := init.mem0 }).2.1
  refine ⟨hpreSafe, ?_⟩
  apply hStage _ _ _ _ _ (by decide) (by decide) hi0
  · intro e' st' hI
    have h := dsaFastTableStmt_safe_and_exact init.rdi init.rsi init.rdx init.rcx init.readable writable hctxR hctxW e' st' hI
    exact ⟨h.1, h.2.1⟩
  intro e1 st1 hI1
  apply hStage _ _ _ _ _ (by decide) (by decide) hI1
  · intro e' st' hI
    have h := dsaFastNttStmt_safe_and_footprint init.rdi init.rsi init.rdx init.rcx init.readable writable hctxR hioR hioW e' st' hI
    exact ⟨h.1, h.2.1⟩
  intro e2 st2 hI2
  apply hStage _ _ _ _ _ (by decide) (by decide) hI2
  · intro e' st' hI
    have h := dsaFastInttStmt_safe_and_footprint init.rdi init.rsi init.rdx init.rcx init.readable writable hctxR hioR hioW e' st' hI
    exact ⟨h.1, h.2.1⟩
  intro e3 st3 hI3
  apply hStage _ _ _ _ _ (by decide) (by decide) hI3
  · intro e' st' hI
    have h := dsaFastMulStmt_safe_and_footprint init.rdi init.rsi init.rdx init.rcx init.readable writable hioR hioW e' st' hI
    exact ⟨h.1, h.2.1⟩
  intro e4 st4 hI4
  apply hStage _ _ _ _ _ (by decide) (by decide) hI4
  · intro e' st' hI
    refine ⟨?_, dsaFastInv_preserved dsaFastOp4Stmt (by decide) e' st' hI⟩
    unfold dsaFastOp4Stmt; rw [swStmtSafe_seq_iff]; exact swStmtListSafe_of_pure _ _ _ (by decide) _ _
  intro e5 st5 hI5
  rw [swStmtListSafe_append, swStmtListSafe_cons, swStmtListSafe_nil]
  refine ⟨swStmtListSafe_of_pure _ _ dsaFastCondOp5Stmts (by decide) _ _, ?_, trivial⟩
  simp only [SWStmtSafe]
  split
  · unfold dsaFastOp5Stmt; rw [swStmtSafe_seq_iff]; exact swStmtListSafe_of_pure _ _ _ (by decide) _ _
  · trivial

/-- **Flagship Hardware Refinement Theorem (`mlDsa87NttFast_ra_pcc_sound`)**:
For EVERY initial machine state, arbitrary `(stackMem0 : Mem)`, universal `(havoc : RAHavoc)`,
and `176 ≤ stackLimit`, executing the verbatim 3,303-byte register-allocated binary
`mlDsa87NttFastChunks.flatten` halts with exact return value `rax`, exact post-heap `Mem`,
System V 6-register callee-saved preservation, frame preservation, and `post.peakStack ≤ 176`! -/
theorem mlDsa87NttFast_ra_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (halign : init.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttFastEntryPre init writable) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked mlDsa87NttFastChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init stackLimit stackMem0) post ∧
      steps ≤ raCallerStepBound mlDsa87NttFastProg mlDsa87NttFastPlan []
        init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
      LinkedPost mlDsa87NttFastProg mlDsa87NttFastPlan [] init writable stackLimit post := by
  exact validateRALinked_sound
    mlDsa87NttFastProg mlDsa87NttFastPlan [] mlDsa87NttFastChunks
    mlDsa87NttFast_validated init writable stackLimit stackMem0 havoc
    ⟨halign, by simp only [List.map_nil, mlDsa87NttFast_static_stack_bound]; exact hbudget, hdisj,
     by simpa only [List.map_nil] using (mlDsa87NttFast_sw_safe init writable hpre).2, fun _ hc => by cases hc⟩

-- DefInit-noOp & condition evaluation helpers for ML-DSA-87
private theorem dsaFastTableStmt_defInit_noOp :
    (checkSWStmtDefInit dsaNoOpSlots dsaFastTableStmt).isSome = true := by decide
private theorem dsaFastNttStmt_defInit_noOp :
    (checkSWStmtDefInit dsaNoOpSlots dsaFastNttStmt).isSome = true := by decide
private theorem dsaFastInttStmt_defInit_noOp :
    (checkSWStmtDefInit dsaNoOpSlots dsaFastInttStmt).isSome = true := by decide
private theorem dsaFastMulStmt_defInit_noOp :
    (checkSWStmtDefInit dsaNoOpSlots dsaFastMulStmt).isSome = true := by decide
private theorem dsaFastOp4Stmt_defInit_noOp :
    (checkSWStmtDefInit dsaNoOpSlots dsaFastOp4Stmt).isSome = true := by decide
private theorem dsaFastOp5Stmt_defInit_noOp :
    (checkSWStmtDefInit dsaNoOpSlots dsaFastOp5Stmt).isSome = true := by decide

private theorem dsaFastTableStmt_noCall : raStmtHasCall dsaFastTableStmt = false := rfl
private theorem dsaFastTableStmt_presInv : dsaInvSlots.all (fun s => swSlotNotWritten s dsaFastTableStmt) = true := rfl
private theorem dsaFastNttStmt_noCall : raStmtHasCall dsaFastNttStmt = false := rfl
private theorem dsaFastInttStmt_noCall : raStmtHasCall dsaFastInttStmt = false := rfl
private theorem dsaFastMulStmt_noCall : raStmtHasCall dsaFastMulStmt = false := rfl

private theorem dsaFast_eval_stage_agree (stmt : StoreWorldStmt)
    (hnc : raStmtHasCall stmt = false)
    (hdi : (checkSWStmtDefInit dsaNoOpSlots stmt).isSome = true)
    {ctx io op1 op2 arg : BitVec 64} {e1 e2 : SlotEnv} {w : World}
    (h1 : DsaFastInv ctx io op1 arg e1) (h2 : DsaFastInv ctx io op2 arg e2) :
    (evalStoreWorldStmt [] stmt e1 w).2 = (evalStoreWorldStmt [] stmt e2 w).2 := by
  cases hd : checkSWStmtDefInit dsaNoOpSlots stmt with
  | none => rw [hd] at hdi; cases hdi
  | some dOut =>
    exact (checkSWStmtDefInit_agree_sound stmt dsaNoOpSlots dOut hnc hd e1 e2 w (dsaFastInv_agree_noOp h1 h2)).1

private theorem dsaFastCondTable_eval {ctx io op arg : BitVec 64} {e : SlotEnv} {st : World}
    (hinv : DsaFastInv ctx io op arg e) :
    (evalSWStmtList dsaFastCondTableStmts e st).1 37 =
      ((if op == 1#64 then 1#64 else 0#64) ||| (if op == 2#64 then 1#64 else 0#64) |||
       (if op == 10#64 then 1#64 else 0#64)) ∧
    (evalSWStmtList dsaFastCondTableStmts e st).2 = st := by
  refine ⟨?_, evalSWStmtList_pure_mem _ (by decide) e st⟩
  simp only [dsaFastCondTableStmts, evalSWList_binOp, evalSWStmtList_nil,
    evalScalarBinOp, hinv.s2, hinv.s5, hinv.s6, hinv.s13, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte]

private theorem dsaFastCondRest_eval {ctx io op arg : BitVec 64} {e : SlotEnv} {st : World}
    (hinv : DsaFastInv ctx io op arg e) :
    ((evalSWStmtList dsaFastCondNttStmts e st).1 37 =
      ((if op == 1#64 then 1#64 else 0#64) ||| (if op == 11#64 then 1#64 else 0#64))) ∧
    ((evalSWStmtList dsaFastCondInttStmts e st).1 37 =
      ((if op == 2#64 then 1#64 else 0#64) ||| (if op == 12#64 then 1#64 else 0#64))) ∧
    ((evalSWStmtList dsaFastCondMulStmts e st).1 37 =
      ((if op == 3#64 then 1#64 else 0#64) ||| (if op == 13#64 then 1#64 else 0#64))) ∧
    ((evalSWStmtList dsaFastCondOp4Stmts e st).1 37 = (if op == 4#64 then 1#64 else 0#64)) ∧
    ((evalSWStmtList dsaFastCondOp5Stmts e st).1 37 = (if op == 5#64 then 1#64 else 0#64)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [dsaFastCondNttStmts, evalSWList_binOp, evalSWStmtList_nil,
      evalScalarBinOp, hinv.s2, hinv.s5, hinv.s14, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte]
  · simp only [dsaFastCondInttStmts, evalSWList_binOp, evalSWStmtList_nil,
      evalScalarBinOp, hinv.s2, hinv.s6, hinv.s15, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte]
  · simp only [dsaFastCondMulStmts, evalSWList_binOp, evalSWStmtList_nil,
      evalScalarBinOp, hinv.s2, hinv.s7, hinv.s16, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte]
  · simp only [dsaFastCondOp4Stmts, evalSWList_binOp, evalSWStmtList_nil,
      evalScalarBinOp, hinv.s2, hinv.s8, updateSlot_apply, ↓reduceIte]
  · simp only [dsaFastCondOp5Stmts, evalSWList_binOp, evalSWStmtList_nil,
      evalScalarBinOp, hinv.s2, hinv.s9, updateSlot_apply, ↓reduceIte]

private theorem dsaFastTableStmt_rc0 {ctx io op arg : BitVec 64} (e : SlotEnv) (st : World)
    (hinv : DsaFastInv ctx io op arg e) :
    (evalStoreWorldStmt [] dsaFastTableStmt e st).1 36 = 0#64 := by
  unfold dsaFastTableStmt; rw [evalStoreWorldStmt_seq_eq]
  exact (evalSWStmtList_append_proj_copy_rc0
    [.copy 41 28, .copy 38 4, .forLoop 22 50 dsaFastTblL1Body, .copy 38 4, .forLoop 22 50 dsaFastTblL2Body]
    36 4 (by decide) e st).trans hinv.s4

private theorem dsaFastNttStmt_rc0 {ctx io op arg : BitVec 64} (e : SlotEnv) (st : World)
    (hinv : DsaFastInv ctx io op arg e) :
    (evalStoreWorldStmt [] dsaFastNttStmt e st).1 36 = 0#64 := by
  unfold dsaFastNttStmt; rw [evalStoreWorldStmt_seq_eq]
  exact (evalSWStmtList_append_proj_copy_rc0
    [.copy 46 8, .copy 45 20, .forLoop 12 51 dsaFastNttOutBody]
    36 4 (by decide) e st).trans hinv.s4

private theorem dsaFastInttStmt_rc0 {ctx io op arg : BitVec 64} (e : SlotEnv) (st : World)
    (hinv : DsaFastInv ctx io op arg e) :
    (evalStoreWorldStmt [] dsaFastInttStmt e st).1 36 = 0#64 := by
  unfold dsaFastInttStmt; rw [evalStoreWorldStmt_seq_eq]
  exact (evalSWStmtList_append_proj_copy_rc0
    [.copy 46 21, .binOp .shl 46 46 6, .copy 45 5, .forLoop 12 51 dsaFastInttOutBody,
     .copy 38 4, .forLoop 22 50 dsaFastInttScaleBody]
    36 4 (by decide) e st).trans hinv.s4

private theorem dsaFastMulStmt_rc0 {ctx io op arg : BitVec 64} (e : SlotEnv) (st : World)
    (hinv : DsaFastInv ctx io op arg e) :
    (evalStoreWorldStmt [] dsaFastMulStmt e st).1 36 = 0#64 := by
  unfold dsaFastMulStmt; rw [evalStoreWorldStmt_seq_eq]
  exact (evalSWStmtList_append_proj_copy_rc0
    [.copy 38 4, .forLoop 22 50 dsaFastMulBody]
    36 4 (by decide) e st).trans hinv.s4

private theorem dsaFast_step_stage
    (condStmts : List StoreWorldStmt) (body : StoreWorldStmt) (flag : Bool)
    (hp : condStmts.all isPureArithStmt = true)
    (hinvCond : dsaInvSlots.all (fun s => condStmts.all (fun st => swSlotNotWritten s st)) = true)
    (hinvBody : dsaInvSlots.all (fun s => swSlotNotWritten s body) = true)
    (hnc : raStmtHasCall body = false)
    (hdi : (checkSWStmtDefInit dsaNoOpSlots body).isSome = true)
    (hrc36Cond : condStmts.all (fun st => swSlotNotWritten 36 st) = true)
    {ctx io op arg : BitVec 64} {e eRef : SlotEnv} {w wRef : World}
    (he : DsaFastInv ctx io op arg e) (heRef : DsaFastInv ctx io op arg eRef)
    (hwEq : w = wRef)
    (hcond : ((evalSWStmtList condStmts e w).1 37 != 0#64) = flag) :
    DsaFastInv ctx io op arg (evalStoreWorldStmt [] (.ifNz 37 body .nop)
      (evalSWStmtList condStmts e w).1 (evalSWStmtList condStmts e w).2).1 ∧
    DsaFastInv ctx io op arg (if flag then evalStoreWorldStmt [] body eRef wRef else (eRef, wRef)).1 ∧
    (evalStoreWorldStmt [] (.ifNz 37 body .nop)
      (evalSWStmtList condStmts e w).1 (evalSWStmtList condStmts e w).2).2 =
      (if flag then evalStoreWorldStmt [] body eRef wRef else (eRef, wRef)).2 ∧
    (flag = false → (evalStoreWorldStmt [] (.ifNz 37 body .nop)
      (evalSWStmtList condStmts e w).1 (evalSWStmtList condStmts e w).2).1 36 = e 36) ∧
    (flag = true → (evalStoreWorldStmt [] (.ifNz 37 body .nop)
      (evalSWStmtList condStmts e w).1 (evalSWStmtList condStmts e w).2).1 36 =
      (evalStoreWorldStmt [] body (evalSWStmtList condStmts e w).1 w).1 36) := by
  subst hwEq
  have hI := dsaFastCond_preserves_inv ctx io op arg condStmts hp hinvCond e w he
  have hrcC : (evalSWStmtList condStmts e w).1 36 = e 36 :=
    evalSWStmtList_preserves_unwritten 36 condStmts hrc36Cond e w
  rw [hI.1]
  simp only [evalSW_ifNz, hcond]
  cases flag with
  | false =>
    refine ⟨hI.2, heRef, rfl, fun _ => hrcC, (fun h => by cases h)⟩
  | true =>
    refine ⟨dsaFastInv_preserved body hinvBody _ w hI.2,
            dsaFastInv_preserved body hinvBody eRef w heRef,
            dsaFast_eval_stage_agree body hnc hdi hI.2 heRef,
            (fun h => by cases h), fun _ => rfl⟩

/-- Clean 6-stage opaque pipeline theorem for `mlDsa87NttFastProg` (O(1) linear `swCondStep`!). -/
private theorem dsaFast_eval_pipeline
    (ctx io op arg : BitVec 64) (mem0 : Mem)
    (bTbl bNtt bIntt bMul b4 b5 : Bool)
    (hTbl : (((if op == 1#64 then 1#64 else 0#64) ||| (if op == 2#64 then 1#64 else 0#64) |||
              (if op == 10#64 then 1#64 else 0#64)) != 0#64) = bTbl)
    (hNtt : (((if op == 1#64 then 1#64 else 0#64) ||| (if op == 11#64 then 1#64 else 0#64)) != 0#64) = bNtt)
    (hIntt : (((if op == 2#64 then 1#64 else 0#64) ||| (if op == 12#64 then 1#64 else 0#64)) != 0#64) = bIntt)
    (hMul : (((if op == 3#64 then 1#64 else 0#64) ||| (if op == 13#64 then 1#64 else 0#64)) != 0#64) = bMul)
    (h4 : ((if op == 4#64 then 1#64 else 0#64) != 0#64) = b4)
    (h5 : ((if op == 5#64 then 1#64 else 0#64) != 0#64) = b5) :
    (evalStoreWorldProg mlDsa87NttFastProg [] ctx io op arg mem0).2 =
      (swCondStep b5 dsaFastOp5Stmt (swCondStep b4 dsaFastOp4Stmt (swCondStep bMul dsaFastMulStmt
        (swCondStep bIntt dsaFastInttStmt (swCondStep bNtt dsaFastNttStmt
          (swCondStep bTbl dsaFastTableStmt
            ((evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io op arg) { mem := mem0 }).1, { mem := mem0 }))))))).2.mem ∧
    (b4 = false → b5 = false →
      (evalStoreWorldProg mlDsa87NttFastProg [] ctx io op arg mem0).1 =
        if bTbl || bNtt || bIntt || bMul then 0#64 else (-44 : BitVec 64)) ∧
    (bTbl = false → bNtt = false → bIntt = false → bMul = false → b4 = true → b5 = false →
      (evalStoreWorldProg mlDsa87NttFastProg [] ctx io op arg mem0).1 =
        (evalStoreWorldStmt [] dsaFastOp4Stmt
          (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io op arg) { mem := mem0 }).1 { mem := mem0 }).1 36) ∧
    (bTbl = false → bNtt = false → bIntt = false → bMul = false → b4 = false → b5 = true →
      (evalStoreWorldProg mlDsa87NttFastProg [] ctx io op arg mem0).1 =
        (evalStoreWorldStmt [] dsaFastOp5Stmt
          (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io op arg) { mem := mem0 }).1 { mem := mem0 }).1 36) := by
  let q0 := evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io op arg) { mem := mem0 }
  have hpre0 := dsaFastPrefix_eval ctx io op arg { mem := mem0 }
  have hw0 : q0.2 = { mem := mem0 } := hpre0.1
  have hi0 : DsaFastInv ctx io op arg q0.1 := hpre0.2.1
  have hrc0 : q0.1 36 = (-44 : BitVec 64) := hpre0.2.2
  -- Stage 1
  let c1 := evalSWStmtList dsaFastCondTableStmts q0.1 q0.2
  let q1 := evalStoreWorldStmt [] (.ifNz 37 dsaFastTableStmt .nop) c1.1 c1.2
  let r1 := swCondStep bTbl dsaFastTableStmt (q0.1, { mem := mem0 })
  have hc1 := (dsaFastCondTable_eval (st := q0.2) hi0).1
  have hS1 := dsaFast_step_stage dsaFastCondTableStmts dsaFastTableStmt bTbl
    (by decide) (by decide) (by decide) (by decide) dsaFastTableStmt_defInit_noOp (by decide)
    hi0 hi0 hw0 (by rw [hc1]; exact hTbl)
  have hrc1 : q1.1 36 = if bTbl then 0#64 else (-44 : BitVec 64) := by
    cases bTbl with
    | false => exact (hS1.2.2.2.1 rfl).trans hrc0
    | true =>
      exact (hS1.2.2.2.2 rfl).trans
        (dsaFastTableStmt_rc0 _ _ (dsaFastCond_preserves_inv ctx io op arg dsaFastCondTableStmts (by decide) (by decide) q0.1 q0.2 hi0).2)
  -- Stage 2
  let c2 := evalSWStmtList dsaFastCondNttStmts q1.1 q1.2
  let q2 := evalStoreWorldStmt [] (.ifNz 37 dsaFastNttStmt .nop) c2.1 c2.2
  let r2 := swCondStep bNtt dsaFastNttStmt r1
  have hc2 := (dsaFastCondRest_eval (st := q1.2) hS1.1).1
  have hS2 := dsaFast_step_stage dsaFastCondNttStmts dsaFastNttStmt bNtt
    (by decide) (by decide) (by decide) (by decide) dsaFastNttStmt_defInit_noOp (by decide)
    hS1.1 hS1.2.1 hS1.2.2.1 (by rw [hc2]; exact hNtt)
  have hrc2 : q2.1 36 = if bTbl || bNtt then 0#64 else (-44 : BitVec 64) := by
    cases bNtt with
    | false => rw [hS2.2.2.2.1 rfl, hrc1]; cases bTbl <;> rfl
    | true =>
      rw [hS2.2.2.2.2 rfl, dsaFastNttStmt_rc0 _ _ (dsaFastCond_preserves_inv ctx io op arg dsaFastCondNttStmts (by decide) (by decide) q1.1 q1.2 hS1.1).2]
      cases bTbl <;> rfl
  -- Stage 3
  let c3 := evalSWStmtList dsaFastCondInttStmts q2.1 q2.2
  let q3 := evalStoreWorldStmt [] (.ifNz 37 dsaFastInttStmt .nop) c3.1 c3.2
  let r3 := swCondStep bIntt dsaFastInttStmt r2
  have hc3 := (dsaFastCondRest_eval (st := q2.2) hS2.1).2.1
  have hS3 := dsaFast_step_stage dsaFastCondInttStmts dsaFastInttStmt bIntt
    (by decide) (by decide) (by decide) (by decide) dsaFastInttStmt_defInit_noOp (by decide)
    hS2.1 hS2.2.1 hS2.2.2.1 (by rw [hc3]; exact hIntt)
  have hrc3 : q3.1 36 = if bTbl || bNtt || bIntt then 0#64 else (-44 : BitVec 64) := by
    cases bIntt with
    | false => rw [hS3.2.2.2.1 rfl, hrc2]; cases bTbl <;> cases bNtt <;> rfl
    | true =>
      rw [hS3.2.2.2.2 rfl, dsaFastInttStmt_rc0 _ _ (dsaFastCond_preserves_inv ctx io op arg dsaFastCondInttStmts (by decide) (by decide) q2.1 q2.2 hS2.1).2]
      cases bTbl <;> cases bNtt <;> rfl
  -- Stage 4
  let c4 := evalSWStmtList dsaFastCondMulStmts q3.1 q3.2
  let q4 := evalStoreWorldStmt [] (.ifNz 37 dsaFastMulStmt .nop) c4.1 c4.2
  let r4 := swCondStep bMul dsaFastMulStmt r3
  have hc4 := (dsaFastCondRest_eval (st := q3.2) hS3.1).2.2.1
  have hS4 := dsaFast_step_stage dsaFastCondMulStmts dsaFastMulStmt bMul
    (by decide) (by decide) (by decide) (by decide) dsaFastMulStmt_defInit_noOp (by decide)
    hS3.1 hS3.2.1 hS3.2.2.1 (by rw [hc4]; exact hMul)
  have hrc4 : q4.1 36 = if bTbl || bNtt || bIntt || bMul then 0#64 else (-44 : BitVec 64) := by
    cases bMul with
    | false => rw [hS4.2.2.2.1 rfl, hrc3]; cases bTbl <;> cases bNtt <;> cases bIntt <;> rfl
    | true =>
      rw [hS4.2.2.2.2 rfl, dsaFastMulStmt_rc0 _ _ (dsaFastCond_preserves_inv ctx io op arg dsaFastCondMulStmts (by decide) (by decide) q3.1 q3.2 hS3.1).2]
      cases bTbl <;> cases bNtt <;> cases bIntt <;> rfl
  -- Stage 5
  let c5 := evalSWStmtList dsaFastCondOp4Stmts q4.1 q4.2
  let q5 := evalStoreWorldStmt [] (.ifNz 37 dsaFastOp4Stmt .nop) c5.1 c5.2
  let r5 := swCondStep b4 dsaFastOp4Stmt r4
  have hc5 := (dsaFastCondRest_eval (st := q4.2) hS4.1).2.2.2.1
  have hS5 := dsaFast_step_stage dsaFastCondOp4Stmts dsaFastOp4Stmt b4
    (by decide) (by decide) (by decide) (by decide) dsaFastOp4Stmt_defInit_noOp (by decide)
    hS4.1 hS4.2.1 hS4.2.2.1 (by rw [hc5]; exact h4)
  -- Stage 6
  let c6 := evalSWStmtList dsaFastCondOp5Stmts q5.1 q5.2
  let q6 := evalStoreWorldStmt [] (.ifNz 37 dsaFastOp5Stmt .nop) c6.1 c6.2
  let r6 := swCondStep b5 dsaFastOp5Stmt r5
  have hc6 := (dsaFastCondRest_eval (st := q5.2) hS5.1).2.2.2.2
  have hS6 := dsaFast_step_stage dsaFastCondOp5Stmts dsaFastOp5Stmt b5
    (by decide) (by decide) (by decide) (by decide) dsaFastOp5Stmt_defInit_noOp (by decide)
    hS5.1 hS5.2.1 hS5.2.2.1 (by rw [hc6]; exact h5)
  have hprog : evalStoreWorldProg mlDsa87NttFastProg [] ctx io op arg mem0 = (q6.1 36, q6.2.mem) := by
    unfold evalStoreWorldProg mlDsa87NttFastProg
    have hstageCons : ∀ (cond : List StoreWorldStmt) (ifS : StoreWorldStmt) (rest : List StoreWorldStmt) (e : SlotEnv) (w : World),
        evalSWStmtList ((cond ++ [ifS]) ++ rest) e w =
          let c := evalSWStmtList cond e w
          let q := evalStoreWorldStmt [] ifS c.1 c.2
          evalSWStmtList rest q.1 q.2 := by
      intro cond ifS rest e w
      rw [evalSWStmtList_append_proj (cond ++ [ifS]) rest e w]
      rw [evalSWStmtList_append_proj cond [ifS] e w]
      rw [evalSWStmtList_cons, evalSWStmtList_nil]
    have hstageLast : ∀ (cond : List StoreWorldStmt) (ifS : StoreWorldStmt) (e : SlotEnv) (w : World),
        evalSWStmtList (cond ++ [ifS]) e w =
          let c := evalSWStmtList cond e w
          evalStoreWorldStmt [] ifS c.1 c.2 := by
      intro cond ifS e w
      rw [evalSWStmtList_append_proj cond [ifS] e w, evalSWStmtList_cons, evalSWStmtList_nil]
    have hbody : evalStoreWorldStmt [] (seqSWStmts dsaFastTopStmts) (initSlotEnv ctx io op arg) { mem := mem0 } = q6 := by
      rw [evalStoreWorldStmt_seq_eq]
      have htop : dsaFastTopStmts =
          dsaFastPrefixStmts ++
          ((dsaFastCondTableStmts ++ [.ifNz 37 dsaFastTableStmt .nop]) ++
          ((dsaFastCondNttStmts ++ [.ifNz 37 dsaFastNttStmt .nop]) ++
          ((dsaFastCondInttStmts ++ [.ifNz 37 dsaFastInttStmt .nop]) ++
          ((dsaFastCondMulStmts ++ [.ifNz 37 dsaFastMulStmt .nop]) ++
          ((dsaFastCondOp4Stmts ++ [.ifNz 37 dsaFastOp4Stmt .nop]) ++
           (dsaFastCondOp5Stmts ++ [.ifNz 37 dsaFastOp5Stmt .nop])))))) := by
        simp only [dsaFastTopStmts, List.append_assoc]
      rw [htop, evalSWStmtList_append_proj, hstageCons, hstageCons, hstageCons, hstageCons, hstageCons, hstageLast]
    rw [hbody]
  rw [hprog]
  refine ⟨congrArg World.mem hS6.2.2.1, ?_, ?_, ?_⟩
  · intro hb4 hb5
    exact (hS6.2.2.2.1 hb5).trans ((hS5.2.2.2.1 hb4).trans hrc4)
  · intro hT hN hI hM hb4 hb5
    subst hT; subst hN; subst hI; subst hM; subst hb4; subst hb5
    have hw4eq : q4.2 = { mem := mem0 } := by
      have hr4eq : r4 = (q0.1, { mem := mem0 }) := rfl
      exact hS4.2.2.1.trans (congrArg Prod.snd hr4eq)
    rw [hS6.2.2.2.1 rfl, hS5.2.2.2.2 rfl, hw4eq]
    have h4di : ∀ dOut, checkSWStmtDefInit dsaNoOpSlots dsaFastOp4Stmt = some dOut → 36 ∈ dOut := by
      intro dOut hd; have hx : (checkSWStmtDefInit dsaNoOpSlots dsaFastOp4Stmt).map (·.contains 36) = some true := rfl
      rw [hd] at hx; simp only [Option.map_some, Option.some.injEq, List.contains_iff_mem] at hx; exact hx
    cases hd : checkSWStmtDefInit dsaNoOpSlots dsaFastOp4Stmt with
    | none => have h := dsaFastOp4Stmt_defInit_noOp; rw [hd] at h; cases h
    | some dOut =>
      exact (checkSWStmtDefInit_agree_sound dsaFastOp4Stmt dsaNoOpSlots dOut (by decide) hd _ q0.1 { mem := mem0 }
        (dsaFastInv_agree_noOp
          (dsaFastCond_preserves_inv ctx io op arg dsaFastCondOp4Stmts (by decide) (by decide) q4.1 q4.2 hS4.1).2 hi0)).2
        36 (h4di dOut hd)
  · intro hT hN hI hM hb4 hb5
    subst hT; subst hN; subst hI; subst hM; subst hb4; subst hb5
    have hw5eq : q5.2 = { mem := mem0 } := by
      have hr5eq : r5 = (q0.1, { mem := mem0 }) := rfl
      exact hS5.2.2.1.trans (congrArg Prod.snd hr5eq)
    rw [hS6.2.2.2.2 rfl, hw5eq]
    have h5di : ∀ dOut, checkSWStmtDefInit dsaNoOpSlots dsaFastOp5Stmt = some dOut → 36 ∈ dOut := by
      intro dOut hd; have hx : (checkSWStmtDefInit dsaNoOpSlots dsaFastOp5Stmt).map (·.contains 36) = some true := rfl
      rw [hd] at hx; simp only [Option.map_some, Option.some.injEq, List.contains_iff_mem] at hx; exact hx
    cases hd : checkSWStmtDefInit dsaNoOpSlots dsaFastOp5Stmt with
    | none => have h := dsaFastOp5Stmt_defInit_noOp; rw [hd] at h; cases h
    | some dOut =>
      exact (checkSWStmtDefInit_agree_sound dsaFastOp5Stmt dsaNoOpSlots dOut (by decide) hd _ q0.1 { mem := mem0 }
        (dsaFastInv_agree_noOp
          (dsaFastCond_preserves_inv ctx io op arg dsaFastCondOp5Stmts (by decide) (by decide) q5.1 q5.2 hS5.1).2 hi0)).2
        36 (h5di dOut hd)

/-- **Spec-level Cached-Zeta Equivalence (ML-DSA-87)**:
Running `op = 10` followed by `op = 11` (NTT) or `op = 12` (INTT) produces the **EXACT SAME**
`(0#64, postMem)` across ALL `2^64` bytes as self-contained `op = 1` / `op = 2`! -/
theorem dsaFast_spec_cached_op11_eq_op1 (ctx io arg : BitVec 64) (mem0 : Mem) :
    let m10 := (evalStoreWorldProg mlDsa87NttFastProg [] ctx io 10#64 arg mem0).2
    evalStoreWorldProg mlDsa87NttFastProg [] ctx io 11#64 arg m10 =
    evalStoreWorldProg mlDsa87NttFastProg [] ctx io 1#64 arg mem0 := by
  dsimp only
  have h10 := dsaFast_eval_pipeline ctx io 10#64 arg mem0 true false false false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := dsaFast_eval_pipeline ctx io 1#64 arg mem0 true true false false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 := dsaFast_eval_pipeline ctx io 11#64 arg
    (evalStoreWorldProg mlDsa87NttFastProg [] ctx io 10#64 arg mem0).2
    false true false false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10m := h10.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h10m
  have h1m := h1.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true, swCondStep_true_pair] at h1m
  have h11m := h11.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h11m
  have hp10 := (dsaFastPrefix_eval ctx io 10#64 arg { mem := mem0 }).2.1
  have hp1  := (dsaFastPrefix_eval ctx io 1#64 arg { mem := mem0 }).2.1
  have htblAgree := dsaFast_eval_stage_agree dsaFastTableStmt dsaFastTableStmt_noCall dsaFastTableStmt_defInit_noOp (w := { mem := mem0 }) hp10 hp1
  have htblInv1 := dsaFastInv_preserved dsaFastTableStmt dsaFastTableStmt_presInv _ { mem := mem0 } hp1
  have hm10Eq : (evalStoreWorldProg mlDsa87NttFastProg [] ctx io 10#64 arg mem0).2 =
      (evalStoreWorldStmt [] dsaFastTableStmt (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io 1#64 arg) { mem := mem0 }).1 { mem := mem0 }).2.mem :=
    h10m.trans (congrArg World.mem htblAgree)
  have hworldEq :
      ({ mem := (evalStoreWorldProg mlDsa87NttFastProg [] ctx io 10#64 arg mem0).2 } : World) =
      (evalStoreWorldStmt [] dsaFastTableStmt (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io 1#64 arg) { mem := mem0 }).1 { mem := mem0 }).2 := by
    cases hst : (evalStoreWorldStmt [] dsaFastTableStmt (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io 1#64 arg) { mem := mem0 }).1 { mem := mem0 }).2
    simp only [World.mk.injEq]; rw [hm10Eq, hst]
  have hstep : ∀ (w1 w2 : World), w1 = w2 →
      (evalStoreWorldStmt [] dsaFastNttStmt
        (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io 11#64 arg) w1).1 w1).2.mem =
      (evalStoreWorldStmt [] dsaFastNttStmt
        (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io 11#64 arg) w2).1 w2).2.mem := by
    intro w1 w2 h; subst h; rfl
  apply Prod.ext
  · exact (h11.2.1 rfl rfl).trans (h1.2.1 rfl rfl).symm
  · refine h11m.trans ((hstep _ _ hworldEq).trans ?_)
    have hp11 := (dsaFastPrefix_eval ctx io 11#64 arg (evalStoreWorldStmt [] dsaFastTableStmt (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io 1#64 arg) { mem := mem0 }).1 { mem := mem0 }).2).2.1
    exact (congrArg World.mem (dsaFast_eval_stage_agree dsaFastNttStmt dsaFastNttStmt_noCall dsaFastNttStmt_defInit_noOp hp11 htblInv1)).trans h1m.symm

theorem dsaFast_spec_cached_op12_eq_op2 (ctx io arg : BitVec 64) (mem0 : Mem) :
    let m10 := (evalStoreWorldProg mlDsa87NttFastProg [] ctx io 10#64 arg mem0).2
    evalStoreWorldProg mlDsa87NttFastProg [] ctx io 12#64 arg m10 =
    evalStoreWorldProg mlDsa87NttFastProg [] ctx io 2#64 arg mem0 := by
  dsimp only
  have h10 := dsaFast_eval_pipeline ctx io 10#64 arg mem0 true false false false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := dsaFast_eval_pipeline ctx io 2#64 arg mem0 true false true false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 := dsaFast_eval_pipeline ctx io 12#64 arg
    (evalStoreWorldProg mlDsa87NttFastProg [] ctx io 10#64 arg mem0).2
    false false true false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10m := h10.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h10m
  have h2m := h2.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true, swCondStep_false, swCondStep_true_pair] at h2m
  have h12m := h12.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h12m
  have hp10 := (dsaFastPrefix_eval ctx io 10#64 arg { mem := mem0 }).2.1
  have hp2  := (dsaFastPrefix_eval ctx io 2#64 arg { mem := mem0 }).2.1
  have htblAgree := dsaFast_eval_stage_agree dsaFastTableStmt dsaFastTableStmt_noCall dsaFastTableStmt_defInit_noOp (w := { mem := mem0 }) hp10 hp2
  have htblInv2 := dsaFastInv_preserved dsaFastTableStmt dsaFastTableStmt_presInv _ { mem := mem0 } hp2
  have hm10Eq : (evalStoreWorldProg mlDsa87NttFastProg [] ctx io 10#64 arg mem0).2 =
      (evalStoreWorldStmt [] dsaFastTableStmt (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io 2#64 arg) { mem := mem0 }).1 { mem := mem0 }).2.mem :=
    h10m.trans (congrArg World.mem htblAgree)
  have hworldEq :
      ({ mem := (evalStoreWorldProg mlDsa87NttFastProg [] ctx io 10#64 arg mem0).2 } : World) =
      (evalStoreWorldStmt [] dsaFastTableStmt (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io 2#64 arg) { mem := mem0 }).1 { mem := mem0 }).2 := by
    cases hst : (evalStoreWorldStmt [] dsaFastTableStmt (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io 2#64 arg) { mem := mem0 }).1 { mem := mem0 }).2
    simp only [World.mk.injEq]; rw [hm10Eq, hst]
  have hstep : ∀ (w1 w2 : World), w1 = w2 →
      (evalStoreWorldStmt [] dsaFastInttStmt
        (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io 12#64 arg) w1).1 w1).2.mem =
      (evalStoreWorldStmt [] dsaFastInttStmt
        (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io 12#64 arg) w2).1 w2).2.mem := by
    intro w1 w2 h; subst h; rfl
  apply Prod.ext
  · exact (h12.2.1 rfl rfl).trans (h2.2.1 rfl rfl).symm
  · refine h12m.trans ((hstep _ _ hworldEq).trans ?_)
    have hp12 := (dsaFastPrefix_eval ctx io 12#64 arg (evalStoreWorldStmt [] dsaFastTableStmt (evalSWStmtList dsaFastPrefixStmts (initSlotEnv ctx io 2#64 arg) { mem := mem0 }).1 { mem := mem0 }).2).2.1
    exact (congrArg World.mem (dsaFast_eval_stage_agree dsaFastInttStmt dsaFastInttStmt_noCall dsaFastInttStmt_defInit_noOp hp12 htblInv2)).trans h2m.symm

/-- **Spec-level Pointwise MultiplyNTT Equivalence (`dsaFast_spec_op13_eq_op3`)**:
In ML-DSA-87, `op = 13` (cached-path PointwiseMul) and `op = 3` (self-contained PointwiseMul)
produce the **EXACT SAME** `(0#64, postMem)` across ALL `2^64` bytes (neither mutates `%ctx`)! -/
theorem dsaFast_spec_op13_eq_op3 (ctx io arg : BitVec 64) (mem0 : Mem) :
    evalStoreWorldProg mlDsa87NttFastProg [] ctx io 13#64 arg mem0 =
    evalStoreWorldProg mlDsa87NttFastProg [] ctx io 3#64 arg mem0 := by
  have h3 := dsaFast_eval_pipeline ctx io 3#64 arg mem0 false false false true false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 := dsaFast_eval_pipeline ctx io 13#64 arg mem0 false false false true false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3m := h3.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h3m
  have h13m := h13.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h13m
  have hp3 := (dsaFastPrefix_eval ctx io 3#64 arg { mem := mem0 }).2.1
  have hp13 := (dsaFastPrefix_eval ctx io 13#64 arg { mem := mem0 }).2.1
  apply Prod.ext
  · exact (h13.2.1 rfl rfl).trans (h3.2.1 rfl rfl).symm
  · exact h13m.trans ((congrArg World.mem (dsaFast_eval_stage_agree dsaFastMulStmt dsaFastMulStmt_noCall dsaFastMulStmt_defInit_noOp hp13 hp3)).trans h3m.symm)

/-- **Verbatim Machine-Byte Theorem (`mlDsa87NttFast_x86_bytes_op10_init_zeta`)**:
Executing `op = 10` on the 3,303-byte register-allocated binary returns `0#64`, writes the
exact FIPS 204 Montgomery `pow_zeta_R[m] = (1753^m * 2^32) mod 8380417` and
`zeta_mont[k] = (1753^{BitRev8(k)} * 2^32) mod 8380417` table into `ctx[0..2048)`, leaves
EVERY byte outside `ctx[0..2048)` (including ALL of `%io`!) completely untouched, and uses
`≤ 176 B` stack! -/
theorem mlDsa87NttFast_x86_bytes_op10_init_zeta
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hop : init.rdx = 10#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttFastEntryPre init writable) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked mlDsa87NttFastChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.regs .rax = 0#64 ∧
      post.peakStack ≤ 176 ∧
      let heap := unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem
      MemPreservedOutside init.rdi 2048 init.mem0 heap ∧
      (∀ m : Nat, m < 256 →
        (readU32 heap (init.rdi + BitVec.ofNat 64 (4 * m))).toNat =
          (NobleMlDsa87Sem.powModQ 1753 m * (2 ^ 32)) % 8380417) ∧
      (∀ k : Nat, k < 256 →
        (readU32 heap (init.rdi + 1024#64 + BitVec.ofNat 64 (4 * k))).toNat =
          (NobleMlDsa87Sem.powModQ 1753 (bitRev8 k) * (2 ^ 32)) % 8380417) := by
  obtain ⟨steps, post, hexec, _, hlp⟩ :=
    mlDsa87NttFast_ra_pcc_sound init writable stackLimit stackMem0 havoc halign hbudget hdisj hpre
  obtain ⟨hhalt, _, _, hrax, _, hheap, _, _, _, _, _, _, _, hpk⟩ := hlp
  simp only [List.map_nil, mlDsa87NttFast_static_stack_bound] at hrax hheap hpk
  obtain ⟨hctxR, hctxW, _, _⟩ := dsaFastEntryPre_spans init writable hpre
  have h10 := dsaFast_eval_pipeline init.rdi init.rsi 10#64 init.rcx init.mem0
    true false false false false false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10m := h10.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h10m
  have hp := dsaFastPrefix_eval init.rdi init.rsi 10#64 init.rcx { mem := init.mem0 }
  have htbl := dsaFastTableStmt_safe_and_exact init.rdi init.rsi 10#64 init.rcx
    init.readable writable hctxR hctxW _ { mem := init.mem0 } hp.2.1
  rcases hres : evalStoreWorldStmt [] dsaFastTableStmt
      (evalSWStmtList dsaFastPrefixStmts (initSlotEnv init.rdi init.rsi 10#64 init.rcx) { mem := init.mem0 }).1
      { mem := init.mem0 } with ⟨eTbl, stTbl⟩
  rw [hres] at h10m htbl
  dsimp only at h10m htbl
  have hheapEq : unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem = stTbl.mem := by
    funext a
    rw [hheap a, hop, h10m]
  refine ⟨steps, post, hexec, hhalt, ?_, hpk, ?_, ?_, ?_⟩
  · rw [hrax, hop]; exact h10.2.1 rfl rfl
  · rw [hheapEq]; exact htbl.2.2.2.1
  · rw [hheapEq]; exact htbl.2.2.2.2.1
  · rw [hheapEq]; exact htbl.2.2.2.2.2

/-- **Verbatim Machine-Byte Theorem (`mlDsa87NttFast_x86_bytes_cached_op11_eq_op1`)**:
Cached-zeta ML-DSA-87 Forward NTT (`op = 10` then `op = 11`) preserves `%ctx[0..2048)` read-only
AND agrees across ALL `2^64` bytes with self-contained `op = 1`! -/
theorem mlDsa87NttFast_x86_bytes_cached_op11_eq_op1
    (init10 : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc10 havoc11 havoc1 : RAHavoc)
    (hop10 : init10.rdx = 10#64)
    (hdisjBuf : DisjointSpan init10.rdi 2048 init10.rsi 1024)
    (halign : init10.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init10.rsp0 stackLimit init10.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttFastEntryPre init10 writable) :
    ∃ (s10 : Nat) (p10 : RALinkedState) (s11 : Nat) (p11 : RALinkedState) (s1 : Nat) (p1 : RALinkedState),
      let heap10 := unifiedToHeapMem init10.rsp0 stackLimit init10.mem0 p10.mem
      let init11 := { init10 with rdx := 11#64, mem0 := heap10 }
      let init1  := { init10 with rdx := 1#64 }
      let heap11 := unifiedToHeapMem init11.rsp0 stackLimit init11.mem0 p11.mem
      let heap1  := unifiedToHeapMem init1.rsp0 stackLimit init1.mem0 p1.mem
      ExecRALinked mlDsa87NttFastChunks.flatten [] init10.readable writable havoc10 s10
        (mkInitialRAState init10 stackLimit stackMem0) p10 ∧
      ExecRALinked mlDsa87NttFastChunks.flatten [] init11.readable writable havoc11 s11
        (mkInitialRAState init11 stackLimit stackMem0) p11 ∧
      ExecRALinked mlDsa87NttFastChunks.flatten [] init1.readable writable havoc1 s1
        (mkInitialRAState init1 stackLimit stackMem0) p1 ∧
      p10.regs .rax = 0#64 ∧ p11.regs .rax = 0#64 ∧ p1.regs .rax = 0#64 ∧
      (∀ off : Nat, off < 2048 → heap11 (init10.rdi + BitVec.ofNat 64 off) = heap10 (init10.rdi + BitVec.ofNat 64 off)) ∧
      (∀ a : BitVec 64, heap11 a = heap1 a) ∧
      p10.peakStack ≤ 176 ∧ p11.peakStack ≤ 176 ∧ p1.peakStack ≤ 176 := by
  obtain ⟨s10, p10, hex10, _, hlp10⟩ :=
    mlDsa87NttFast_ra_pcc_sound init10 writable stackLimit stackMem0 havoc10 halign hbudget hdisj hpre
  let heap10 := unifiedToHeapMem init10.rsp0 stackLimit init10.mem0 p10.mem
  let init11 : MemAbiInitState := { init10 with rdx := 11#64, mem0 := heap10 }
  let init1  : MemAbiInitState := { init10 with rdx := 1#64 }
  have hpre11 := dsaFastEntryPre_with_op_mem hpre 11#64 heap10
  have hpre1  := dsaFastEntryPre_with_op_mem hpre 1#64 init10.mem0
  obtain ⟨s11, p11, hex11, _, hlp11⟩ :=
    mlDsa87NttFast_ra_pcc_sound init11 writable stackLimit stackMem0 havoc11 halign hbudget hdisj hpre11
  obtain ⟨s1, p1, hex1, _, hlp1⟩ :=
    mlDsa87NttFast_ra_pcc_sound init1 writable stackLimit stackMem0 havoc1 halign hbudget hdisj hpre1
  obtain ⟨_, _, _, hrax10, _, hheap10, _, _, _, _, _, _, _, hpk10⟩ := hlp10
  obtain ⟨_, _, _, hrax11, _, hheap11, _, _, _, _, _, _, _, hpk11⟩ := hlp11
  obtain ⟨_, _, _, hrax1, _, hheap1, _, _, _, _, _, _, _, hpk1⟩ := hlp1
  simp only [List.map_nil, mlDsa87NttFast_static_stack_bound] at hrax10 hheap10 hpk10 hrax11 hheap11 hpk11 hrax1 hheap1 hpk1
  have hheap10Eq : heap10 = (evalStoreWorldProg mlDsa87NttFastProg [] init10.rdi init10.rsi 10#64 init10.rcx init10.mem0).2 := by
    funext a
    exact (hheap10 a).trans (congrFun (congrArg Prod.snd (evalSWProg_eq_of_args mlDsa87NttFastProg [] rfl rfl hop10 rfl rfl)) a)
  have hprog10 := evalSWProg_eq_of_args mlDsa87NttFastProg [] (rfl : init10.rdi = init10.rdi) (rfl : init10.rsi = init10.rsi) hop10 (rfl : init10.rcx = init10.rcx) (rfl : init10.mem0 = init10.mem0)
  have hprogARaw := evalSWProg_eq_of_args mlDsa87NttFastProg []
    (show init11.rdi = init10.rdi from rfl)
    (show init11.rsi = init10.rsi from rfl)
    (show init11.rdx = 11#64 from rfl)
    (show init11.rcx = init10.rcx from rfl)
    (show init11.mem0 = heap10 from rfl)
  have hprogA := evalSWProg_eq_of_args mlDsa87NttFastProg []
    (show init11.rdi = init10.rdi from rfl)
    (show init11.rsi = init10.rsi from rfl)
    (show init11.rdx = 11#64 from rfl)
    (show init11.rcx = init10.rcx from rfl)
    (show init11.mem0 = (evalStoreWorldProg mlDsa87NttFastProg [] init10.rdi init10.rsi 10#64 init10.rcx init10.mem0).2 from hheap10Eq)
  have hprogB := evalSWProg_eq_of_args mlDsa87NttFastProg []
    (show init1.rdi = init10.rdi from rfl)
    (show init1.rsi = init10.rsi from rfl)
    (show init1.rdx = 1#64 from rfl)
    (show init1.rcx = init10.rcx from rfl)
    (show init1.mem0 = init10.mem0 from rfl)
  have heqSpec := dsaFast_spec_cached_op11_eq_op1 init10.rdi init10.rsi init10.rcx init10.mem0
  have h10p := dsaFast_eval_pipeline init10.rdi init10.rsi 10#64 init10.rcx init10.mem0
    true false false false false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11p := dsaFast_eval_pipeline init10.rdi init10.rsi 11#64 init10.rcx heap10
    false true false false false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1p := dsaFast_eval_pipeline init10.rdi init10.rsi 1#64 init10.rcx init10.mem0
    true true false false false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11m := h11p.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h11m
  obtain ⟨hctxR, _, hioR, hioW⟩ := dsaFastEntryPre_spans init10 writable hpre
  have hfp := dsaFastNttStmt_safe_and_footprint init10.rdi init10.rsi 11#64 init10.rcx
    init10.readable writable hctxR hioR hioW _ { mem := heap10 }
    (dsaFastPrefix_eval init10.rdi init10.rsi 11#64 init10.rcx { mem := heap10 }).2.1
  rcases hres : evalStoreWorldStmt [] dsaFastNttStmt
      (evalSWStmtList dsaFastPrefixStmts (initSlotEnv init10.rdi init10.rsi 11#64 init10.rcx) { mem := heap10 }).1
      { mem := heap10 } with ⟨eOp, stOp⟩
  rw [hres] at h11m hfp
  dsimp only at h11m hfp
  refine ⟨s10, p10, s11, p11, s1, p1, hex10, hex11, hex1, ?_, ?_, ?_, ?_, ?_, hpk10, hpk11, hpk1⟩
  · exact hrax10.trans ((congrArg Prod.fst hprog10).trans (h10p.2.1 rfl rfl))
  · exact hrax11.trans ((congrArg Prod.fst hprogARaw).trans (h11p.2.1 rfl rfl))
  · exact hrax1.trans ((congrArg Prod.fst hprogB).trans (h1p.2.1 rfl rfl))
  · intro off hoff
    have hstep := (hheap11 (init10.rdi + BitVec.ofNat 64 off)).trans (congrFun (congrArg Prod.snd hprogARaw) _)
    rw [hstep, h11m]
    exact memPreservedOutside_disjoint hfp.2.2.2
      (fun i j hi hj heq => hdisjBuf j i hj hi heq.symm) off hoff
  · intro a
    exact (hheap11 a).trans ((congrFun (congrArg Prod.snd (hprogA.trans (heqSpec.trans hprogB.symm))) a).trans (hheap1 a).symm)

/-- **Verbatim Machine-Byte Theorem (`mlDsa87NttFast_x86_bytes_cached_op12_eq_op2`)**:
Cached-zeta ML-DSA-87 Inverse NTT (`op = 10` then `op = 12`) preserves `%ctx[0..2048)` read-only
AND agrees across ALL `2^64` bytes with self-contained `op = 2`! -/
theorem mlDsa87NttFast_x86_bytes_cached_op12_eq_op2
    (init10 : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc10 havoc12 havoc2 : RAHavoc)
    (hop10 : init10.rdx = 10#64)
    (hdisjBuf : DisjointSpan init10.rdi 2048 init10.rsi 1024)
    (halign : init10.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init10.rsp0 stackLimit init10.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttFastEntryPre init10 writable) :
    ∃ (s10 : Nat) (p10 : RALinkedState) (s12 : Nat) (p12 : RALinkedState) (s2 : Nat) (p2 : RALinkedState),
      let heap10 := unifiedToHeapMem init10.rsp0 stackLimit init10.mem0 p10.mem
      let init12 := { init10 with rdx := 12#64, mem0 := heap10 }
      let init2  := { init10 with rdx := 2#64 }
      let heap12 := unifiedToHeapMem init12.rsp0 stackLimit init12.mem0 p12.mem
      let heap2  := unifiedToHeapMem init2.rsp0 stackLimit init2.mem0 p2.mem
      ExecRALinked mlDsa87NttFastChunks.flatten [] init10.readable writable havoc10 s10
        (mkInitialRAState init10 stackLimit stackMem0) p10 ∧
      ExecRALinked mlDsa87NttFastChunks.flatten [] init12.readable writable havoc12 s12
        (mkInitialRAState init12 stackLimit stackMem0) p12 ∧
      ExecRALinked mlDsa87NttFastChunks.flatten [] init2.readable writable havoc2 s2
        (mkInitialRAState init2 stackLimit stackMem0) p2 ∧
      p10.regs .rax = 0#64 ∧ p12.regs .rax = 0#64 ∧ p2.regs .rax = 0#64 ∧
      (∀ off : Nat, off < 2048 → heap12 (init10.rdi + BitVec.ofNat 64 off) = heap10 (init10.rdi + BitVec.ofNat 64 off)) ∧
      (∀ a : BitVec 64, heap12 a = heap2 a) ∧
      p10.peakStack ≤ 176 ∧ p12.peakStack ≤ 176 ∧ p2.peakStack ≤ 176 := by
  obtain ⟨s10, p10, hex10, _, hlp10⟩ :=
    mlDsa87NttFast_ra_pcc_sound init10 writable stackLimit stackMem0 havoc10 halign hbudget hdisj hpre
  let heap10 := unifiedToHeapMem init10.rsp0 stackLimit init10.mem0 p10.mem
  let init12 : MemAbiInitState := { init10 with rdx := 12#64, mem0 := heap10 }
  let init2  : MemAbiInitState := { init10 with rdx := 2#64 }
  have hpre12 := dsaFastEntryPre_with_op_mem hpre 12#64 heap10
  have hpre2  := dsaFastEntryPre_with_op_mem hpre 2#64 init10.mem0
  obtain ⟨s12, p12, hex12, _, hlp12⟩ :=
    mlDsa87NttFast_ra_pcc_sound init12 writable stackLimit stackMem0 havoc12 halign hbudget hdisj hpre12
  obtain ⟨s2, p2, hex2, _, hlp2⟩ :=
    mlDsa87NttFast_ra_pcc_sound init2 writable stackLimit stackMem0 havoc2 halign hbudget hdisj hpre2
  obtain ⟨_, _, _, hrax10, _, hheap10, _, _, _, _, _, _, _, hpk10⟩ := hlp10
  obtain ⟨_, _, _, hrax12, _, hheap12, _, _, _, _, _, _, _, hpk12⟩ := hlp12
  obtain ⟨_, _, _, hrax2, _, hheap2, _, _, _, _, _, _, _, hpk2⟩ := hlp2
  simp only [List.map_nil, mlDsa87NttFast_static_stack_bound] at hrax10 hheap10 hpk10 hrax12 hheap12 hpk12 hrax2 hheap2 hpk2
  have hheap10Eq : heap10 = (evalStoreWorldProg mlDsa87NttFastProg [] init10.rdi init10.rsi 10#64 init10.rcx init10.mem0).2 := by
    funext a
    exact (hheap10 a).trans (congrFun (congrArg Prod.snd (evalSWProg_eq_of_args mlDsa87NttFastProg [] rfl rfl hop10 rfl rfl)) a)
  have hprog10 := evalSWProg_eq_of_args mlDsa87NttFastProg [] (rfl : init10.rdi = init10.rdi) (rfl : init10.rsi = init10.rsi) hop10 (rfl : init10.rcx = init10.rcx) (rfl : init10.mem0 = init10.mem0)
  have hprogARaw := evalSWProg_eq_of_args mlDsa87NttFastProg []
    (show init12.rdi = init10.rdi from rfl)
    (show init12.rsi = init10.rsi from rfl)
    (show init12.rdx = 12#64 from rfl)
    (show init12.rcx = init10.rcx from rfl)
    (show init12.mem0 = heap10 from rfl)
  have hprogA := evalSWProg_eq_of_args mlDsa87NttFastProg []
    (show init12.rdi = init10.rdi from rfl)
    (show init12.rsi = init10.rsi from rfl)
    (show init12.rdx = 12#64 from rfl)
    (show init12.rcx = init10.rcx from rfl)
    (show init12.mem0 = (evalStoreWorldProg mlDsa87NttFastProg [] init10.rdi init10.rsi 10#64 init10.rcx init10.mem0).2 from hheap10Eq)
  have hprogB := evalSWProg_eq_of_args mlDsa87NttFastProg []
    (show init2.rdi = init10.rdi from rfl)
    (show init2.rsi = init10.rsi from rfl)
    (show init2.rdx = 2#64 from rfl)
    (show init2.rcx = init10.rcx from rfl)
    (show init2.mem0 = init10.mem0 from rfl)
  have heqSpec := dsaFast_spec_cached_op12_eq_op2 init10.rdi init10.rsi init10.rcx init10.mem0
  have h10p := dsaFast_eval_pipeline init10.rdi init10.rsi 10#64 init10.rcx init10.mem0
    true false false false false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12p := dsaFast_eval_pipeline init10.rdi init10.rsi 12#64 init10.rcx heap10
    false false true false false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2p := dsaFast_eval_pipeline init10.rdi init10.rsi 2#64 init10.rcx init10.mem0
    true false true false false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12m := h12p.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h12m
  obtain ⟨hctxR, _, hioR, hioW⟩ := dsaFastEntryPre_spans init10 writable hpre
  have hfp := dsaFastInttStmt_safe_and_footprint init10.rdi init10.rsi 12#64 init10.rcx
    init10.readable writable hctxR hioR hioW _ { mem := heap10 }
    (dsaFastPrefix_eval init10.rdi init10.rsi 12#64 init10.rcx { mem := heap10 }).2.1
  rcases hres : evalStoreWorldStmt [] dsaFastInttStmt
      (evalSWStmtList dsaFastPrefixStmts (initSlotEnv init10.rdi init10.rsi 12#64 init10.rcx) { mem := heap10 }).1
      { mem := heap10 } with ⟨eOp, stOp⟩
  rw [hres] at h12m hfp
  dsimp only at h12m hfp
  refine ⟨s10, p10, s12, p12, s2, p2, hex10, hex12, hex2, ?_, ?_, ?_, ?_, ?_, hpk10, hpk12, hpk2⟩
  · exact hrax10.trans ((congrArg Prod.fst hprog10).trans (h10p.2.1 rfl rfl))
  · exact hrax12.trans ((congrArg Prod.fst hprogARaw).trans (h12p.2.1 rfl rfl))
  · exact hrax2.trans ((congrArg Prod.fst hprogB).trans (h2p.2.1 rfl rfl))
  · intro off hoff
    have hstep := (hheap12 (init10.rdi + BitVec.ofNat 64 off)).trans (congrFun (congrArg Prod.snd hprogARaw) _)
    rw [hstep, h12m]
    exact memPreservedOutside_disjoint hfp.2.2.2
      (fun i j hi hj heq => hdisjBuf j i hj hi heq.symm) off hoff
  · intro a
    exact (hheap12 a).trans ((congrFun (congrArg Prod.snd (hprogA.trans (heqSpec.trans hprogB.symm))) a).trans (hheap2 a).symm)

/-- **Verbatim Machine-Byte Theorem (`mlDsa87NttFast_x86_bytes_cached_op13_eq_op3`)**:
Executing `op = 13` (cached-path Pointwise MultiplyNTT) on the 3,303-byte register-allocated binary
preserves `%ctx[0..2048)` read-only AND agrees across ALL `2^64` bytes with `op = 3`! -/
theorem mlDsa87NttFast_x86_bytes_cached_op13_eq_op3
    (init13 : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc13 havoc3 : RAHavoc)
    (hop13 : init13.rdx = 13#64)
    (hdisjBuf : DisjointSpan init13.rdi 2048 init13.rsi 3072)
    (halign : init13.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init13.rsp0 stackLimit init13.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttFastEntryPre init13 writable) :
    ∃ (s13 : Nat) (p13 : RALinkedState) (s3 : Nat) (p3 : RALinkedState),
      let init3  := { init13 with rdx := 3#64 }
      let heap13 := unifiedToHeapMem init13.rsp0 stackLimit init13.mem0 p13.mem
      let heap3  := unifiedToHeapMem init3.rsp0 stackLimit init3.mem0 p3.mem
      ExecRALinked mlDsa87NttFastChunks.flatten [] init13.readable writable havoc13 s13
        (mkInitialRAState init13 stackLimit stackMem0) p13 ∧
      ExecRALinked mlDsa87NttFastChunks.flatten [] init3.readable writable havoc3 s3
        (mkInitialRAState init3 stackLimit stackMem0) p3 ∧
      p13.regs .rax = 0#64 ∧ p3.regs .rax = 0#64 ∧
      (∀ off : Nat, off < 2048 → heap13 (init13.rdi + BitVec.ofNat 64 off) = init13.mem0 (init13.rdi + BitVec.ofNat 64 off)) ∧
      (∀ a : BitVec 64, heap13 a = heap3 a) ∧
      p13.peakStack ≤ 176 ∧ p3.peakStack ≤ 176 := by
  obtain ⟨s13, p13, hex13, _, hlp13⟩ :=
    mlDsa87NttFast_ra_pcc_sound init13 writable stackLimit stackMem0 havoc13 halign hbudget hdisj hpre
  let init3 : MemAbiInitState := { init13 with rdx := 3#64 }
  have hpre3 := dsaFastEntryPre_with_op_mem hpre 3#64 init13.mem0
  obtain ⟨s3, p3, hex3, _, hlp3⟩ :=
    mlDsa87NttFast_ra_pcc_sound init3 writable stackLimit stackMem0 havoc3 halign hbudget hdisj hpre3
  obtain ⟨_, _, _, hrax13, _, hheap13, _, _, _, _, _, _, _, hpk13⟩ := hlp13
  obtain ⟨_, _, _, hrax3, _, hheap3, _, _, _, _, _, _, _, hpk3⟩ := hlp3
  simp only [List.map_nil, mlDsa87NttFast_static_stack_bound] at hrax13 hheap13 hpk13 hrax3 hheap3 hpk3
  have heqSpec := dsaFast_spec_op13_eq_op3 init13.rdi init13.rsi init13.rcx init13.mem0
  have h13p := dsaFast_eval_pipeline init13.rdi init13.rsi 13#64 init13.rcx init13.mem0
    false false false true false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3p := dsaFast_eval_pipeline init13.rdi init13.rsi 3#64 init13.rcx init13.mem0
    false false false true false false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13m := h13p.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at h13m
  obtain ⟨_, _, hioR, hioW⟩ := dsaFastEntryPre_spans init13 writable hpre
  have hfp := dsaFastMulStmt_safe_and_footprint init13.rdi init13.rsi 13#64 init13.rcx
    init13.readable writable hioR hioW _ { mem := init13.mem0 }
    (dsaFastPrefix_eval init13.rdi init13.rsi 13#64 init13.rcx { mem := init13.mem0 }).2.1
  rcases hres : evalStoreWorldStmt [] dsaFastMulStmt
      (evalSWStmtList dsaFastPrefixStmts (initSlotEnv init13.rdi init13.rsi 13#64 init13.rcx) { mem := init13.mem0 }).1
      { mem := init13.mem0 } with ⟨eOp, stOp⟩
  rw [hres] at h13m hfp
  dsimp only at h13m hfp
  have hprog13 := evalSWProg_eq_of_args mlDsa87NttFastProg [] (rfl : init13.rdi = init13.rdi) (rfl : init13.rsi = init13.rsi) hop13 (rfl : init13.rcx = init13.rcx) (rfl : init13.mem0 = init13.mem0)
  have hprog3 := evalSWProg_eq_of_args mlDsa87NttFastProg []
    (show init3.rdi = init13.rdi from rfl)
    (show init3.rsi = init13.rsi from rfl)
    (show init3.rdx = 3#64 from rfl)
    (show init3.rcx = init13.rcx from rfl)
    (show init3.mem0 = init13.mem0 from rfl)
  refine ⟨s13, p13, s3, p3, hex13, hex3, ?_, ?_, ?_, ?_, hpk13, hpk3⟩
  · exact hrax13.trans ((congrArg Prod.fst hprog13).trans (h13p.2.1 rfl rfl))
  · exact hrax3.trans ((congrArg Prod.fst hprog3).trans (h3p.2.1 rfl rfl))
  · intro off hoff
    have hstep := (hheap13 (init13.rdi + BitVec.ofNat 64 off)).trans (congrFun (congrArg Prod.snd hprog13) _)
    rw [hstep, h13m]
    exact memPreservedOutside_disjoint hfp.2.2.2
      (fun i j hi hj heq => hdisjBuf j i hj hi heq.symm) off hoff
  · intro a
    exact (hheap13 a).trans ((congrFun (congrArg Prod.snd (hprog13.trans (heqSpec.trans hprog3.symm))) a).trans (hheap3 a).symm)

/-- **Verbatim Machine-Byte Fail-Closed Invalid Op (`mlDsa87NttFast_x86_bytes_unknown_op_fail_closed`)**:
For EVERY `op ∉ {1, 2, 3, 4, 5, 10, 11, 12, 13}`, returns `-44#64` with ZERO memory mutation! -/
theorem mlDsa87NttFast_x86_bytes_unknown_op_fail_closed
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hunk : init.rdx ≠ 1#64 ∧ init.rdx ≠ 2#64 ∧ init.rdx ≠ 3#64 ∧ init.rdx ≠ 4#64 ∧
            init.rdx ≠ 5#64 ∧ init.rdx ≠ 10#64 ∧ init.rdx ≠ 11#64 ∧ init.rdx ≠ 12#64 ∧
            init.rdx ≠ 13#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttFastEntryPre init writable) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked mlDsa87NttFastChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.regs .rax = (-44 : BitVec 64) ∧
      (∀ a : BitVec 64, unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem a = init.mem0 a) ∧
      post.peakStack ≤ 176 := by
  obtain ⟨steps, post, hexec, _, hlp⟩ :=
    mlDsa87NttFast_ra_pcc_sound init writable stackLimit stackMem0 havoc halign hbudget hdisj hpre
  obtain ⟨hhalt, _, _, hrax, _, hheap, _, _, _, _, _, _, _, hpk⟩ := hlp
  simp only [List.map_nil, mlDsa87NttFast_static_stack_bound] at hrax hheap hpk
  rcases hunk with ⟨h1, h2, h3, h4, h5, h10, h11, h12, h13⟩
  have hb1 : (init.rdx == 1#64) = false := beq_false_of_ne h1
  have hb2 : (init.rdx == 2#64) = false := beq_false_of_ne h2
  have hb3 : (init.rdx == 3#64) = false := beq_false_of_ne h3
  have hb4 : (init.rdx == 4#64) = false := beq_false_of_ne h4
  have hb5 : (init.rdx == 5#64) = false := beq_false_of_ne h5
  have hb10 : (init.rdx == 10#64) = false := beq_false_of_ne h10
  have hb11 : (init.rdx == 11#64) = false := beq_false_of_ne h11
  have hb12 : (init.rdx == 12#64) = false := beq_false_of_ne h12
  have hb13 : (init.rdx == 13#64) = false := beq_false_of_ne h13
  have hp := dsaFast_eval_pipeline init.rdi init.rsi init.rdx init.rcx init.mem0
    false false false false false false
    (by simp [hb1, hb2, hb10]) (by simp [hb1, hb11]) (by simp [hb2, hb12])
    (by simp [hb3, hb13]) (by simp [hb4]) (by simp [hb5])
  have hpm := hp.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false] at hpm
  refine ⟨steps, post, hexec, hhalt, ?_, ?_, hpk⟩
  · rw [hrax]; exact hp.2.1 rfl rfl
  · intro a; rw [hheap a, hpm]

/-- **Verbatim Machine-Byte Universal Montgomery Reduction (`op = 4`)**:
For EVERY `0 ≤ arg < 8380417 * 2^32`, returns exact `NobleMlDsa87Sem.montReduce arg`
(`< 8380417`, `(res * 2^32) % 8380417 = arg % 8380417`) with ZERO memory mutation! -/
theorem mlDsa87NttFast_x86_bytes_op4_montReduce_eq
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hop : init.rdx = 4#64)
    (harg : init.rcx.toNat < 8380417 * 2 ^ 32)
    (halign : init.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttFastEntryPre init writable) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked mlDsa87NttFastChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.regs .rax = BitVec.ofNat 64 (NobleMlDsa87Sem.montReduce init.rcx.toNat) ∧
      (∀ a : BitVec 64, unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem a = init.mem0 a) ∧
      post.peakStack ≤ 176 := by
  obtain ⟨steps, post, hexec, _, hlp⟩ :=
    mlDsa87NttFast_ra_pcc_sound init writable stackLimit stackMem0 havoc halign hbudget hdisj hpre
  obtain ⟨hhalt, _, _, hrax, _, hheap, _, _, _, _, _, _, _, hpk⟩ := hlp
  simp only [List.map_nil, mlDsa87NttFast_static_stack_bound] at hrax hheap hpk
  have hp := dsaFast_eval_pipeline init.rdi init.rsi 4#64 init.rcx init.mem0
    false false false false true false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpm := hp.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at hpm
  have hi0 := (dsaFastPrefix_eval init.rdi init.rsi 4#64 init.rcx { mem := init.mem0 }).2.1
  have hOp4Mem : ∀ e, (evalStoreWorldStmt [] dsaFastOp4Stmt e { mem := init.mem0 }).2 = { mem := init.mem0 } := by
    intro e; unfold dsaFastOp4Stmt; rw [evalStoreWorldStmt_seq_eq]; exact evalSWStmtList_pure_mem _ (by decide) e _
  refine ⟨steps, post, hexec, hhalt, ?_, ?_, hpk⟩
  · rw [hrax, hop, hp.2.2.1 rfl rfl rfl rfl rfl rfl]
    unfold dsaFastOp4Stmt
    rw [evalStoreWorldStmt_seq_eq]
    repeat (rw [evalSWList_binOp]; simp only [evalScalarBinOp, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hi0.s3, hi0.s17, hi0.s25, hi0.s26, hi0.s27])
    rw [evalSWStmtList_nil]; simp only [updateSlot_apply, ↓reduceIte]
    exact dsaFastMontReduce_bv init.rcx harg
  · intro a; rw [hheap a, hop, hpm, hOp4Mem]

/-- **Verbatim Machine-Byte Universal Barrett Reduction (`op = 5`)**:
For EVERY `0 ≤ arg < 2^32`, returns exact `NobleMlDsa87Sem.barrettReduce arg = arg % 8380417`
with ZERO memory mutation! -/
theorem mlDsa87NttFast_x86_bytes_op5_barrettReduce_eq
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hop : init.rdx = 5#64)
    (harg : init.rcx.toNat < 2 ^ 32)
    (halign : init.rsp0.toNat % 16 = 8)
    (hbudget : 176 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttFastEntryPre init writable) :
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinked mlDsa87NttFastChunks.flatten [] init.readable writable havoc steps
        (mkInitialRAState init stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.regs .rax = BitVec.ofNat 64 (init.rcx.toNat % 8380417) ∧
      (∀ a : BitVec 64, unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem a = init.mem0 a) ∧
      post.peakStack ≤ 176 := by
  obtain ⟨steps, post, hexec, _, hlp⟩ :=
    mlDsa87NttFast_ra_pcc_sound init writable stackLimit stackMem0 havoc halign hbudget hdisj hpre
  obtain ⟨hhalt, _, _, hrax, _, hheap, _, _, _, _, _, _, _, hpk⟩ := hlp
  simp only [List.map_nil, mlDsa87NttFast_static_stack_bound] at hrax hheap hpk
  have hp := dsaFast_eval_pipeline init.rdi init.rsi 5#64 init.rcx init.mem0
    false false false false false true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpm := hp.1
  rw [swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_false, swCondStep_true_pair] at hpm
  have hi0 := (dsaFastPrefix_eval init.rdi init.rsi 5#64 init.rcx { mem := init.mem0 }).2.1
  have hOp5Mem : ∀ e, (evalStoreWorldStmt [] dsaFastOp5Stmt e { mem := init.mem0 }).2 = { mem := init.mem0 } := by
    intro e; unfold dsaFastOp5Stmt; rw [evalStoreWorldStmt_seq_eq]; exact evalSWStmtList_pure_mem _ (by decide) e _
  refine ⟨steps, post, hexec, hhalt, ?_, ?_, hpk⟩
  · rw [hrax, hop, hp.2.2.2 rfl rfl rfl rfl rfl rfl]
    unfold dsaFastOp5Stmt
    rw [evalStoreWorldStmt_seq_eq]
    repeat (rw [evalSWList_binOp]; simp only [evalScalarBinOp, updateSlot_apply, Nat.reduceEqDiff, ↓reduceIte, hi0.s3, hi0.s18, hi0.s26, hi0.s32])
    rw [evalSWStmtList_nil]; simp only [updateSlot_apply, ↓reduceIte]
    have hbar := NobleMlDsa87Sem.barrettReduce_mod_eq init.rcx.toNat harg
    dsimp only [NobleMlDsa87Sem.q] at hbar
    rw [← hbar]
    apply BitVec.eq_of_toNat_eq
    unfold NobleMlDsa87Sem.barrettReduce NobleMlDsa87Sem.barrettM54 NobleMlDsa87Sem.q
    have hm1 : (init.rcx * 2149582593#64).toNat = init.rcx.toNat * 2149582593 := by
      rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega
    have htEq : ((init.rcx * 2149582593#64) >>> ((54#64).toNat % 64)).toNat = (init.rcx.toNat * 2149582593) / (2 ^ 54) := by
      rw [BitVec.toNat_ushiftRight, hm1]
      change (init.rcx.toNat * 2149582593) >>> 54 = (init.rcx.toNat * 2149582593) / (2 ^ 54)
      exact Nat.shiftRight_eq_div_pow _ 54
    have htLe : (init.rcx.toNat * 2149582593) / (2 ^ 54) * 8380417 ≤ init.rcx.toNat := by omega
    have hmulQ : (((init.rcx * 2149582593#64) >>> ((54#64).toNat % 64)) * 8380417#64).toNat =
        ((init.rcx.toNat * 2149582593) / (2 ^ 54)) * 8380417 := by
      rw [BitVec.toNat_mul, htEq]; simp only [BitVec.toNat_ofNat]; omega
    let rBv := init.rcx - ((init.rcx * 2149582593#64) >>> ((54#64).toNat % 64)) * 8380417#64
    let rNat := init.rcx.toNat - ((init.rcx.toNat * 2149582593) / (2 ^ 54)) * 8380417
    have hrEq : rBv.toNat = rNat := by
      dsimp only [rBv, rNat]; rw [BitVec.toNat_sub, hmulQ]; omega
    have hrLt : rNat < 2 * 8380417 := by omega
    change (rBv - (if BitVec.ule 8380417#64 rBv then 1#64 else 0#64) * 8380417#64).toNat =
      (BitVec.ofNat 64 (if rNat ≥ 8380417 then rNat - 8380417 else rNat)).toNat
    by_cases hge : 8380417 ≤ rNat
    · have hule : BitVec.ule 8380417#64 rBv = true := by
        simp only [BitVec.ule, hrEq, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
      rw [hule, if_pos rfl, if_pos hge, BitVec.toNat_sub, BitVec.toNat_mul]
      change (2 ^ 64 - ((1#64).toNat * (8380417#64).toNat) % 2 ^ 64 + rBv.toNat) % 2 ^ 64 =
        (BitVec.ofNat 64 (rNat - 8380417)).toNat
      rw [hrEq]; simp only [BitVec.toNat_ofNat]; omega
    · have hule : BitVec.ule 8380417#64 rBv = false := by
        simp only [BitVec.ule, hrEq, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
      rw [hule, if_neg (by decide), if_neg hge, BitVec.toNat_sub, BitVec.toNat_mul]
      change (2 ^ 64 - ((0#64).toNat * (8380417#64).toNat) % 2 ^ 64 + rBv.toNat) % 2 ^ 64 =
        (BitVec.ofNat 64 rNat).toNat
      rw [hrEq]; simp only [BitVec.toNat_ofNat]; omega
  · intro a; rw [hheap a, hop, hpm, hOp5Mem]


/-! ============================================================================
    SECTION 5: Constructive `NobleNonVacuous` Witnesses & `#noble_nonvacuous_check`
               Audit on Every Exported Machine-Byte Theorem
============================================================================ -/

private def nttFastCtxAddr : BitVec 64 := 0x10000#64
private def nttFastIoAddr  : BitVec 64 := 0x20000#64

private def nttFastKemRanges : List MemRange :=
  [(nttFastCtxAddr, 1024#64), (nttFastIoAddr, 2048#64)]

private def nttFastDsaRanges : List MemRange :=
  [(nttFastCtxAddr, 2048#64), (nttFastIoAddr, 4096#64)]

private def mkNttFastInit (ranges : List MemRange) (op : BitVec 64) : MemAbiInitState where
  rdi := nttFastCtxAddr
  rsi := nttFastIoAddr
  rdx := op
  rcx := 0#64
  rax0 := 0#64
  rbx0 := 0#64
  rbp0 := 0#64
  r8_0 := 0#64
  r9_0 := 0#64
  r10_0 := 0#64
  r11_0 := 0#64
  r12_0 := 0#64
  r13_0 := 0#64
  r14_0 := 0#64
  r15_0 := 0#64
  zf0 := none
  sf0 := none
  of0 := none
  cf0 := none
  rsp0 := 0x800008#64
  retAddr := 0x400000#64
  mem0 := fun _ => 0
  readable := ranges

private theorem nttFast_disjointKem :
    DisjointSpan nttFastCtxAddr 512 nttFastIoAddr 1536 := by
  intro i j hi hj heq
  have hnat := congrArg BitVec.toNat heq
  simp only [nttFastCtxAddr, nttFastIoAddr, BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at hnat
  omega

private theorem nttFast_disjointDsa :
    DisjointSpan nttFastCtxAddr 2048 nttFastIoAddr 3072 := by
  intro i j hi hj heq
  have hnat := congrArg BitVec.toNat heq
  simp only [nttFastCtxAddr, nttFastIoAddr, BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at hnat
  omega

private theorem nttFast_kemStackDisj :
    StackMemDisjoint (mkNttFastInit nttFastKemRanges 10#64).rsp0 4096
      (mkNttFastInit nttFastKemRanges 10#64).readable nttFastKemRanges := by
  dsimp only [mkNttFastInit]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr
    simp only [nttFastKemRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr
    simp only [nttFastKemRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem nttFast_dsaStackDisj :
    StackMemDisjoint (mkNttFastInit nttFastDsaRanges 10#64).rsp0 4096
      (mkNttFastInit nttFastDsaRanges 10#64).readable nttFastDsaRanges := by
  dsimp only [mkNttFastInit]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr
    simp only [nttFastDsaRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr
    simp only [nttFastDsaRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem nttFast_kemEntryPreSat :
    SWEntryPreSat mlkem1024NttFastEntryPre (mkNttFastInit nttFastKemRanges 10#64) nttFastKemRanges := by
  dsimp only [mkNttFastInit]
  refine ⟨fun _ h => by simp [mlkem1024NttFastEntryPre] at h, ?_,
          fun _ h => by simp [mlkem1024NttFastEntryPre] at h,
          fun _ h => by simp [mlkem1024NttFastEntryPre] at h,
          fun _ h => by simp [mlkem1024NttFastEntryPre] at h⟩
  intro p hp
  simp only [mlkem1024NttFastEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [argAt4]
    exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · simp only [argAt4]
    exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩

private theorem nttFast_dsaEntryPreSat :
    SWEntryPreSat mlDsa87NttFastEntryPre (mkNttFastInit nttFastDsaRanges 10#64) nttFastDsaRanges := by
  dsimp only [mkNttFastInit]
  refine ⟨fun _ h => by simp [mlDsa87NttFastEntryPre] at h, ?_,
          fun _ h => by simp [mlDsa87NttFastEntryPre] at h,
          fun _ h => by simp [mlDsa87NttFastEntryPre] at h,
          fun _ h => by simp [mlDsa87NttFastEntryPre] at h⟩
  intro p hp
  simp only [mlDsa87NttFastEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [argAt4]
    exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · simp only [argAt4]
    exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩

/-- **Theorem (`mlkem1024NttFast_ra_pcc_sound_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of the ML-KEM-1024 fast
register-allocated & cached-zeta hardware theorems are jointly satisfiable. -/
theorem mlkem1024NttFast_ra_pcc_sound_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rdx = 10#64 ∧
      DisjointSpan p.1.rdi 512 p.1.rsi 1536 ∧
      p.1.rsp0.toNat % 16 = 8 ∧
      176 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat mlkem1024NttFastEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkNttFastInit nttFastKemRanges 10#64, nttFastKemRanges, 4096)
    ⟨rfl, nttFast_disjointKem, by decide, by decide, nttFast_kemStackDisj, nttFast_kemEntryPreSat⟩

/-- **Theorem (`mlDsa87NttFast_ra_pcc_sound_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of the ML-DSA-87 fast
register-allocated & cached-zeta hardware theorems are jointly satisfiable. -/
theorem mlDsa87NttFast_ra_pcc_sound_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rdx = 10#64 ∧
      DisjointSpan p.1.rdi 2048 p.1.rsi 3072 ∧
      p.1.rsp0.toNat % 16 = 8 ∧
      176 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat mlDsa87NttFastEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkNttFastInit nttFastDsaRanges 10#64, nttFastDsaRanges, 4096)
    ⟨rfl, nttFast_disjointDsa, by decide, by decide, nttFast_dsaStackDisj, nttFast_dsaEntryPreSat⟩

#noble_nonvacuous_check mlkem1024NttFast_ra_pcc_sound
#noble_nonvacuous_check mlkem1024NttFast_x86_bytes_op10_init_zeta
#noble_nonvacuous_check mlkem1024NttFast_x86_bytes_cached_op11_eq_op1
#noble_nonvacuous_check mlkem1024NttFast_x86_bytes_cached_op12_eq_op2
#noble_nonvacuous_check mlkem1024NttFast_x86_bytes_cached_op13_eq_op3
#noble_nonvacuous_check mlkem1024NttFast_x86_bytes_unknown_op_fail_closed
#noble_nonvacuous_check mlkem1024NttFast_x86_bytes_op5_barrettReduce_eq
#noble_nonvacuous_check mlkem1024NttFast_x86_bytes_op4_montReduce_eq

#noble_nonvacuous_check mlDsa87NttFast_ra_pcc_sound
#noble_nonvacuous_check mlDsa87NttFast_x86_bytes_op10_init_zeta
#noble_nonvacuous_check mlDsa87NttFast_x86_bytes_cached_op11_eq_op1
#noble_nonvacuous_check mlDsa87NttFast_x86_bytes_cached_op12_eq_op2
#noble_nonvacuous_check mlDsa87NttFast_x86_bytes_cached_op13_eq_op3
#noble_nonvacuous_check mlDsa87NttFast_x86_bytes_unknown_op_fail_closed
#noble_nonvacuous_check mlDsa87NttFast_x86_bytes_op4_montReduce_eq
#noble_nonvacuous_check mlDsa87NttFast_x86_bytes_op5_barrettReduce_eq

end NobleNttFastRegAllocByteProof
