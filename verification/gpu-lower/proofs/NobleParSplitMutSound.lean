import NobleLexicalBorrowSound

/-!
# Formal Determinism, Confluence & Schedule-Invariance of `par_split_mut` (`NobleParSplitMutSound`)

Pure Lean 4.35 mechanized proof for Noble's structured disjoint fork-join data-parallelism layer
(`crates/noble-ssa/src/par_split_mut.rs`) built directly on `NobleLexicalBorrowSound`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `partial`, zero `native_decide`, zero `bv_decide`,
zero `implemented_by` (`#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`).

## Main Exported Theorems
1. **N-Way Partition Disjointness & Exact Coverage:**
   - `parSplitPartition_pairwise_disjoint`: any valid monotonic chunk partition `partitionRegion r lens`
     with `sumLens lens = r.2.toNat` yields pairwise byte-disjoint sub-regions (`i ≠ j → rangesDisjoint r_i r_j`).
   - `parSplitPartition_exact_cover`: `inRange a r ↔ ∃ p ∈ partitionRegion r lens, inRange a p`.
2. **Two-Way Disjoint Kernel Commutativity & Confluence:**
   - `parSplitMut_commutes`: for ANY two `SliceConfined` sequential kernels `f_left` on `left` and
     `f_right` on `right` with `rangesDisjoint left right`, `f_right (f_left m) = f_left (f_right m)`.
   - `parSplitMut_preserves_caller_frame`: both orders preserve every byte outside parent `r`.
3. **N-Way Arbitrary Schedule / Permutation Invariance:**
   - `parSplitMutN_schedule_invariant`: executing any `List.Perm` permutation of pairwise-disjoint
     `SliceConfined` tasks produces the exact bit-for-bit identical final `Mem`.
   - `concrete_4way_par_split_mut_schedule_invariant`: concrete 4-way `[0..8), [8..16), [16..24), [24..32)`
     parallel byte-transform witness invariant across all permutations.
4. **Fail-Closed Negative Controls:**
   - `neg_overlapping_partition_rejected`
   - `neg_oob_partition_rejected`
   - `neg_overlapping_kernels_not_commutative`
-/

namespace NobleParSplitMutSound

open NobleMemSem
open NobleLexicalBorrowSound

/-! ## 1. Propositional Disjointness & N-Way Region Partitioning -/

/-- Two 64-bit byte regions `r1` and `r2` are strictly byte-disjoint if no address lies in both. -/
def rangesDisjoint (r1 r2 : MemRange) : Prop :=
  ∀ a : BitVec 64, inRange a r1 → inRange a r2 → False

theorem rangesDisjoint_symm {r1 r2 : MemRange} (h : rangesDisjoint r1 r2) :
    rangesDisjoint r2 r1 :=
  fun a h2 h1 => h a h1 h2

theorem rangesDisjointB_implies_rangesDisjoint {r1 r2 : MemRange}
    (hNW1 : noWrapNat r1) (hNW2 : noWrapNat r2)
    (hDisjB : rangesDisjointB r1 r2 = true) :
    rangesDisjoint r1 r2 := by
  intro a h1 h2
  exact rangesDisjointB_sound r1 r2 a
    (noWrapNat_implies_noWrapB r1 hNW1)
    (noWrapNat_implies_noWrapB r2 hNW2)
    hDisjB h1 h2

/-- Natural-number sum of a list of 64-bit chunk lengths. -/
@[simp] def sumLens : List (BitVec 64) → Nat
  | [] => 0
  | l :: ls => l.toNat + sumLens ls

/-- Partition a parent byte region `r` into contiguous sub-regions using `splitLeft`/`splitRight`. -/
@[simp] def partitionRegion (r : MemRange) : List (BitVec 64) → List MemRange
  | [] => []
  | l :: ls => splitLeft r l :: partitionRegion (splitRight r l) ls

theorem partitionRegion_length (r : MemRange) (lens : List (BitVec 64)) :
    (partitionRegion r lens).length = lens.length := by
  induction lens generalizing r with
  | nil => rfl
  | cons l ls ih =>
    simp only [partitionRegion, List.length_cons]
    exact congrArg Nat.succ (ih (splitRight r l))

/-- Every sub-region produced by `partitionRegion r lens` is non-wrapping and contained inside `r`. -/
theorem partitionRegion_contained (r : MemRange) (lens : List (BitVec 64))
    (hNW : noWrapNat r) (hSum : sumLens lens ≤ r.2.toNat) :
    ∀ p ∈ partitionRegion r lens, noWrapNat p ∧ (∀ a : BitVec 64, inRange a p → inRange a r) := by
  induction lens generalizing r with
  | nil =>
    intro p hp
    cases hp
  | cons l ls ih =>
    simp only [sumLens] at hSum
    have hMid : l.toNat ≤ r.2.toNat := by omega
    have hSubNW := splitMut_noWrap r l hNW hMid
    have hDisj := splitMut_disjoint r l hNW hMid
    have hRestLen : (splitRight r l).2.toNat = r.2.toNat - l.toNat := by
      simp only [splitRight, BitVec.toNat_sub]
      have hl : l.toNat < 2 ^ 64 := l.isLt
      have hr : r.2.toNat < 2 ^ 64 := r.2.isLt
      omega
    have hSumRest : sumLens ls ≤ (splitRight r l).2.toNat := by omega
    intro p hp
    cases hp with
    | head =>
      exact ⟨hSubNW.1, fun a ha => (hDisj.2 a).mp (Or.inl ha)⟩
    | tail _ htail =>
      rcases ih (splitRight r l) hSubNW.2 hSumRest p htail with ⟨hNWp, hInRest⟩
      exact ⟨hNWp, fun a ha => (hDisj.2 a).mp (Or.inr (hInRest a ha))⟩

/-- `partitionRegion` produces a `List.Pairwise rangesDisjoint` list of sub-regions. -/
theorem partitionRegion_pairwise (r : MemRange) (lens : List (BitVec 64))
    (hNW : noWrapNat r) (hSum : sumLens lens ≤ r.2.toNat) :
    (partitionRegion r lens).Pairwise rangesDisjoint := by
  induction lens generalizing r with
  | nil => exact List.Pairwise.nil
  | cons l ls ih =>
    simp only [sumLens] at hSum
    have hMid : l.toNat ≤ r.2.toNat := by omega
    have hSubNW := splitMut_noWrap r l hNW hMid
    have hDisj := splitMut_disjoint r l hNW hMid
    have hRestLen : (splitRight r l).2.toNat = r.2.toNat - l.toNat := by
      simp only [splitRight, BitVec.toNat_sub]
      have hl : l.toNat < 2 ^ 64 := l.isLt
      have hr : r.2.toNat < 2 ^ 64 := r.2.isLt
      omega
    have hSumRest : sumLens ls ≤ (splitRight r l).2.toNat := by omega
    refine List.Pairwise.cons ?_ (ih (splitRight r l) hSubNW.2 hSumRest)
    intro p hp a haL haP
    have hInRight := (partitionRegion_contained (splitRight r l) ls hSubNW.2 hSumRest p hp).2 a haP
    exact hDisj.1 a haL hInRight

private theorem pairwise_getElem_of_symm {α : Type} {R : α → α → Prop}
    (hSymm : ∀ {x y : α}, R x y → R y x) :
    ∀ {xs : List α}, xs.Pairwise R →
      ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≠ j → R xs[i] xs[j]
  | [], _, _, _, hi, _, _ => by simp at hi
  | x :: rest, hPw, i, j, hi, hj, hne => by
    cases hPw with
    | cons hHead hTail =>
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (hne rfl)
        | succ j' =>
          have hj' : j' < rest.length := by simp at hj; omega
          exact hHead rest[j'] (List.getElem_mem hj')
      | succ i' =>
        cases j with
        | zero =>
          have hi' : i' < rest.length := by simp at hi; omega
          exact hSymm (hHead rest[i'] (List.getElem_mem hi'))
        | succ j' =>
          have hi' : i' < rest.length := by simp at hi; omega
          have hj' : j' < rest.length := by simp at hj; omega
          have hne' : i' ≠ j' := fun h => hne (congrArg Nat.succ h)
          exact pairwise_getElem_of_symm hSymm hTail i' j' hi' hj' hne'

/-- Theorem 1a: N-way partition pairwise byte-disjointness (`i ≠ j → rangesDisjoint r_i r_j`). -/
theorem parSplitPartition_pairwise_disjoint
    (r : MemRange) (lens : List (BitVec 64))
    (hNW : noWrapNat r) (hSum : sumLens lens = r.2.toNat) :
    ∀ (i j : Nat)
      (hi : i < (partitionRegion r lens).length)
      (hj : j < (partitionRegion r lens).length),
      i ≠ j →
      rangesDisjoint ((partitionRegion r lens)[i]) ((partitionRegion r lens)[j]) := by
  have hPw := partitionRegion_pairwise r lens hNW (by omega)
  exact pairwise_getElem_of_symm (fun h => rangesDisjoint_symm h) hPw

/-- Theorem 1b: N-way partition exact coverage (`inRange a r ↔ ∃ r_i ∈ parts, inRange a r_i`). -/
theorem parSplitPartition_exact_cover
    (r : MemRange) (lens : List (BitVec 64))
    (hNW : noWrapNat r) (hSum : sumLens lens = r.2.toNat) :
    ∀ a : BitVec 64, inRange a r ↔ ∃ p ∈ partitionRegion r lens, inRange a p := by
  induction lens generalizing r with
  | nil =>
    intro a
    simp only [sumLens] at hSum
    rw [inRange_iff_nat a r hNW]
    constructor
    · intro ⟨hlo, hhi⟩
      omega
    · intro ⟨p, hp, _⟩
      cases hp
  | cons l ls ih =>
    intro a
    simp only [sumLens] at hSum
    have hMid : l.toNat ≤ r.2.toNat := by omega
    have hSubNW := splitMut_noWrap r l hNW hMid
    have hDisj := splitMut_disjoint r l hNW hMid
    have hRestLen : (splitRight r l).2.toNat = r.2.toNat - l.toNat := by
      simp only [splitRight, BitVec.toNat_sub]
      have hl : l.toNat < 2 ^ 64 := l.isLt
      have hr : r.2.toNat < 2 ^ 64 := r.2.isLt
      omega
    have hSumRest : sumLens ls = (splitRight r l).2.toNat := by omega
    have hIH := ih (splitRight r l) hSubNW.2 hSumRest a
    constructor
    · intro hInR
      rcases (hDisj.2 a).mpr hInR with hL | hRight
      · exact ⟨splitLeft r l, List.Mem.head _, hL⟩
      · rcases hIH.mp hRight with ⟨p, hp, hap⟩
        exact ⟨p, List.Mem.tail _ hp, hap⟩
    · intro ⟨p, hp, hap⟩
      cases hp with
      | head => exact (hDisj.2 a).mp (Or.inl hap)
      | tail _ htail => exact (hDisj.2 a).mp (Or.inr (hIH.mpr ⟨p, htail, hap⟩))

/-! ## 2. Slice-Confined Kernels, Commutativity & Confluence -/

/-- A sequential memory kernel `f : Mem → Mem` is `SliceConfined r` iff:
1. **Write confinement:** it never modifies any byte outside `r`.
2. **Read confinement:** its output bytes inside `r` depend ONLY on input bytes inside `r`. -/
structure SliceConfined (r : MemRange) (f : Mem → Mem) : Prop where
  write_confined : ∀ (m : Mem) (a : BitVec 64), ¬ inRange a r → f m a = m a
  read_confined : ∀ (m1 m2 : Mem),
    (∀ a : BitVec 64, inRange a r → m1 a = m2 a) →
    ∀ a : BitVec 64, inRange a r → f m1 a = f m2 a

/-- Theorem 2a (Crown-Jewel Confluence): Any two `SliceConfined` kernels operating on
byte-disjoint regions commute bit-for-bit (`f_right (f_left m) = f_left (f_right m)`). -/
theorem parSplitMut_commutes
    (left right : MemRange) (f_left f_right : Mem → Mem) (m : Mem)
    (hDisj : rangesDisjoint left right)
    (hConfL : SliceConfined left f_left)
    (hConfR : SliceConfined right f_right) :
    f_right (f_left m) = f_left (f_right m) := by
  funext a
  cases hL : inRangeB a left
  · have hNotL : ¬ inRange a left := by
      intro h
      rw [inRange, hL] at h
      cases h
    cases hR : inRangeB a right
    · have hNotR : ¬ inRange a right := by
        intro h
        rw [inRange, hR] at h
        cases h
      rw [hConfR.write_confined (f_left m) a hNotR,
          hConfL.write_confined m a hNotL,
          hConfL.write_confined (f_right m) a hNotL,
          hConfR.write_confined m a hNotR]
    · have hInR : inRange a right := hR
      rw [hConfL.write_confined (f_right m) a hNotL]
      apply hConfR.read_confined (f_left m) m _ a hInR
      intro x hxR
      exact hConfL.write_confined m x (fun hxL => hDisj x hxL hxR)
  · have hInL : inRange a left := hL
    have hNotR : ¬ inRange a right := fun hInR => hDisj a hInL hInR
    rw [hConfR.write_confined (f_left m) a hNotR]
    symm
    apply hConfL.read_confined (f_right m) m _ a hInL
    intro x hxL
    exact hConfR.write_confined m x (fun hxR => hDisj x hxL hxR)

/-- Theorem 2b: Both execution orders of a two-way `split_mut` fork-join preserve EVERY byte
outside parent region `r`. -/
theorem parSplitMut_preserves_caller_frame
    (r : MemRange) (mid : BitVec 64) (f_left f_right : Mem → Mem) (m : Mem)
    (hNW : noWrapNat r) (hMid : mid.toNat ≤ r.2.toNat)
    (hConfL : SliceConfined (splitLeft r mid) f_left)
    (hConfR : SliceConfined (splitRight r mid) f_right) :
    (∀ a : BitVec 64, ¬ inRange a r → f_right (f_left m) a = m a) ∧
    (∀ a : BitVec 64, ¬ inRange a r → f_left (f_right m) a = m a) := by
  have hDisj := splitMut_disjoint r mid hNW hMid
  constructor
  · intro a hOut
    have hNotL : ¬ inRange a (splitLeft r mid) := fun hL => hOut ((hDisj.2 a).mp (Or.inl hL))
    have hNotR : ¬ inRange a (splitRight r mid) := fun hR => hOut ((hDisj.2 a).mp (Or.inr hR))
    rw [hConfR.write_confined (f_left m) a hNotR, hConfL.write_confined m a hNotL]
  · intro a hOut
    have hNotL : ¬ inRange a (splitLeft r mid) := fun hL => hOut ((hDisj.2 a).mp (Or.inl hL))
    have hNotR : ¬ inRange a (splitRight r mid) := fun hR => hOut ((hDisj.2 a).mp (Or.inr hR))
    rw [hConfL.write_confined (f_right m) a hNotL, hConfR.write_confined m a hNotR]

/-- Frame-condition wrapper linking `parSplitMut_preserves_caller_frame` to `memFramePreserved`. -/
theorem parSplitMut_memFramePreserved
    (r : MemRange) (mid : BitVec 64) (f_left f_right : Mem → Mem) (m : Mem)
    (hNW : noWrapNat r) (hMid : mid.toNat ≤ r.2.toNat)
    (hConfL : SliceConfined (splitLeft r mid) f_left)
    (hConfR : SliceConfined (splitRight r mid) f_right) :
    memFramePreserved m (f_right (f_left m)) [r] := by
  intro a hOutList
  exact (parSplitMut_preserves_caller_frame r mid f_left f_right m hNW hMid hConfL hConfR).1
    a (hOutList r (List.Mem.head _))

/-! ## 3. N-Way Arbitrary Schedule / Permutation Invariance -/

/-- Execute a list of `(range, kernel)` tasks sequentially in the order listed. -/
@[simp] def execSeq : List (MemRange × (Mem → Mem)) → Mem → Mem
  | [], m => m
  | (_, f) :: rest, m => execSeq rest (f m)

/-- Well-formedness of an N-way task list: every task is `SliceConfined` to its own range,
and all task ranges are pairwise byte-disjoint. -/
structure TasksWellFormed (tasks : List (MemRange × (Mem → Mem))) : Prop where
  confined : ∀ t ∈ tasks, SliceConfined t.1 t.2
  disjoint : tasks.Pairwise (fun t1 t2 => rangesDisjoint t1.1 t2.1)

private theorem perm_mem_fwd {α : Type} {l1 l2 : List α} (hP : List.Perm l1 l2) :
    ∀ {x : α}, x ∈ l1 → x ∈ l2 := by
  induction hP with
  | nil => intro _ hx; exact hx
  | cons a _ ih =>
    intro x hx
    cases hx with
    | head => exact List.Mem.head _
    | tail _ htail => exact List.Mem.tail _ (ih htail)
  | swap a b l =>
    intro x hx
    cases hx with
    | head => exact List.Mem.tail _ (List.Mem.head _)
    | tail _ h1 =>
      cases h1 with
      | head => exact List.Mem.head _
      | tail _ h2 => exact List.Mem.tail _ (List.Mem.tail _ h2)
  | trans _ _ ih1 ih2 =>
    intro x hx
    exact ih2 (ih1 hx)

private theorem perm_pairwise_of_symm {α : Type} {R : α → α → Prop}
    (hSymm : ∀ {x y : α}, R x y → R y x)
    {l1 l2 : List α} (hP : List.Perm l1 l2) (hPw : l1.Pairwise R) :
    l2.Pairwise R := by
  induction hP with
  | nil => exact List.Pairwise.nil
  | cons a hTail ih =>
    cases hPw with
    | cons hHead hRest =>
      refine List.Pairwise.cons ?_ (ih hRest)
      intro y hy
      exact hHead y (perm_mem_fwd hTail.symm hy)
  | swap a b l =>
    cases hPw with
    | cons hB hRest =>
      cases hRest with
      | cons hA hL =>
        refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ hL)
        · intro y hy
          cases hy with
          | head => exact hSymm (hB a (List.Mem.head _))
          | tail _ hyl => exact hA y hyl
        · intro y hyl
          exact hB y (List.Mem.tail _ hyl)
  | trans _ _ ih1 ih2 =>
    exact ih2 (ih1 hPw)

private theorem tasksWellFormed_of_perm
    {tasks tasks' : List (MemRange × (Mem → Mem))}
    (hWF : TasksWellFormed tasks) (hP : List.Perm tasks tasks') :
    TasksWellFormed tasks' := by
  refine ⟨?_, ?_⟩
  · intro t ht
    exact hWF.confined t (perm_mem_fwd hP.symm ht)
  · exact perm_pairwise_of_symm (fun h => rangesDisjoint_symm h) hP hWF.disjoint

/-- Theorem 3a (N-Way Schedule & Permutation Invariance):
Executing a well-formed list of pairwise-disjoint `SliceConfined` tasks in ANY permutation
`List.Perm tasks tasks'` produces the EXACT bit-for-bit identical final memory state `Mem`. -/
theorem parSplitMutN_schedule_invariant
    (tasks tasks' : List (MemRange × (Mem → Mem))) (m : Mem)
    (hWF : TasksWellFormed tasks)
    (hPerm : List.Perm tasks tasks') :
    execSeq tasks m = execSeq tasks' m := by
  induction hPerm generalizing m with
  | nil => rfl
  | cons t hP ih =>
    simp only [execSeq]
    apply ih (t.2 m)
    refine ⟨fun x hx => hWF.confined x (List.Mem.tail _ hx), ?_⟩
    cases hWF.disjoint with
    | cons _ hRest => exact hRest
  | swap t1 t2 rest =>
    simp only [execSeq]
    have hConf2 : SliceConfined t2.1 t2.2 := hWF.confined t2 (List.Mem.head _)
    have hConf1 : SliceConfined t1.1 t1.2 := hWF.confined t1 (List.Mem.tail _ (List.Mem.head _))
    have hDisj21 : rangesDisjoint t2.1 t1.1 := by
      cases hWF.disjoint with
      | cons hHead _ => exact hHead t1 (List.Mem.head _)
    have hComm : t1.2 (t2.2 m) = t2.2 (t1.2 m) :=
      parSplitMut_commutes t2.1 t1.1 t2.2 t1.2 m hDisj21 hConf2 hConf1
    rw [hComm]
  | trans h12 h23 ih12 ih23 =>
    have hWF2 := tasksWellFormed_of_perm hWF h12
    exact (ih12 m hWF).trans (ih23 m hWF2)

/-- N-way frame preservation: executing any list of `SliceConfined` tasks contained inside `r`
preserves EVERY byte outside `r`. -/
theorem parSplitMutN_preserves_frame
    (r : MemRange) (tasks : List (MemRange × (Mem → Mem))) (m : Mem)
    (hConf : ∀ t ∈ tasks, SliceConfined t.1 t.2)
    (hIn : ∀ t ∈ tasks, ∀ a : BitVec 64, inRange a t.1 → inRange a r) :
    memFramePreserved m (execSeq tasks m) [r] := by
  induction tasks generalizing m with
  | nil =>
    intro a _
    rfl
  | cons t rest ih =>
    intro a hOutList
    have hOutR : ¬ inRange a r := hOutList r (List.Mem.head _)
    have hNotT : ¬ inRange a t.1 := fun haT => hOutR (hIn t (List.Mem.head _) a haT)
    have hRest := ih (t.2 m)
      (fun x hx => hConf x (List.Mem.tail _ hx))
      (fun x hx => hIn x (List.Mem.tail _ hx))
      a hOutList
    simp only [execSeq]
    rw [hRest, (hConf t (List.Mem.head _)).write_confined m a hNotT]

/-! ## 4. Concrete 4-Way Parallel Byte-Transform Witness -/

/-- Pure slice-confined XOR-mask byte transform over range `r`. -/
@[simp] def xorRangeKernel (r : MemRange) (mask : UInt8) (m : Mem) : Mem :=
  fun a => if inRangeB a r then m a ^^^ mask else m a

theorem xorRangeKernel_sliceConfined (r : MemRange) (mask : UInt8) :
    SliceConfined r (xorRangeKernel r mask) := by
  refine ⟨?_, ?_⟩
  · intro m a hNotIn
    have hFalse : inRangeB a r = false := by
      cases hb : inRangeB a r
      · rfl
      · exact False.elim (hNotIn hb)
    simp only [xorRangeKernel, hFalse, Bool.false_eq_true, ↓reduceIte]
  · intro m1 m2 hEq a hIn
    have hTrue : inRangeB a r = true := hIn
    simp only [xorRangeKernel, hTrue, ↓reduceIte]
    rw [hEq a hIn]

/-- Four disjoint 8-byte chunks covering `[0..32)` (`[0..8), [8..16), [16..24), [24..32)`). -/
def concrete4WayRanges : List MemRange :=
  [(0#64, 8#64), (8#64, 8#64), (16#64, 8#64), (24#64, 8#64)]

/-- Concrete 4-way parallel byte-transform task list over `[0..32)`. -/
def concrete4WayTasks : List (MemRange × (Mem → Mem)) :=
  [ ((0#64, 8#64), xorRangeKernel (0#64, 8#64) 0x11)
  , ((8#64, 8#64), xorRangeKernel (8#64, 8#64) 0x22)
  , ((16#64, 8#64), xorRangeKernel (16#64, 8#64) 0x33)
  , ((24#64, 8#64), xorRangeKernel (24#64, 8#64) 0x44) ]

private theorem concrete4WayRanges_eq_partition :
    partitionRegion (0#64, 32#64) [8#64, 8#64, 8#64, 8#64] = concrete4WayRanges := by
  decide

private theorem concrete4Way_pairwise_ranges :
    concrete4WayRanges.Pairwise rangesDisjoint := by
  rw [← concrete4WayRanges_eq_partition]
  apply partitionRegion_pairwise (0#64, 32#64) [8#64, 8#64, 8#64, 8#64]
  · unfold noWrapNat; decide
  · decide

private theorem concrete4WayTasks_wellFormed : TasksWellFormed concrete4WayTasks := by
  have hPw := concrete4Way_pairwise_ranges
  unfold concrete4WayRanges at hPw
  cases hPw with
  | cons h0 hPw1 =>
    cases hPw1 with
    | cons h1 hPw2 =>
      cases hPw2 with
      | cons h2 hPw3 =>
        have d01 : rangesDisjoint (0#64, 8#64) (8#64, 8#64) := h0 _ (List.Mem.head _)
        have d02 : rangesDisjoint (0#64, 8#64) (16#64, 8#64) := h0 _ (List.Mem.tail _ (List.Mem.head _))
        have d03 : rangesDisjoint (0#64, 8#64) (24#64, 8#64) := h0 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        have d12 : rangesDisjoint (8#64, 8#64) (16#64, 8#64) := h1 _ (List.Mem.head _)
        have d13 : rangesDisjoint (8#64, 8#64) (24#64, 8#64) := h1 _ (List.Mem.tail _ (List.Mem.head _))
        have d23 : rangesDisjoint (16#64, 8#64) (24#64, 8#64) := h2 _ (List.Mem.head _)
        refine ⟨?_, ?_⟩
        · intro t ht
          cases ht with
          | head => exact xorRangeKernel_sliceConfined _ _
          | tail _ ht1 =>
            cases ht1 with
            | head => exact xorRangeKernel_sliceConfined _ _
            | tail _ ht2 =>
              cases ht2 with
              | head => exact xorRangeKernel_sliceConfined _ _
              | tail _ ht3 =>
                cases ht3 with
                | head => exact xorRangeKernel_sliceConfined _ _
                | tail _ ht4 => cases ht4
        · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
            (List.Pairwise.cons (by simp) List.Pairwise.nil)))
          · intro t ht
            cases ht with
            | head => exact d01
            | tail _ ht1 =>
              cases ht1 with
              | head => exact d02
              | tail _ ht2 =>
                cases ht2 with
                | head => exact d03
                | tail _ ht3 => cases ht3
          · intro t ht
            cases ht with
            | head => exact d12
            | tail _ ht1 =>
              cases ht1 with
              | head => exact d13
              | tail _ ht2 => cases ht2
          · intro t ht
            cases ht with
            | head => exact d23
            | tail _ ht1 => cases ht1

/-- Theorem 3b (Concrete 4-Way Witness): All 4! = 24 permutations of the 4 disjoint 8-byte
XOR kernels over `[0..8), [8..16), [16..24), [24..32)` produce the exact bit-for-bit identical
final memory state `Mem`. -/
theorem concrete_4way_par_split_mut_schedule_invariant
    (tasks' : List (MemRange × (Mem → Mem))) (m : Mem)
    (hPerm : List.Perm concrete4WayTasks tasks') :
    execSeq concrete4WayTasks m = execSeq tasks' m :=
  parSplitMutN_schedule_invariant concrete4WayTasks tasks' m concrete4WayTasks_wellFormed hPerm

/-! ## 5. Decidable Partition Validator & Fail-Closed Negative Controls -/

/-- Decidable check that `sub` is non-wrapping and byte-contained inside non-wrapping `parent`. -/
def rangeContainedDec (parent sub : MemRange) : Bool :=
  noWrapDec sub &&
  decide (parent.1.toNat ≤ sub.1.toNat ∧ sub.1.toNat + sub.2.toNat ≤ parent.1.toNat + parent.2.toNat)

/-- Decidable check that `r` is byte-disjoint from every range in `rs`. -/
def disjointFromAllB (r : MemRange) : List MemRange → Bool
  | [] => true
  | x :: xs => rangesDisjointB r x && disjointFromAllB r xs

/-- Decidable pairwise disjointness check over a list of byte ranges. -/
def pairwiseDisjointB : List MemRange → Bool
  | [] => true
  | x :: xs => disjointFromAllB x xs && pairwiseDisjointB xs

/-- Natural-number sum of byte lengths across a list of `MemRange`s. -/
def sumRangeLens : List MemRange → Nat
  | [] => 0
  | r :: rs => r.2.toNat + sumRangeLens rs

/-- Total decidable validator for a disjoint exact-cover partition of `parent`. -/
def checkDisjointPartition (parent : MemRange) (parts : List MemRange) : Bool :=
  noWrapDec parent &&
  !parts.isEmpty &&
  parts.all (rangeContainedDec parent) &&
  pairwiseDisjointB parts &&
  (sumRangeLens parts == parent.2.toNat)

/-- Positive Sanity Control: the concrete 4-way partition of `[0..32)` is accepted. -/
theorem pos_4way_partition_accepted :
    checkDisjointPartition (0#64, 32#64) concrete4WayRanges = true := by
  decide

/-- Negative Control 1: Overlapping sub-regions `[0..8)` and `[4..12)` inside `[0..16)`
(even with matching sum `8 + 8 = 16`!) are statically rejected by `checkDisjointPartition`. -/
theorem neg_overlapping_partition_rejected :
    checkDisjointPartition (0#64, 16#64) [(0#64, 8#64), (4#64, 8#64)] = false := by
  decide

/-- Negative Control 2: Out-of-bounds partition whose chunk lengths sum `> len` (`8 + 12 = 20 > 16`)
is statically rejected by `checkDisjointPartition`. -/
theorem neg_oob_partition_rejected :
    checkDisjointPartition (0#64, 16#64) [(0#64, 8#64), (8#64, 12#64)] = false := by
  decide

/-- Constant-fill kernel confined to range `r` (writes `val` to every byte in `r`). -/
@[simp] def fillRangeKernel (r : MemRange) (val : UInt8) (m : Mem) : Mem :=
  fun a => if inRangeB a r then val else m a

theorem fillRangeKernel_sliceConfined (r : MemRange) (val : UInt8) :
    SliceConfined r (fillRangeKernel r val) := by
  refine ⟨?_, ?_⟩
  · intro m a hNotIn
    have hFalse : inRangeB a r = false := by
      cases hb : inRangeB a r
      · rfl
      · exact False.elim (hNotIn hb)
    simp only [fillRangeKernel, hFalse, Bool.false_eq_true, ↓reduceIte]
  · intro m1 m2 _ a hIn
    have hTrue : inRangeB a r = true := hIn
    simp only [fillRangeKernel, hTrue, ↓reduceIte]

/-- Negative Control 3: Disjointness is load-bearing! Two `SliceConfined` kernels operating on
overlapping ranges `[0..8)` and `[4..12)` DO NOT commute (`f2 (f1 m) ≠ f1 (f2 m)`). -/
theorem neg_overlapping_kernels_not_commutative :
    let r1 : MemRange := (0#64, 8#64)
    let r2 : MemRange := (4#64, 8#64)
    let f1 := fillRangeKernel r1 0xAA
    let f2 := fillRangeKernel r2 0xBB
    let m0 : Mem := fun _ => 0
    SliceConfined r1 f1 ∧ SliceConfined r2 f2 ∧ f2 (f1 m0) ≠ f1 (f2 m0) := by
  refine ⟨fillRangeKernel_sliceConfined _ _, fillRangeKernel_sliceConfined _ _, ?_⟩
  intro hEq
  have hAt4 : fillRangeKernel (4#64, 8#64) 0xBB (fillRangeKernel (0#64, 8#64) 0xAA (fun _ => 0)) 4#64 =
      fillRangeKernel (0#64, 8#64) 0xAA (fillRangeKernel (4#64, 8#64) 0xBB (fun _ => 0)) 4#64 :=
    congrFun hEq 4#64
  have hDiff : (0xBB : UInt8) ≠ 0xAA := by decide
  have hEval : (0xBB : UInt8) = 0xAA := by
    simp [fillRangeKernel, inRangeB] at hAt4
  exact hDiff hEval

end NobleParSplitMutSound
