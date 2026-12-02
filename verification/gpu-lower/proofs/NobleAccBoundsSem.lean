/-
  NobleAccBoundsSem.lean — Unified Region-Branded Ownership & POD-Only Arena/Handle Algebra
                           + Reflective Abstraction-Carrying Code (Farkas LIA + Bit-Op Bridges)

  Pure Lean 4.35 kernel semantics & reflective validators discharging `EntryPre → ProgSafe`:
  1. Region-branded sorted-interval ownership (`RegionId`, `Perm`, `OwnedSpan`) with an
     O(k) single-pass reflective disjointness checker (`checkFootprintDisjoint`),
     `checkFootprintDisjoint_sound`, `split_at_preserves_disjoint`, `join_adjacent_sound`,
     and generic read/write frame preservation over `NobleMemSem.Mem`.
  2. POD-only Arenas & Typed Handles (`PodTy`, `Handle`, `GenHandle`, `BumpArena`, `GenPool`)
     with zero raw pointers stored in memory (`bump_handle_safe`, `gen_pool_get_sound`,
     `gen_pool_stale_safe`, `pod_handle_reduces_to_slice_bounds`).
  3. Pure reflective Farkas-multiplier LIA certificate checker (`LinExpr`, `LinConstraint`,
     `FarkasCert`, `checkFarkasCert`, `checkFarkasCert_sound`) — ZERO `omega` tactics at
     verification time, supporting rational scaling + integer Chvátal-Gomory strengthening.
  4. Fixed trusted table of bit-op bridge lemmas (`and_mask_pow2_lt`, `u16_wrap_diff_bound`,
     `math_extent_implies_noWrap_and_inRange`) bridging mathematical bounds to
     `X86_64CallLinkSem.spanInRanges` and `NobleMemSem.noWrapB`.
  5. Certified abstract interpreter / block-hint checker (`checkAccProg`, `diagnoseAccProg`)
     with structured 3-way AI repair diagnostics (`AccDiag`), flagship theorem
     `checkAccProg_discharges_ProgSafe`, positive worked examples, and 6 fail-closed
     negative controls proved in Lean.

  Axiom footprint: strictly ⊆ `["propext", "Classical.choice", "Quot.sound"]`
  (0 `sorryAx`, 0 `Lean.ofReduceBool` / `bv_decide` native axioms).
-/

import NobleMemSem
import X86_64CallLinkSem

namespace NobleAccBoundsSem

open NobleMemSem
open X86_64CallLinkSem

/-! ============================================================================
    SECTION 1: Region-Branded Sorted Interval Ownership & Frame Preservation
    ============================================================================ -/

/-- Static region provenance brand (`ρ`). Distinct `RegionId`s map to pairwise
disjoint physical address ranges under any valid `RegionLayout`. -/
abbrev RegionId := Nat

/-- Access permission for an owned byte span (`ro` = shared read-only, `rw` = exclusive mutable). -/
inductive Perm where
  | ro
  | rw
  deriving DecidableEq, Repr, BEq

instance : LawfulBEq Perm where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

/-- Region-branded byte span `[base + off, base + off + len)` inside region `region`. -/
structure OwnedSpan where
  region : RegionId
  base   : BitVec 64
  off    : Nat
  len    : Nat
  perm   : Perm
  noWrap : Bool
  deriving DecidableEq, Repr

/-- Exclusive upper offset of an `OwnedSpan` within its region. -/
@[simp] def OwnedSpan.endOff (s : OwnedSpan) : Nat :=
  s.off + s.len

/-- Concrete 64-bit `NobleMemSem.MemRange` corresponding to `s`. -/
@[simp] def OwnedSpan.memRange (s : OwnedSpan) : MemRange :=
  (s.base + BitVec.ofNat 64 s.off, BitVec.ofNat 64 s.len)

/-- Extract the writable (`perm == .rw`) concrete memory ranges from a span list. -/
def rwMemRanges (spans : List OwnedSpan) : List MemRange :=
  (spans.filter (fun s => s.perm == .rw)).map OwnedSpan.memRange

/-- Physical memory layout mapping each `RegionId` to a non-wrapping `MemRange`,
with distinct regions pairwise disjoint in 64-bit address space. -/
structure RegionLayout where
  rangeOf     : RegionId → MemRange
  noWrapAll   : ∀ r : RegionId, (rangeOf r).1.toNat + (rangeOf r).2.toNat ≤ 2 ^ 64
  disjointAll : ∀ r1 r2 : RegionId, r1 ≠ r2 → rangesDisjointB (rangeOf r1) (rangeOf r2) = true

/-- An `OwnedSpan` fits a physical `RegionLayout` when it is marked non-wrapping,
anchored at its region's base address, and lies wholly within the region's byte extent. -/
def spanFitsLayout (L : RegionLayout) (s : OwnedSpan) : Prop :=
  s.noWrap = true ∧
  s.base = (L.rangeOf s.region).1 ∧
  s.off + s.len ≤ (L.rangeOf s.region).2.toNat

/-- Pairwise interval disjointness between two spans: either distinct regions,
or non-overlapping half-open offset intervals `[off, off + len)`. -/
def SpansDisjointPair (s1 s2 : OwnedSpan) : Prop :=
  s1.region ≠ s2.region ∨ s1.off + s1.len ≤ s2.off ∨ s2.off + s2.len ≤ s1.off

/-- Semantic footprint disjointness: every span has `noWrap = true`, and every distinct
pair where at least one span is `rw` is disjoint (distinct region or disjoint offsets). -/
def FootprintDisjoint (spans : List OwnedSpan) : Prop :=
  (∀ s ∈ spans, s.noWrap = true) ∧
  (∀ (i j : Nat) (hi : i < spans.length) (hj : j < spans.length),
    i ≠ j → (spans[i].perm = .rw ∨ spans[j].perm = .rw) →
    SpansDisjointPair spans[i] spans[j])

/-- O(k) single-pass tail loop checking a `(region, off)`-sorted span list.
Tracks both `maxEnd` (largest `off + len` of any earlier span in `curReg`, preventing
a later `rw` span from overlapping an earlier wide `ro` span hidden behind a shorter `ro`)
and `maxRwEnd` (largest `off + len` of any earlier `rw` span in `curReg`). -/
def checkFootprintLoop (curReg : RegionId) (prevOff maxEnd maxRwEnd : Nat) :
    List OwnedSpan → Bool
  | [] => true
  | s :: rest =>
    if !s.noWrap then false
    else if s.region < curReg then false
    else if s.region == curReg then
      if s.off < prevOff then false
      else if s.off < maxRwEnd then false
      else if s.perm == .rw && s.off < maxEnd then false
      else
        let endS := s.off + s.len
        let maxEnd' := max maxEnd endS
        let maxRwEnd' := if s.perm == .rw then max maxRwEnd endS else maxRwEnd
        checkFootprintLoop curReg s.off maxEnd' maxRwEnd' rest
    else
      let endS := s.off + s.len
      let maxRwEnd' := if s.perm == .rw then endS else 0
      checkFootprintLoop s.region s.off endS maxRwEnd' rest

/-- O(k) reflective sorted-interval footprint disjointness checker. -/
def checkFootprintDisjoint : List OwnedSpan → Bool
  | [] => true
  | s :: rest =>
    if !s.noWrap then false
    else
      let endS := s.off + s.len
      let maxRwEnd := if s.perm == .rw then endS else 0
      checkFootprintLoop s.region s.off endS maxRwEnd rest

private theorem checkFootprintLoop_all_props
    (xs : List OwnedSpan) (curReg : RegionId) (prevOff maxEnd maxRwEnd : Nat)
    (h : checkFootprintLoop curReg prevOff maxEnd maxRwEnd xs = true) :
    ∀ s ∈ xs,
      s.noWrap = true ∧
      curReg ≤ s.region ∧
      (s.region = curReg →
        prevOff ≤ s.off ∧ maxRwEnd ≤ s.off ∧ (s.perm = .rw → maxEnd ≤ s.off)) := by
  induction xs generalizing curReg prevOff maxEnd maxRwEnd with
  | nil =>
    intro s hs; cases hs
  | cons a rest ih =>
    simp only [checkFootprintLoop] at h
    have haWrap : a.noWrap = true := by
      cases hnw : a.noWrap
      · simp [hnw] at h
      · rfl
    rw [haWrap] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlt : a.region < curReg
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte] at h
      by_cases heq : a.region = curReg
      · have hbeq : (a.region == curReg) = true := beq_iff_eq.mpr heq
        simp only [hbeq, ↓reduceIte] at h
        by_cases hp : a.off < prevOff
        · simp [hp] at h
        · simp only [hp, ↓reduceIte] at h
          by_cases hrw : a.off < maxRwEnd
          · simp [hrw] at h
          · simp only [hrw, ↓reduceIte] at h
            by_cases hme : (a.perm == .rw && decide (a.off < maxEnd)) = true
            · simp [hme] at h
            · simp only [hme, Bool.false_eq_true, ↓reduceIte] at h
              have hmeProp : a.perm = .rw → maxEnd ≤ a.off := by
                intro hperm
                by_cases hltM : a.off < maxEnd
                · exfalso; apply hme; simp [hperm, hltM]
                · omega
              have ihRest := ih curReg a.off (max maxEnd (a.off + a.len))
                (if a.perm == .rw then max maxRwEnd (a.off + a.len) else maxRwEnd) h
              intro s hs
              rcases List.mem_cons.mp hs with hEqS | hmem
              · subst hEqS
                exact ⟨haWrap, Nat.le_of_eq heq.symm, fun _ => ⟨Nat.le_of_not_lt hp, Nat.le_of_not_lt hrw, hmeProp⟩⟩
              · rcases ihRest s hmem with ⟨sw, sreg, ssame⟩
                refine ⟨sw, sreg, fun hsreg => ?_⟩
                rcases ssame hsreg with ⟨sp1, sp2, sp3⟩
                refine ⟨Nat.le_trans (Nat.le_of_not_lt hp) sp1, ?_, ?_⟩
                · by_cases hap : a.perm = .rw
                  · simp only [hap, beq_self_eq_true, ↓reduceIte] at sp2
                    exact Nat.le_trans (Nat.le_max_left _ _) sp2
                  · simp only [beq_false_of_ne hap, Bool.false_eq_true, ↓reduceIte] at sp2
                    exact sp2
                · intro hsp
                  exact Nat.le_trans (Nat.le_max_left _ _) (sp3 hsp)
      · have hbeq : (a.region == curReg) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        have hgt : curReg < a.region := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        have ihRest := ih a.region a.off (a.off + a.len)
          (if a.perm == .rw then a.off + a.len else 0) h
        intro s hs
        rcases List.mem_cons.mp hs with hEqS | hmem
        · subst hEqS
          exact ⟨haWrap, Nat.le_of_lt hgt, fun hcontra => absurd hcontra heq⟩
        · rcases ihRest s hmem with ⟨sw, sreg, _⟩
          have hsgt : curReg < s.region := Nat.lt_of_lt_of_le hgt sreg
          exact ⟨sw, Nat.le_of_lt hsgt, fun hcontra => absurd hcontra (Nat.ne_of_gt hsgt)⟩

private theorem checkFootprintLoop_lt_disjoint
    (xs : List OwnedSpan) (curReg : RegionId) (prevOff maxEnd maxRwEnd : Nat)
    (h : checkFootprintLoop curReg prevOff maxEnd maxRwEnd xs = true) :
    ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → (xs[i].perm = .rw ∨ xs[j].perm = .rw) →
      SpansDisjointPair xs[i] xs[j] := by
  induction xs generalizing curReg prevOff maxEnd maxRwEnd with
  | nil =>
    intro i j hi; simp at hi
  | cons a rest ih =>
    simp only [checkFootprintLoop] at h
    have haWrap : a.noWrap = true := by
      cases hnw : a.noWrap
      · simp [hnw] at h
      · rfl
    rw [haWrap] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlt : a.region < curReg
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte] at h
      by_cases heq : a.region = curReg
      · have hbeq : (a.region == curReg) = true := beq_iff_eq.mpr heq
        simp only [hbeq, ↓reduceIte] at h
        by_cases hp : a.off < prevOff
        · simp [hp] at h
        · simp only [hp, ↓reduceIte] at h
          by_cases hrw : a.off < maxRwEnd
          · simp [hrw] at h
          · simp only [hrw, ↓reduceIte] at h
            by_cases hme : (a.perm == .rw && decide (a.off < maxEnd)) = true
            · simp [hme] at h
            · simp only [hme, Bool.false_eq_true, ↓reduceIte] at h
              let maxEnd' := max maxEnd (a.off + a.len)
              let maxRwEnd' := if a.perm == .rw then max maxRwEnd (a.off + a.len) else maxRwEnd
              intro i j hi hj hij hperm
              cases i with
              | zero =>
                cases j with
                | zero => omega
                | succ j' =>
                  have hj' : j' < rest.length := by simpa using hj
                  have hmem : rest[j'] ∈ rest := List.getElem_mem hj'
                  have hall := checkFootprintLoop_all_props rest curReg a.off maxEnd' maxRwEnd' h rest[j'] hmem
                  by_cases hreg : a.region = rest[j'].region
                  · right; left
                    have hsame := hall.2.2 (by rw [← hreg, heq])
                    rcases hperm with hap | hjp
                    · simp only [List.getElem_cons_zero] at hap
                      have hle : a.off + a.len ≤ maxRwEnd' := by
                        simp only [maxRwEnd', hap, beq_self_eq_true, ↓reduceIte]
                        exact Nat.le_max_right _ _
                      exact Nat.le_trans hle hsame.2.1
                    · have hle : a.off + a.len ≤ maxEnd' := Nat.le_max_right _ _
                      exact Nat.le_trans hle (hsame.2.2 hjp)
                  · exact Or.inl hreg
              | succ i' =>
                cases j with
                | zero => omega
                | succ j' =>
                  exact ih curReg a.off maxEnd' maxRwEnd' h i' j' (by simpa using hi)
                    (by simpa using hj) (by omega) hperm
      · have hbeq : (a.region == curReg) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        let maxRwEnd' := if a.perm == .rw then a.off + a.len else 0
        intro i j hi hj hij hperm
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            have hj' : j' < rest.length := by simpa using hj
            have hmem : rest[j'] ∈ rest := List.getElem_mem hj'
            have hall := checkFootprintLoop_all_props rest a.region a.off (a.off + a.len) maxRwEnd' h rest[j'] hmem
            by_cases hreg : a.region = rest[j'].region
            · right; left
              have hsame := hall.2.2 hreg.symm
              rcases hperm with hap | hjp
              · simp only [List.getElem_cons_zero] at hap
                have heqR : maxRwEnd' = a.off + a.len := by simp [maxRwEnd', hap]
                have h2 := hsame.2.1; rw [heqR] at h2; exact h2
              · exact hsame.2.2 hjp
            · exact Or.inl hreg
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            exact ih a.region a.off (a.off + a.len) maxRwEnd' h i' j' (by simpa using hi)
              (by simpa using hj) (by omega) hperm

private theorem spansDisjointPair_symm {s1 s2 : OwnedSpan}
    (h : SpansDisjointPair s1 s2) : SpansDisjointPair s2 s1 := by
  rcases h with hne | h1 | h2
  · exact Or.inl hne.symm
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)

/-- Soundness of the O(k) sorted-interval footprint checker:
every span is marked non-wrapping, and every distinct pair involving an `rw` span
is disjoint (either distinct `RegionId`s or non-overlapping offset intervals). -/
theorem checkFootprintDisjoint_sound (spans : List OwnedSpan)
    (h : checkFootprintDisjoint spans = true) :
    FootprintDisjoint spans := by
  cases spans with
  | nil =>
    constructor
    · intro _ hs; cases hs
    · intro _ _ hi; simp at hi
  | cons a rest =>
    simp only [checkFootprintDisjoint] at h
    have haWrap : a.noWrap = true := by
      cases hnw : a.noWrap
      · simp [hnw] at h
      · rfl
    rw [haWrap] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    let maxRwEnd := if a.perm == .rw then a.off + a.len else 0
    have hall := checkFootprintLoop_all_props rest a.region a.off (a.off + a.len) maxRwEnd h
    have hlt := checkFootprintLoop_lt_disjoint rest a.region a.off (a.off + a.len) maxRwEnd h
    refine ⟨?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact haWrap
      · exact (hall s hmem).1
    · intro i j hi hj hne hperm
      have aux : ∀ (p q : Nat) (hp : p < (a :: rest).length) (hq : q < (a :: rest).length),
          p < q → ((a :: rest)[p].perm = .rw ∨ (a :: rest)[q].perm = .rw) →
          SpansDisjointPair (a :: rest)[p] (a :: rest)[q] := by
        intro p q hp hq hpq hpm
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q' =>
            have hq' : q' < rest.length := by simpa using hq
            have hmem : rest[q'] ∈ rest := List.getElem_mem hq'
            have hqProps := hall rest[q'] hmem
            by_cases hreg : a.region = rest[q'].region
            · right; left
              have hsame := hqProps.2.2 hreg.symm
              rcases hpm with hap | hqp
              · simp only [List.getElem_cons_zero] at hap
                have heqR : maxRwEnd = a.off + a.len := by simp [maxRwEnd, hap]
                have h2 := hsame.2.1; rw [heqR] at h2; exact h2
              · exact hsame.2.2 hqp
            · exact Or.inl hreg
        | succ p' =>
          cases q with
          | zero => omega
          | succ q' =>
            exact hlt p' q' (by simpa using hp) (by simpa using hq) (by omega) hpm
      by_cases hij : i < j
      · exact aux i j hi hj hij hperm
      · exact spansDisjointPair_symm (aux j i hj hi (by omega) hperm.symm)

/-! ### Physical Address Non-Wrap & Byte-Level Disjointness -/

private theorem noWrapB_of_sum_le (base len : BitVec 64)
    (h : base.toNat + len.toNat ≤ 2 ^ 64) :
    noWrapB (base, len) = true := by
  unfold noWrapB
  simp only [Bool.or_eq_true, beq_iff_eq, BitVec.ule, decide_eq_true_eq]
  by_cases hz : len = 0#64
  · exact Or.inl hz
  · right
    have hnz : len.toNat ≠ 0 := fun h0 => hz (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hb := base.isLt
    have hl := len.isLt
    have hsub : (len - 1#64).toNat = len.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp; omega
    rw [BitVec.toNat_add, hsub, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem bitvec64_add_ofNat_sub (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 (a + b)) - (base + BitVec.ofNat 64 a) = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bitvec64_add_toNat_of_lt (base : BitVec 64) (off : Nat)
    (hsum : base.toNat + off < 2 ^ 64) :
    (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
  have hoff : off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt hsum]

private theorem bitvec64_ofNat_sub_one (n : Nat) (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n - 1#64).toNat = n - 1 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlt]
  omega

theorem spanFitsLayout_noWrapB (L : RegionLayout) (s : OwnedSpan)
    (h : spanFitsLayout L s) :
    noWrapB s.memRange = true := by
  by_cases hz : s.len = 0
  · simp [OwnedSpan.memRange, noWrapB, hz]
  · rcases h with ⟨_, hbase, hlen⟩
    have hreg := L.noWrapAll s.region
    have hr2 := (L.rangeOf s.region).2.isLt
    have hbaseEq : s.base.toNat = (L.rangeOf s.region).1.toNat := by rw [hbase]
    apply noWrapB_of_sum_le
    rw [bitvec64_add_toNat_of_lt s.base s.off (by omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem rangesDisjointB_same_region (L : RegionLayout) (s1 s2 : OwnedSpan)
    (h1 : spanFitsLayout L s1) (h2 : spanFitsLayout L s2)
    (hreg : s1.region = s2.region)
    (hoff : s1.off + s1.len ≤ s2.off ∨ s2.off + s2.len ≤ s1.off) :
    rangesDisjointB s1.memRange s2.memRange = true := by
  rcases h1 with ⟨_, hb1, hl1⟩
  rcases h2 with ⟨_, hb2, hl2⟩
  have hregW := L.noWrapAll s1.region
  have hr2 := (L.rangeOf s1.region).2.isLt
  have hb12 : s1.base = s2.base := by rw [hb1, hb2, hreg]
  rw [hreg] at hl1 hregW hr2
  unfold rangesDisjointB
  simp only [OwnedSpan.memRange, Bool.or_eq_true, beq_iff_eq, BitVec.ult]
  by_cases hz1 : s1.len = 0
  · left; left; left; simp [hz1]
  · by_cases hz2 : s2.len = 0
    · left; left; right; simp [hz2]
    · have hbEq : s1.base.toNat = (L.rangeOf s2.region).1.toNat := by rw [hb12, hb2]
      have hb2Eq : s2.base.toNat = (L.rangeOf s2.region).1.toNat := by rw [hb2]
      have ha1 : (s1.base + BitVec.ofNat 64 s1.off).toNat = s1.base.toNat + s1.off :=
        bitvec64_add_toNat_of_lt s1.base s1.off (by omega)
      have ha2 : (s2.base + BitVec.ofNat 64 s2.off).toNat = s2.base.toNat + s2.off :=
        bitvec64_add_toNat_of_lt s2.base s2.off (by omega)
      have hlen1m : (BitVec.ofNat 64 s1.len - 1#64).toNat = s1.len - 1 :=
        bitvec64_ofNat_sub_one s1.len (by omega) (by omega)
      have hlen2m : (BitVec.ofNat 64 s2.len - 1#64).toNat = s2.len - 1 :=
        bitvec64_ofNat_sub_one s2.len (by omega) (by omega)
      have hend1 : (s1.base + BitVec.ofNat 64 s1.off + (BitVec.ofNat 64 s1.len - 1#64)).toNat =
          s1.base.toNat + s1.off + s1.len - 1 := by
        rw [BitVec.toNat_add, ha1, hlen1m, Nat.mod_eq_of_lt (by omega)]; omega
      have hend2 : (s2.base + BitVec.ofNat 64 s2.off + (BitVec.ofNat 64 s2.len - 1#64)).toNat =
          s2.base.toNat + s2.off + s2.len - 1 := by
        rw [BitVec.toNat_add, ha2, hlen2m, Nat.mod_eq_of_lt (by omega)]; omega
      rcases hoff with h12 | h21
      · left; right
        apply decide_eq_true
        have hlt : s1.base.toNat + s1.off + s1.len - 1 < s2.base.toNat + s2.off := by omega
        exact hend1.symm ▸ ha2.symm ▸ hlt
      · right
        apply decide_eq_true
        have hlt : s2.base.toNat + s2.off + s2.len - 1 < s1.base.toNat + s1.off := by omega
        exact hend2.symm ▸ ha1.symm ▸ hlt

private theorem rangesDisjointB_diff_region (L : RegionLayout) (s1 s2 : OwnedSpan)
    (h1 : spanFitsLayout L s1) (h2 : spanFitsLayout L s2)
    (hne : s1.region ≠ s2.region) :
    rangesDisjointB s1.memRange s2.memRange = true := by
  have hdisj := L.disjointAll s1.region s2.region hne
  rcases h1 with ⟨_, hb1, hl1⟩
  rcases h2 with ⟨_, hb2, hl2⟩
  have hw1 := L.noWrapAll s1.region
  have hw2 := L.noWrapAll s2.region
  have hr12 := (L.rangeOf s1.region).2.isLt
  have hr22 := (L.rangeOf s2.region).2.isLt
  unfold rangesDisjointB at hdisj ⊢
  simp only [OwnedSpan.memRange, Bool.or_eq_true, beq_iff_eq, BitVec.ult, decide_eq_true_eq] at hdisj ⊢
  by_cases hz1 : s1.len = 0
  · left; left; left; simp [hz1]
  · by_cases hz2 : s2.len = 0
    · left; left; right; simp [hz2]
    · have hr1nz : (L.rangeOf s1.region).2 ≠ 0#64 := fun he => by
        have : (L.rangeOf s1.region).2.toNat = 0 := by rw [he]; rfl
        omega
      have hr2nz : (L.rangeOf s2.region).2 ≠ 0#64 := fun he => by
        have : (L.rangeOf s2.region).2.toNat = 0 := by rw [he]; rfl
        omega
      have ha1 : (s1.base + BitVec.ofNat 64 s1.off).toNat = (L.rangeOf s1.region).1.toNat + s1.off := by
        rw [hb1]; exact bitvec64_add_toNat_of_lt _ _ (by omega)
      have ha2 : (s2.base + BitVec.ofNat 64 s2.off).toNat = (L.rangeOf s2.region).1.toNat + s2.off := by
        rw [hb2]; exact bitvec64_add_toNat_of_lt _ _ (by omega)
      have hlen1m : (BitVec.ofNat 64 s1.len - 1#64).toNat = s1.len - 1 :=
        bitvec64_ofNat_sub_one s1.len (by omega) (by omega)
      have hlen2m : (BitVec.ofNat 64 s2.len - 1#64).toNat = s2.len - 1 :=
        bitvec64_ofNat_sub_one s2.len (by omega) (by omega)
      have hend1 : (s1.base + BitVec.ofNat 64 s1.off + (BitVec.ofNat 64 s1.len - 1#64)).toNat =
          (L.rangeOf s1.region).1.toNat + s1.off + s1.len - 1 := by
        rw [BitVec.toNat_add, ha1, hlen1m, Nat.mod_eq_of_lt (by omega)]; omega
      have hend2 : (s2.base + BitVec.ofNat 64 s2.off + (BitVec.ofNat 64 s2.len - 1#64)).toNat =
          (L.rangeOf s2.region).1.toNat + s2.off + s2.len - 1 := by
        rw [BitVec.toNat_add, ha2, hlen2m, Nat.mod_eq_of_lt (by omega)]; omega
      have hrend1 : ((L.rangeOf s1.region).1 + ((L.rangeOf s1.region).2 - 1#64)).toNat =
          (L.rangeOf s1.region).1.toNat + (L.rangeOf s1.region).2.toNat - 1 := by
        have hsub : ((L.rangeOf s1.region).2 - 1#64).toNat = (L.rangeOf s1.region).2.toNat - 1 := by
          rw [BitVec.toNat_sub]; simp; omega
        rw [BitVec.toNat_add, hsub, Nat.mod_eq_of_lt (by omega)]; omega
      have hrend2 : ((L.rangeOf s2.region).1 + ((L.rangeOf s2.region).2 - 1#64)).toNat =
          (L.rangeOf s2.region).1.toNat + (L.rangeOf s2.region).2.toNat - 1 := by
        have hsub : ((L.rangeOf s2.region).2 - 1#64).toNat = (L.rangeOf s2.region).2.toNat - 1 := by
          rw [BitVec.toNat_sub]; simp; omega
        rw [BitVec.toNat_add, hsub, Nat.mod_eq_of_lt (by omega)]; omega
      rcases hdisj with ((he | he) | h12) | h21
      · exact absurd he hr1nz
      · exact absurd he hr2nz
      · left; right
        apply decide_eq_true
        have h12' : (L.rangeOf s1.region).1.toNat + (L.rangeOf s1.region).2.toNat - 1 < (L.rangeOf s2.region).1.toNat :=
          hrend1 ▸ h12
        have hlt : (L.rangeOf s1.region).1.toNat + s1.off + s1.len - 1 < (L.rangeOf s2.region).1.toNat + s2.off := by omega
        exact hend1.symm ▸ ha2.symm ▸ hlt
      · right
        apply decide_eq_true
        have h21' : (L.rangeOf s2.region).1.toNat + (L.rangeOf s2.region).2.toNat - 1 < (L.rangeOf s1.region).1.toNat :=
          hrend2 ▸ h21
        have hlt : (L.rangeOf s2.region).1.toNat + s2.off + s2.len - 1 < (L.rangeOf s1.region).1.toNat + s1.off := by omega
        exact hend2.symm ▸ ha1.symm ▸ hlt

/-- Any two layout-fitting spans satisfying `SpansDisjointPair` are byte-disjoint in 64-bit
address space (`NobleMemSem.rangesDisjointB = true`). -/
theorem spansDisjointPair_to_rangesDisjointB (L : RegionLayout) (s1 s2 : OwnedSpan)
    (h1 : spanFitsLayout L s1) (h2 : spanFitsLayout L s2)
    (hdisj : SpansDisjointPair s1 s2) :
    rangesDisjointB s1.memRange s2.memRange = true := by
  by_cases hreg : s1.region = s2.region
  · rcases hdisj with hne | h12 | h21
    · exact absurd hreg hne
    · exact rangesDisjointB_same_region L s1 s2 h1 h2 hreg (Or.inl h12)
    · exact rangesDisjointB_same_region L s1 s2 h1 h2 hreg (Or.inr h21)
  · exact rangesDisjointB_diff_region L s1 s2 h1 h2 hreg

/-! ### `split_at` and `join_adjacent` Algebra -/

/-- Split an `OwnedSpan` at offset `mid` into two adjacent non-overlapping sub-spans. -/
def OwnedSpan.splitAt (s : OwnedSpan) (mid : Nat) : OwnedSpan × OwnedSpan :=
  ({ s with len := mid }, { s with off := s.off + mid, len := s.len - mid })

/-- Splitting a span at `mid ≤ s.len` yields two disjoint sub-spans that pass `checkFootprintDisjoint`. -/
theorem split_at_disjoint (s : OwnedSpan) (mid : Nat) (hwrap : s.noWrap = true) :
    let (l, r) := s.splitAt mid
    SpansDisjointPair l r ∧ checkFootprintDisjoint [l, r] = true := by
  dsimp only [OwnedSpan.splitAt]
  refine ⟨Or.inr (Or.inl (by dsimp only; omega)), ?_⟩
  simp only [checkFootprintDisjoint, checkFootprintLoop, hwrap, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Nat.lt_irrefl, beq_self_eq_true]
  cases s.perm <;> simp

/-- Replacing span `spans[k]` with its split halves `[left, right]` preserves `FootprintDisjoint`. -/
theorem split_at_preserves_disjoint (spans : List OwnedSpan) (k mid : Nat)
    (hk : k < spans.length) (hmid : mid ≤ spans[k].len)
    (hdisj : FootprintDisjoint spans) :
    let (left, right) := spans[k].splitAt mid
    FootprintDisjoint (spans.take k ++ [left, right] ++ spans.drop (k + 1)) := by
  dsimp only [OwnedSpan.splitAt]
  let s := spans[k]
  let left : OwnedSpan := { s with len := mid }
  let right : OwnedSpan := { s with off := s.off + mid, len := s.len - mid }
  let spans' := spans.take k ++ [left, right] ++ spans.drop (k + 1)
  have hsWrap : s.noWrap = true := hdisj.1 s (List.getElem_mem hk)
  have hsMid : mid ≤ s.len := hmid
  have htakeLen : (spans.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  have hsubLeft : ∀ other, SpansDisjointPair s other → SpansDisjointPair left other := by
    intro other ho
    rcases ho with hreg | h1 | h2
    · exact Or.inl hreg
    · exact Or.inr (Or.inl (by dsimp only [left]; omega))
    · exact Or.inr (Or.inr (by dsimp only [left]; omega))
  have hsubRight : ∀ other, SpansDisjointPair s other → SpansDisjointPair right other := by
    intro other ho
    rcases ho with hreg | h1 | h2
    · exact Or.inl hreg
    · exact Or.inr (Or.inl (by dsimp only [right]; omega))
    · exact Or.inr (Or.inr (by dsimp only [right]; omega))
  have hget : ∀ (idx : Nat) (hidx : idx < spans'.length),
      (idx < k ∧ ∃ h0 : idx < spans.length, spans'[idx] = spans[idx]) ∨
      (idx = k ∧ spans'[idx] = left) ∨
      (idx = k + 1 ∧ spans'[idx] = right) ∨
      (k + 1 < idx ∧ ∃ h0 : idx - 1 < spans.length, spans'[idx] = spans[idx - 1]) := by
    intro idx hidx
    have hEq : spans' = spans.take k ++ ([left, right] ++ spans.drop (k + 1)) := by
      simp [spans', List.append_assoc]
    by_cases h1 : idx < k
    · left
      refine ⟨h1, by omega, ?_⟩
      simp only [hEq, List.getElem_append_left (by omega : idx < (spans.take k).length),
        List.getElem_take]
    · by_cases h2 : idx = k
      · right; left
        refine ⟨h2, ?_⟩
        simp only [h2, hEq, List.getElem_append_right (by omega : (spans.take k).length ≤ k),
          htakeLen, Nat.sub_self, List.cons_append, List.getElem_cons_zero]
      · by_cases h3 : idx = k + 1
        · right; right; left
          refine ⟨h3, ?_⟩
          have hsub1 : k + 1 - k = 1 := by omega
          simp only [h3, hEq, List.getElem_append_right (by omega : (spans.take k).length ≤ k + 1),
            htakeLen, hsub1, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero]
        · right; right; right
          have hlen' : spans'.length = spans.length + 1 := by
            simp [spans', List.length_append, List.length_take, List.length_drop]
            omega
          refine ⟨by omega, by omega, ?_⟩
          have hge : (spans.take k ++ [left, right]).length ≤ idx := by
            simp [List.length_append, htakeLen]; omega
          simp only [spans', List.getElem_append_right hge, List.getElem_drop]
          have hidxEq : k + 1 + (idx - (spans.take k ++ [left, right]).length) = idx - 1 := by
            simp [List.length_append, htakeLen]; omega
          congr 1
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
    rcases hget idx hidx with ⟨_, h0, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, h0, he⟩
    · rw [he]; exact hdisj.1 _ (List.getElem_mem h0)
    · rw [he]; exact hsWrap
    · rw [he]; exact hsWrap
    · rw [he]; exact hdisj.1 _ (List.getElem_mem h0)
  · intro i j hi hj hne hperm
    rcases hget i hi with ⟨hi1, hi0, hei⟩ | ⟨hi1, hei⟩ | ⟨hi1, hei⟩ | ⟨hi1, hi0, hei⟩ <;>
    rcases hget j hj with ⟨hj1, hj0, hej⟩ | ⟨hj1, hej⟩ | ⟨hj1, hej⟩ | ⟨hj1, hj0, hej⟩ <;>
    rw [hei, hej] at hperm ⊢
    · exact hdisj.2 i j hi0 hj0 hne hperm
    · exact spansDisjointPair_symm (hsubLeft spans[i] (hdisj.2 k i hk hi0 (by omega) hperm.symm))
    · exact spansDisjointPair_symm (hsubRight spans[i] (hdisj.2 k i hk hi0 (by omega) hperm.symm))
    · exact hdisj.2 i (j - 1) hi0 hj0 (by omega) hperm
    · exact hsubLeft spans[j] (hdisj.2 k j hk hj0 (by omega) hperm)
    · omega
    · exact Or.inr (Or.inl (by dsimp only [left, right]; omega))
    · exact hsubLeft spans[j - 1] (hdisj.2 k (j - 1) hk hj0 (by omega) hperm)
    · exact hsubRight spans[j] (hdisj.2 k j hk hj0 (by omega) hperm)
    · exact Or.inr (Or.inr (by dsimp only [left, right]; omega))
    · omega
    · exact hsubRight spans[j - 1] (hdisj.2 k (j - 1) hk hj0 (by omega) hperm)
    · exact hdisj.2 (i - 1) j hi0 hj0 (by omega) hperm
    · exact spansDisjointPair_symm (hsubLeft spans[i - 1] (hdisj.2 k (i - 1) hk hi0 (by omega) hperm.symm))
    · exact spansDisjointPair_symm (hsubRight spans[i - 1] (hdisj.2 k (i - 1) hk hi0 (by omega) hperm.symm))
    · exact hdisj.2 (i - 1) (j - 1) hi0 hj0 (by omega) hperm

/-- Join two adjacent compatible `OwnedSpan`s back into a single contiguous span. -/
def OwnedSpan.joinAdjacent (s1 s2 : OwnedSpan) : Option OwnedSpan :=
  if s1.region == s2.region && s1.base == s2.base && s1.perm == s2.perm &&
     s1.noWrap && s2.noWrap && s1.off + s1.len == s2.off then
    some { s1 with len := s1.len + s2.len }
  else
    none

/-- Soundness of `joinAdjacent`: exact interval union coverage, layout containment,
and disjointness preservation against any third span. -/
theorem join_adjacent_sound (L : RegionLayout) (s1 s2 s : OwnedSpan)
    (hjoin : OwnedSpan.joinAdjacent s1 s2 = some s) :
    s.region = s1.region ∧
    s.base = s1.base ∧
    s.perm = s1.perm ∧
    s.noWrap = true ∧
    (∀ x : Nat, (s.off ≤ x ∧ x < s.off + s.len) ↔
      ((s1.off ≤ x ∧ x < s1.off + s1.len) ∨ (s2.off ≤ x ∧ x < s2.off + s2.len))) ∧
    (spanFitsLayout L s1 → spanFitsLayout L s2 → spanFitsLayout L s) ∧
    (∀ other, 0 < other.len → SpansDisjointPair s1 other → SpansDisjointPair s2 other → SpansDisjointPair s other) := by
  unfold OwnedSpan.joinAdjacent at hjoin
  split at hjoin
  · rename_i hcond
    injection hjoin with hs
    subst hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hreg, hbase⟩, hperm⟩, hw1⟩, hw2⟩, hadj⟩
    refine ⟨rfl, rfl, rfl, hw1, ?_, ?_, ?_⟩
    · intro x; dsimp only; constructor <;> intro hx <;> omega
    · intro hf1 hf2
      rcases hf1 with ⟨_, hb1, _⟩
      rcases hf2 with ⟨_, _, hl2⟩
      rw [← hreg] at hl2
      exact ⟨hw1, hb1, by dsimp only; omega⟩
    · intro other hpos ho1 ho2
      rcases ho1 with hr1 | h1l | h1r
      · exact Or.inl hr1
      · rcases ho2 with hr2 | h2l | h2r
        · rw [← hreg] at hr2; exact Or.inl hr2
        · exact Or.inr (Or.inl (by dsimp only; omega))
        · exact Or.inr (Or.inr (by dsimp only; omega))
      · exact Or.inr (Or.inr (by dsimp only; omega))
  · cases hjoin

/-! ### Width-Parameterized Memory Read / Write & Generic Frame Preservation -/

/-- Read `width ∈ {1, 2, 4, 8}` little-endian bytes from `NobleMemSem.Mem` as `Nat`. -/
def readWidth (m : Mem) (addr : BitVec 64) : Nat → Nat
  | 1 => (readU8Zext64 m addr).toNat
  | 2 => (readU16 m addr).toNat
  | 4 => (readU32 m addr).toNat
  | 8 => (readU64 m addr).toNat
  | _ => 0

/-- Write `width ∈ {1, 2, 4, 8}` little-endian bytes into `NobleMemSem.Mem`. -/
def writeWidth (m : Mem) (addr : BitVec 64) (width : Nat) (val : Nat) : Mem :=
  match width with
  | 1 => writeU8Bv m addr (BitVec.ofNat 8 val)
  | 2 => writeU16 m addr (BitVec.ofNat 16 val)
  | 4 => writeU32 m addr (BitVec.ofNat 32 val)
  | 8 => writeU64 m addr (BitVec.ofNat 64 val)
  | _ => m

/-- Supported load/store byte width predicate (`1, 2, 4, 8`). -/
def isValidWidth (w : Nat) : Bool :=
  w == 1 || w == 2 || w == 4 || w == 8

private theorem span_subspan_inRangeSpanB (L : RegionLayout) (s : OwnedSpan)
    (hfit : spanFitsLayout L s) (off w : Nat) (hbound : off + w ≤ s.len) :
    inRangeSpanB (s.base + BitVec.ofNat 64 (s.off + off)) w s.memRange = true := by
  rcases hfit with ⟨_, hbase, hlen⟩
  have hr2 := (L.rangeOf s.region).2.isLt
  have hwLt : w < 2 ^ 64 := by omega
  have hlLt : s.len < 2 ^ 64 := by omega
  have hoLt : off < 2 ^ 64 := by omega
  unfold inRangeSpanB
  simp only [OwnedSpan.memRange, Bool.and_eq_true, BitVec.ule]
  have hdiff : (s.base + BitVec.ofNat 64 (s.off + off) - (s.base + BitVec.ofNat 64 s.off)).toNat = off := by
    rw [bitvec64_add_ofNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoLt]
  have hsub : (BitVec.ofNat 64 s.len - BitVec.ofNat 64 w).toNat = s.len - w := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hwLt, Nat.mod_eq_of_lt hlLt]
    omega
  have hwNat : (BitVec.ofNat 64 w).toNat = w := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwLt]
  have hlNat : (BitVec.ofNat 64 s.len).toNat = s.len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlLt]
  refine ⟨decide_eq_true ?_, decide_eq_true ?_⟩
  · have hle : w ≤ s.len := by omega
    exact hwNat.symm ▸ hlNat.symm ▸ hle
  · have hle : off ≤ s.len - w := by omega
    exact hdiff.symm ▸ hsub.symm ▸ hle

private theorem inAnyRangeSpanB_of_mem {addr : BitVec 64} {w : Nat} {r : MemRange}
    {ranges : List MemRange} (hmem : r ∈ ranges) (h : inRangeSpanB addr w r = true) :
    inAnyRangeSpanB addr w ranges = true := by
  induction ranges with
  | nil => cases hmem
  | cons a rs ih =>
    simp only [inAnyRangeSpanB, Bool.or_eq_true]
    rcases List.mem_cons.mp hmem with rfl | ht
    · exact Or.inl h
    · exact Or.inr (ih ht)

private theorem mem_rwMemRanges_of_mem {s : OwnedSpan} {spans : List OwnedSpan}
    (hmem : s ∈ spans) (hperm : s.perm = .rw) :
    s.memRange ∈ rwMemRanges spans := by
  unfold rwMemRanges
  apply List.mem_map.mpr
  refine ⟨s, List.mem_filter.mpr ⟨hmem, by simp [hperm]⟩, rfl⟩

/-- Generic write frame preservation: any in-bounds `writeWidth` into a `.rw` span `s ∈ spans`
preserves `NobleMemSem.memFramePreserved` over `rwMemRanges spans`. -/
theorem span_writeWidth_preserves_frame (L : RegionLayout) (spans : List OwnedSpan)
    (s : OwnedSpan) (hmem : s ∈ spans) (hfit : spanFitsLayout L s) (hperm : s.perm = .rw)
    (off w val : Nat) (hbound : off + w ≤ s.len) (m0 m1 : Mem)
    (hframe : memFramePreserved m0 m1 (rwMemRanges spans)) :
    memFramePreserved m0 (writeWidth m1 (s.base + BitVec.ofNat 64 (s.off + off)) w val) (rwMemRanges spans) := by
  have hspan := span_subspan_inRangeSpanB L s hfit off w hbound
  have hany := inAnyRangeSpanB_of_mem (mem_rwMemRanges_of_mem hmem hperm) hspan
  unfold writeWidth
  match w with
  | 1 => exact writeU8Bv_preserves_frame hframe hany
  | 2 => exact writeU16_preserves_frame hframe hany
  | 4 => exact writeU32_preserves_frame hframe hany
  | 8 => exact writeU64_preserves_frame hframe hany
  | 0 => exact hframe
  | 3 => exact hframe
  | 5 => exact hframe
  | 6 => exact hframe
  | 7 => exact hframe
  | _ + 9 => exact hframe

/-- Generic disjoint-span read preservation: if `checkFootprintDisjoint spans = true` and memory
updates respect `rwMemRanges spans`, then every byte inside any `.ro` span is byte-for-byte
unchanged (`m1 addr = m0 addr`). -/
theorem disjoint_span_read_preserved (L : RegionLayout) (spans : List OwnedSpan)
    (hchk : checkFootprintDisjoint spans = true)
    (hfits : ∀ s ∈ spans, spanFitsLayout L s)
    (m0 m1 : Mem) (hframe : memFramePreserved m0 m1 (rwMemRanges spans))
    (ir : Nat) (hir : ir < spans.length) (hro : spans[ir].perm = .ro)
    (addr : BitVec 64) (hin : inRange addr spans[ir].memRange) :
    m1 addr = m0 addr := by
  have hfp := checkFootprintDisjoint_sound spans hchk
  apply hframe addr
  intro r hrMem hrIn
  unfold rwMemRanges at hrMem
  rcases List.mem_map.mp hrMem with ⟨w, hwFilt, rfl⟩
  rcases List.mem_filter.mp hwFilt with ⟨hwMem, hwPermB⟩
  have hwPerm : w.perm = .rw := by simpa using hwPermB
  rcases List.mem_iff_getElem.mp hwMem with ⟨iw, hiw, rfl⟩
  have hne : ir ≠ iw := by
    intro heq; subst heq; rw [hro] at hwPerm; cases hwPerm
  have hdp := hfp.2 ir iw hir hiw hne (Or.inr hwPerm)
  have hdisjB := spansDisjointPair_to_rangesDisjointB L spans[ir] spans[iw]
    (hfits _ (List.getElem_mem hir)) (hfits _ (List.getElem_mem hiw)) hdp
  have hnw1 := spanFitsLayout_noWrapB L spans[ir] (hfits _ (List.getElem_mem hir))
  have hnw2 := spanFitsLayout_noWrapB L spans[iw] (hfits _ (List.getElem_mem hiw))
  exact rangesDisjointB_sound spans[ir].memRange spans[iw].memRange addr hnw1 hnw2 hdisjB hin hrIn

/-! ============================================================================
    SECTION 2: POD-Only Arenas & Typed Handles (`Handle<T, ρ>`)
    ============================================================================ -/

/-- Plain-Old-Data element types: ZERO raw pointer constructors by construction. -/
inductive PodTy where
  | u8
  | u16
  | u32
  | u64
  | bytes (stride : Nat)
  deriving DecidableEq, Repr

/-- Byte stride of a POD element type. -/
@[simp] def PodTy.sizeBytes : PodTy → Nat
  | .u8      => 1
  | .u16     => 2
  | .u32     => 4
  | .u64     => 8
  | .bytes n => n

/-- Region-branded typed index handle `Handle<T, ρ>` for a bump arena (plain `Nat`, zero pointers). -/
structure Handle (ty : PodTy) (reg : RegionId) where
  idx : Nat
  deriving DecidableEq, Repr

/-- Region-branded generational handle `GenHandle<T, ρ>` for a generational pool (zero pointers). -/
structure GenHandle (ty : PodTy) (reg : RegionId) where
  idx : Nat
  gen : Nat
  deriving DecidableEq, Repr

/-- Append-only POD bump arena backed by an `OwnedSpan` in region `reg`. -/
structure BumpArena (ty : PodTy) (reg : RegionId) where
  span : OwnedSpan
  len  : Nat
  cap  : Nat
  deriving DecidableEq, Repr

/-- Well-formedness invariant of a `BumpArena`: backing span fits layout, positive POD stride,
`len ≤ cap`, and `cap * stride ≤ span.len`. -/
def BumpArena.wf (L : RegionLayout) (a : BumpArena ty reg) : Prop :=
  a.span.region = reg ∧
  spanFitsLayout L a.span ∧
  0 < ty.sizeBytes ∧
  a.len ≤ a.cap ∧
  a.cap * ty.sizeBytes ≤ a.span.len

/-- Element address of a bump-arena handle (zero runtime bounds check once `h.idx < a.len`). -/
@[simp] def BumpArena.elemAddr (a : BumpArena ty reg) (h : Handle ty reg) : BitVec 64 :=
  a.span.base + BitVec.ofNat 64 (a.span.off + h.idx * ty.sizeBytes)

/-- Owned sub-span corresponding to a bump-arena element handle. -/
@[simp] def BumpArena.elemSpan (a : BumpArena ty reg) (h : Handle ty reg) : OwnedSpan :=
  { a.span with off := a.span.off + h.idx * ty.sizeBytes, len := ty.sizeBytes }

/-- Append-only allocation from a `BumpArena`. -/
def BumpArena.alloc (a : BumpArena ty reg) : Option (BumpArena ty reg × Handle ty reg) :=
  if a.len < a.cap then some ({ a with len := a.len + 1 }, ⟨a.len⟩) else none

private theorem mul_succ_le_of_lt {i cap stride : Nat} (hi : i < cap) :
    i * stride + stride ≤ cap * stride := by
  have h1 : (i + 1) * stride ≤ cap * stride := Nat.mul_le_mul_right stride hi
  rw [Nat.add_mul, Nat.one_mul] at h1
  exact h1

private theorem elem_span_inRanges (L : RegionLayout) (sp : OwnedSpan)
    (hfit : spanFitsLayout L sp) (off w : Nat) (hw : 0 < w) (hbound : off + w ≤ sp.len) :
    noWrapB (sp.base + BitVec.ofNat 64 (sp.off + off), BitVec.ofNat 64 w) = true ∧
    inRangeSpanB (sp.base + BitVec.ofNat 64 (sp.off + off)) w sp.memRange = true ∧
    spanInRanges (sp.base + BitVec.ofNat 64 (sp.off + off)) (BitVec.ofNat 64 w) [sp.memRange] := by
  have hsub := span_subspan_inRangeSpanB L sp hfit off w hbound
  rcases hfit with ⟨_, hbase, hlen⟩
  have hregW := L.noWrapAll sp.region
  have hr2 := (L.rangeOf sp.region).2.isLt
  have hbEq : sp.base.toNat = (L.rangeOf sp.region).1.toNat := by rw [hbase]
  have hnw : noWrapB (sp.base + BitVec.ofNat 64 (sp.off + off), BitVec.ofNat 64 w) = true := by
    apply noWrapB_of_sum_le
    rw [bitvec64_add_toNat_of_lt sp.base (sp.off + off) (by omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsr : spanInRanges (sp.base + BitVec.ofNat 64 (sp.off + off)) (BitVec.ofNat 64 w) [sp.memRange] := by
    refine ⟨hnw, Or.inr ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [inAnyRangeSpanB, Bool.or_false]
    exact hsub
  exact ⟨hnw, hsub, hsr⟩

/-- Bump-arena handle safety: once the witness `h.idx < a.len` holds, zero runtime check is
needed — the element offset is in-bounds, non-wrapping, and inside `a.span.memRange`. -/
theorem bump_handle_safe (L : RegionLayout) (a : BumpArena ty reg) (h : Handle ty reg)
    (hwf : a.wf L) (hvalid : h.idx < a.len) :
    h.idx * ty.sizeBytes + ty.sizeBytes ≤ a.span.len ∧
    noWrapB (a.elemAddr h, BitVec.ofNat 64 ty.sizeBytes) = true ∧
    inRangeSpanB (a.elemAddr h) ty.sizeBytes a.span.memRange = true ∧
    spanInRanges (a.elemAddr h) (BitVec.ofNat 64 ty.sizeBytes) [a.span.memRange] := by
  rcases hwf with ⟨_, hfit, hpos, hle, hcap⟩
  have hbound : h.idx * ty.sizeBytes + ty.sizeBytes ≤ a.span.len :=
    Nat.le_trans (mul_succ_le_of_lt (Nat.lt_of_lt_of_le hvalid hle)) hcap
  exact ⟨hbound, elem_span_inRanges L a.span hfit (h.idx * ty.sizeBytes) ty.sizeBytes hpos hbound⟩

/-- Append-only allocation preserves `BumpArena.wf`, validates the new handle, and never
invalidates any previously issued handle. -/
theorem bump_alloc_sound (L : RegionLayout) (a a' : BumpArena ty reg) (hNew : Handle ty reg)
    (hwf : a.wf L) (halloc : a.alloc = some (a', hNew)) :
    a'.wf L ∧ hNew.idx < a'.len ∧ ∀ h : Handle ty reg, h.idx < a.len → h.idx < a'.len := by
  unfold BumpArena.alloc at halloc
  split at halloc
  · rename_i hlt
    injection halloc with hpair
    cases hpair
    rcases hwf with ⟨hreg, hfit, hpos, _, hcap⟩
    refine ⟨⟨hreg, hfit, hpos, by dsimp only; omega, hcap⟩, by dsimp only; omega, fun h hh => by dsimp only; omega⟩
  · cases halloc

/-- Distinct valid handles in a `BumpArena` refer to disjoint byte spans. -/
theorem bump_distinct_handles_disjoint (L : RegionLayout) (a : BumpArena ty reg)
    (h1 h2 : Handle ty reg) (hwf : a.wf L)
    (hv1 : h1.idx < a.len) (hv2 : h2.idx < a.len) (hne : h1.idx ≠ h2.idx) :
    SpansDisjointPair (a.elemSpan h1) (a.elemSpan h2) ∧
    rangesDisjointB (a.elemSpan h1).memRange (a.elemSpan h2).memRange = true := by
  rcases hwf with ⟨_, hfit, _, hle, hcap⟩
  have hb1 : h1.idx * ty.sizeBytes + ty.sizeBytes ≤ a.span.len :=
    Nat.le_trans (mul_succ_le_of_lt (Nat.lt_of_lt_of_le hv1 hle)) hcap
  have hb2 : h2.idx * ty.sizeBytes + ty.sizeBytes ≤ a.span.len :=
    Nat.le_trans (mul_succ_le_of_lt (Nat.lt_of_lt_of_le hv2 hle)) hcap
  have hdp : SpansDisjointPair (a.elemSpan h1) (a.elemSpan h2) := by
    by_cases hlt : h1.idx < h2.idx
    · right; left
      have := mul_succ_le_of_lt (stride := ty.sizeBytes) hlt
      simp only [BumpArena.elemSpan]; omega
    · right; right
      have hgt : h2.idx < h1.idx := by omega
      have := mul_succ_le_of_lt (stride := ty.sizeBytes) hgt
      simp only [BumpArena.elemSpan]; omega
  rcases hfit with ⟨hnw, hbase, hlen⟩
  have hf1 : spanFitsLayout L (a.elemSpan h1) := ⟨hnw, hbase, by dsimp only [BumpArena.elemSpan]; omega⟩
  have hf2 : spanFitsLayout L (a.elemSpan h2) := ⟨hnw, hbase, by dsimp only [BumpArena.elemSpan]; omega⟩
  exact ⟨hdp, spansDisjointPair_to_rangesDisjointB L _ _ hf1 hf2 hdp⟩

/-- Generational POD object pool backed by an `OwnedSpan` in region `reg`. -/
structure GenPool (ty : PodTy) (reg : RegionId) where
  span : OwnedSpan
  cap  : Nat
  gens : List Nat
  deriving DecidableEq, Repr

/-- Well-formedness invariant of a `GenPool`. -/
def GenPool.wf (L : RegionLayout) (p : GenPool ty reg) : Prop :=
  p.span.region = reg ∧
  spanFitsLayout L p.span ∧
  0 < ty.sizeBytes ∧
  p.gens.length = p.cap ∧
  p.cap * ty.sizeBytes ≤ p.span.len

/-- Checked lookup of a generational handle: requires `h.idx < cap` AND `gens[h.idx] == h.gen`. -/
def GenPool.get (p : GenPool ty reg) (h : GenHandle ty reg) : Option (BitVec 64) :=
  if h.idx < p.cap then
    match p.gens[h.idx]? with
    | some g =>
      if g == h.gen then
        some (p.span.base + BitVec.ofNat 64 (p.span.off + h.idx * ty.sizeBytes))
      else none
    | none => none
  else none

/-- Free a slot in a `GenPool` by bumping its generation counter (invalidating all prior handles). -/
def GenPool.freeSlot (p : GenPool ty reg) (slot : Nat) : GenPool ty reg :=
  match p.gens[slot]? with
  | some g => { p with gens := p.gens.set slot (g + 1) }
  | none   => p

/-- Owned sub-span corresponding to a `GenPool` handle slot. -/
@[simp] def GenPool.elemSpan (p : GenPool ty reg) (h : GenHandle ty reg) : OwnedSpan :=
  { p.span with off := p.span.off + h.idx * ty.sizeBytes, len := ty.sizeBytes }

/-- Soundness of `GenPool.get`: any `some addr` result is guaranteed in-bounds, generation-valid,
non-wrapping, and inside `p.span.memRange`. -/
theorem gen_pool_get_sound (L : RegionLayout) (p : GenPool ty reg) (h : GenHandle ty reg)
    (addr : BitVec 64) (hwf : p.wf L) (hget : p.get h = some addr) :
    h.idx < p.cap ∧
    p.gens[h.idx]? = some h.gen ∧
    addr = p.span.base + BitVec.ofNat 64 (p.span.off + h.idx * ty.sizeBytes) ∧
    noWrapB (addr, BitVec.ofNat 64 ty.sizeBytes) = true ∧
    inRangeSpanB addr ty.sizeBytes p.span.memRange = true ∧
    spanInRanges addr (BitVec.ofNat 64 ty.sizeBytes) [p.span.memRange] := by
  unfold GenPool.get at hget
  split at hget
  · rename_i hlt
    cases hslot : p.gens[h.idx]? with
    | none => simp [hslot] at hget
    | some g =>
      simp only [hslot] at hget
      split at hget
      · rename_i hgeq
        have hg : g = h.gen := beq_iff_eq.mp hgeq
        subst hg
        injection hget with haddr
        subst haddr
        rcases hwf with ⟨_, hfit, hpos, _, hcap⟩
        have hbound : h.idx * ty.sizeBytes + ty.sizeBytes ≤ p.span.len :=
          Nat.le_trans (mul_succ_le_of_lt hlt) hcap
        refine ⟨hlt, rfl, rfl, elem_span_inRanges L p.span hfit (h.idx * ty.sizeBytes) ty.sizeBytes hpos hbound⟩
      · cases hget
  · cases hget

/-- Stale generational handles safely return `none` with zero UB. -/
theorem gen_pool_stale_safe (p : GenPool ty reg) (h : GenHandle ty reg)
    (hstale : p.gens[h.idx]? ≠ some h.gen) :
    p.get h = none := by
  unfold GenPool.get
  split
  · cases hslot : p.gens[h.idx]? with
    | none => rfl
    | some g =>
      have hne : g ≠ h.gen := fun he => hstale (by rw [hslot, he])
      simp [beq_false_of_ne hne]
  · rfl

/-- Freeing a slot immediately invalidates every handle carrying the pre-free generation. -/
theorem gen_pool_free_invalidates (p : GenPool ty reg) (h : GenHandle ty reg)
    (hcur : p.gens[h.idx]? = some h.gen) :
    (p.freeSlot h.idx).get h = none := by
  apply gen_pool_stale_safe
  unfold GenPool.freeSlot
  rw [hcur]
  have hlt : h.idx < p.gens.length := by
    rcases List.getElem?_eq_some_iff.mp hcur with ⟨hl, _⟩; exact hl
  have hltSet : h.idx < (p.gens.set h.idx (h.gen + 1)).length := by simp [hlt]
  have hset : (p.gens.set h.idx (h.gen + 1))[h.idx]? = some (h.gen + 1) := by
    rw [List.getElem?_eq_getElem hltSet, List.getElem_set_self hltSet]
  dsimp only
  rw [hset]
  intro heq
  injection heq with hnum
  omega

/-- Reduction theorem: every valid POD-only handle access (from either `BumpArena` or `GenPool`)
reduces directly to an owned slice sub-span satisfying layout bounds, `noWrapB`, `spanInRanges`,
and write frame preservation against every disjoint span in the region footprint. -/
theorem pod_handle_reduces_to_slice_bounds (L : RegionLayout) (spans : List OwnedSpan)
    (sp : OwnedSpan) (hmem : sp ∈ spans) (hfit : spanFitsLayout L sp) (hperm : sp.perm = .rw)
    (idx stride val : Nat) (hpos : 0 < stride) (hbound : idx * stride + stride ≤ sp.len)
    (m0 m1 : Mem) (hframe : memFramePreserved m0 m1 (rwMemRanges spans)) :
    let elemSpan : OwnedSpan := { sp with off := sp.off + idx * stride, len := stride }
    spanFitsLayout L elemSpan ∧
    noWrapB elemSpan.memRange = true ∧
    inRangeSpanB (sp.base + BitVec.ofNat 64 (sp.off + idx * stride)) stride sp.memRange = true ∧
    spanInRanges (sp.base + BitVec.ofNat 64 (sp.off + idx * stride)) (BitVec.ofNat 64 stride) [sp.memRange] ∧
    memFramePreserved m0 (writeWidth m1 (sp.base + BitVec.ofNat 64 (sp.off + idx * stride)) stride val) (rwMemRanges spans) := by
  dsimp only
  rcases elem_span_inRanges L sp hfit (idx * stride) stride hpos hbound with ⟨hnw, hin, hsr⟩
  have hwfElem : spanFitsLayout L { sp with off := sp.off + idx * stride, len := stride } := by
    rcases hfit with ⟨hw, hb, hl⟩
    exact ⟨hw, hb, by dsimp only; omega⟩
  refine ⟨hwfElem, hnw, hin, hsr,
    span_writeWidth_preserves_frame L spans sp hmem hfit hperm (idx * stride) stride val hbound m0 m1 hframe⟩

/-! ============================================================================
    SECTION 3: Pure Reflective Farkas-Multiplier LIA Certificate Checker
    ============================================================================ -/

/-- Sparse affine linear expression `const + ∑ (v, c) * env(v)` over integer variables. -/
structure LinExpr where
  coeffs : List (Nat × Int)
  const  : Int
  deriving DecidableEq, Repr

/-- Evaluate sparse term list `∑ c * env(v)`. -/
def evalTerms (env : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (v, c) :: rest => c * env v + evalTerms env rest

/-- Evaluate a `LinExpr` under integer variable assignment `env`. -/
@[simp] def LinExpr.eval (env : Nat → Int) (e : LinExpr) : Int :=
  e.const + evalTerms env e.coeffs

/-- Linear inequality constraint `lhs.eval env ≤ rhs`. -/
structure LinConstraint where
  lhs : LinExpr
  rhs : Int
  deriving DecidableEq, Repr

/-- Propositional satisfaction of a linear inequality constraint in `Int`. -/
def LinConstraint.holds (env : Nat → Int) (c : LinConstraint) : Prop :=
  c.lhs.eval env ≤ c.rhs

instance (env : Nat → Int) (c : LinConstraint) : Decidable (c.holds env) :=
  inferInstanceAs (Decidable (c.lhs.eval env ≤ c.rhs))

/-- Non-negative Farkas-multiplier proof witness (`weights` lists `(hypIdx, multiplier ≥ 0)`,
and `scale > 0` scales the target, supporting rational Farkas combinations and exact
Chvátal-Gomory integer rounding with ZERO `omega` tactics at verification time). -/
structure FarkasCert where
  weights : List (Nat × Int)
  scale   : Int := 1
  deriving DecidableEq, Repr

/-- Insert `(v, c)` into a canonical ascending-variable sparse list, merging equal variables
and dropping zero coefficients. -/
def insertTerm (v : Nat) (c : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => if c == 0 then [] else [(v, c)]
  | (v', c') :: rest =>
    if c == 0 then (v', c') :: rest
    else if v < v' then (v, c) :: (v', c') :: rest
    else if v == v' then
      let s := c + c'
      if s == 0 then rest else (v', s) :: rest
    else
      (v', c') :: insertTerm v c rest

/-- Normalize an arbitrary sparse term list into canonical ascending non-zero form. -/
def normalizeTerms : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (v, c) :: rest => insertTerm v c (normalizeTerms rest)

/-- Multiply every coefficient in a sparse term list by scalar `k`. -/
def scaleTerms (k : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (v, c) :: rest => (v, k * c) :: scaleTerms k rest

/-- Insert all terms from `ts` into normalized accumulator `acc`. -/
def addTermsNorm (acc : List (Nat × Int)) : List (Nat × Int) → List (Nat × Int)
  | [] => acc
  | (v, c) :: rest => addTermsNorm (insertTerm v c acc) rest

/-- Combine hypotheses `hyps` according to non-negative Farkas multipliers `weights`. -/
def combineHyps (hyps : List LinConstraint) :
    List (Nat × Int) → List (Nat × Int) → Int → Int → Option (List (Nat × Int) × Int × Int)
  | [], accTerms, accConst, accRhs => some (accTerms, accConst, accRhs)
  | (idx, w) :: rest, accTerms, accConst, accRhs =>
    if w < 0 then none
    else
      match hyps[idx]? with
      | none => none
      | some h =>
        let accTerms' := addTermsNorm accTerms (scaleTerms w h.lhs.coeffs)
        combineHyps hyps rest accTerms' (accConst + w * h.lhs.const) (accRhs + w * h.rhs)

/-- Pure reflective Farkas-multiplier LIA certificate checker. -/
def checkFarkasCert (hyps : List LinConstraint) (target : LinConstraint) (cert : FarkasCert) : Bool :=
  if cert.scale ≤ 0 then false
  else
    match combineHyps hyps cert.weights [] 0 0 with
    | none => false
    | some (combTerms, combConst, combRhs) =>
      let targetTerms := normalizeTerms (scaleTerms cert.scale target.lhs.coeffs)
      decide (combTerms = targetTerms ∧
              combRhs - combConst ≤ cert.scale * (target.rhs - target.lhs.const) + (cert.scale - 1))

private theorem evalTerms_insertTerm (env : Nat → Int) (v : Nat) (c : Int) (ts : List (Nat × Int)) :
    evalTerms env (insertTerm v c ts) = c * env v + evalTerms env ts := by
  induction ts with
  | nil =>
    unfold insertTerm
    by_cases hc : c = 0
    · subst hc; simp [evalTerms]
    · simp [beq_false_of_ne hc, evalTerms]
  | cons hd rest ih =>
    rcases hd with ⟨v', c'⟩
    unfold insertTerm
    by_cases hc : c = 0
    · subst hc; simp [evalTerms]
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : v < v'
      · simp [hlt, evalTerms]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : v = v'
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte]
          by_cases hsum : c + c' = 0
          · simp only [beq_iff_eq.mpr hsum, ↓reduceIte, evalTerms]
            have hadd : c * env v + c' * env v = (c + c') * env v := (Int.add_mul c c' (env v)).symm
            rw [← Int.add_assoc, hadd, hsum, Int.zero_mul, Int.zero_add]
          · simp only [beq_false_of_ne hsum, Bool.false_eq_true, ↓reduceIte, evalTerms]
            rw [Int.add_mul, Int.add_assoc]
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, evalTerms, ih]
          omega

private theorem evalTerms_normalizeTerms (env : Nat → Int) (ts : List (Nat × Int)) :
    evalTerms env (normalizeTerms ts) = evalTerms env ts := by
  induction ts with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨v, c⟩
    simp only [normalizeTerms, evalTerms_insertTerm, ih, evalTerms]

private theorem evalTerms_scaleTerms (env : Nat → Int) (k : Int) (ts : List (Nat × Int)) :
    evalTerms env (scaleTerms k ts) = k * evalTerms env ts := by
  induction ts with
  | nil => simp [scaleTerms, evalTerms]
  | cons hd rest ih =>
    rcases hd with ⟨v, c⟩
    simp only [scaleTerms, evalTerms, ih, Int.mul_add, Int.mul_assoc]

private theorem evalTerms_addTermsNorm (env : Nat → Int) (acc ts : List (Nat × Int)) :
    evalTerms env (addTermsNorm acc ts) = evalTerms env acc + evalTerms env ts := by
  induction ts generalizing acc with
  | nil => simp [addTermsNorm, evalTerms]
  | cons hd rest ih =>
    rcases hd with ⟨v, c⟩
    simp only [addTermsNorm, ih, evalTerms_insertTerm, evalTerms]
    omega

private theorem combineHyps_sound (hyps : List LinConstraint)
    (weights accTerms : List (Nat × Int)) (accConst accRhs : Int)
    (combTerms : List (Nat × Int)) (combConst combRhs : Int)
    (hcomb : combineHyps hyps weights accTerms accConst accRhs = some (combTerms, combConst, combRhs))
    (env : Nat → Int)
    (hHyps : ∀ h ∈ hyps, h.holds env)
    (hAcc : evalTerms env accTerms + accConst ≤ accRhs) :
    evalTerms env combTerms + combConst ≤ combRhs := by
  induction weights generalizing accTerms accConst accRhs with
  | nil =>
    unfold combineHyps at hcomb
    injection hcomb with hpair
    cases hpair
    exact hAcc
  | cons hd rest ih =>
    rcases hd with ⟨idx, w⟩
    unfold combineHyps at hcomb
    split at hcomb
    · cases hcomb
    · rename_i hwNotNeg
      cases hget : hyps[idx]? with
      | none => simp [hget] at hcomb
      | some h =>
        simp only [hget] at hcomb
        have hmem : h ∈ hyps := by
          rcases List.getElem?_eq_some_iff.mp hget with ⟨hi, rfl⟩
          exact List.getElem_mem hi
        have hhold : h.lhs.const + evalTerms env h.lhs.coeffs ≤ h.rhs := hHyps h hmem
        have hw0 : 0 ≤ w := by omega
        have hmul : w * (h.lhs.const + evalTerms env h.lhs.coeffs) ≤ w * h.rhs :=
          Int.mul_le_mul_of_nonneg_left hhold hw0
        rw [Int.mul_add] at hmul
        apply ih (addTermsNorm accTerms (scaleTerms w h.lhs.coeffs))
          (accConst + w * h.lhs.const) (accRhs + w * h.rhs) hcomb
        rw [evalTerms_addTermsNorm, evalTerms_scaleTerms]
        omega

private theorem int_div_ceil_le {s a b : Int} (hs : 0 < s) (h : s * a ≤ s * b + (s - 1)) :
    a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hba : b + 1 ≤ a := by omega
    have hmul : s * (b + 1) ≤ s * a := Int.mul_le_mul_of_nonneg_left hba (by omega)
    rw [Int.mul_add, Int.mul_one] at hmul
    omega

/-- Soundness of the pure reflective Farkas-multiplier LIA checker:
any passing non-negative linear combination of hypotheses mathematically entails `target`
in `Int`, with ZERO `omega` invocations required when verifying concrete certificates. -/
theorem checkFarkasCert_sound (hyps : List LinConstraint) (target : LinConstraint)
    (cert : FarkasCert) (hOk : checkFarkasCert hyps target cert = true)
    (env : Nat → Int) (hHyps : ∀ h ∈ hyps, h.holds env) :
    target.holds env := by
  unfold checkFarkasCert at hOk
  split at hOk
  · cases hOk
  · rename_i hsNotLe
    have hsPos : 0 < cert.scale := by omega
    cases hcomb : combineHyps hyps cert.weights [] 0 0 with
    | none => simp [hcomb] at hOk
    | some res =>
      rcases res with ⟨combTerms, combConst, combRhs⟩
      simp only [hcomb, decide_eq_true_eq] at hOk
      rcases hOk with ⟨hTermsEq, hRhsLe⟩
      have hcombIneq : evalTerms env combTerms + combConst ≤ combRhs :=
        combineHyps_sound hyps cert.weights [] 0 0 combTerms combConst combRhs hcomb env hHyps
          (by simp [evalTerms])
      have hEvalEq : evalTerms env combTerms = cert.scale * evalTerms env target.lhs.coeffs := by
        rw [hTermsEq, evalTerms_normalizeTerms, evalTerms_scaleTerms]
      rw [hEvalEq] at hcombIneq
      have hscaled : cert.scale * evalTerms env target.lhs.coeffs ≤
          cert.scale * (target.rhs - target.lhs.const) + (cert.scale - 1) := by omega
      have hle : evalTerms env target.lhs.coeffs ≤ target.rhs - target.lhs.const :=
        int_div_ceil_le hsPos hscaled
      simp only [LinConstraint.holds, LinExpr.eval]
      omega

/-! ============================================================================
    SECTION 4: Fixed Table of Bit-Op Bridge Lemmas
    ============================================================================ -/

/-- Nat ring-buffer bitmask bridge: for any `cap = 2 ^ k`, `(i &&& (2 ^ k - 1)) < 2 ^ k`. -/
theorem and_mask_pow2_lt_nat (i k : Nat) :
    (i &&& (2 ^ k - 1)) < 2 ^ k := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hle : i &&& (2 ^ k - 1) ≤ 2 ^ k - 1 := Nat.and_le_right
  omega

/-- BitVec 64 ring-buffer bitmask bridge: for `cap = 2 ^ k` (`k < 64`),
`(i &&& (cap - 1)).toNat < cap`. -/
theorem and_mask_pow2_lt (i : BitVec 64) (k : Nat) (hk : k < 64) :
    (i &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat < 2 ^ k := by
  have hpowLt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact and_mask_pow2_lt_nat i.toNat k

/-- Exact modulo equivalence for power-of-two bitmasking on `BitVec 64`. -/
theorem and_mask_pow2_eq_mod (i : BitVec 64) (k : Nat) (hk : k < 64) :
    (i &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = i.toNat % 2 ^ k := by
  have hpowLt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod i.toNat k

/-- VirtIO `u16` modular ring index subtraction upper bound (`< 65536`). -/
theorem u16_wrap_diff_lt (a b : BitVec 16) :
    (a - b).toNat < 65536 :=
  (a - b).isLt

/-- VirtIO `u16` modular ring index subtraction exact wraparound bridge:
whenever `usedIdx = availIdx + k` (mod `2^16`) with `k < 65536` (including across the
`65535 → 0` wraparound boundary), `(usedIdx - availIdx).toNat = k`. -/
theorem u16_wrap_diff_bound (b : BitVec 16) (k : Nat) (hk : k < 65536) :
    ((b + BitVec.ofNat 16 k) - b).toNat = k := by
  have hb := b.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hk]
  omega

/-- VirtIO `u16` ring drain strict-decrement bridge: advancing the consumer index `b` by `1`
strictly decreases `(a - b).toNat` by `1` whenever `(a - b).toNat > 0`. -/
theorem u16_wrap_diff_dec (a b : BitVec 16) (hPos : 0 < (a - b).toNat) :
    (a - (b + 1#16)).toNat = (a - b).toNat - 1 := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hPos ⊢
  omega

/-- Mathematical-to-machine extent bridge: translates mathematical integer bounds
`0 ≤ off ∧ 0 ≤ w ∧ off + w ≤ len` directly into `NobleMemSem.noWrapB`,
`X86_64CallLinkSem.spanInRanges`, and (for `0 < w`) `NobleMemSem.inAnyRangeSpanB`. -/
theorem math_extent_implies_noWrap_and_inRange
    (base len : BitVec 64) (ranges : List MemRange) (off w : Int)
    (hSpan : spanInRanges base len ranges)
    (hOff0 : 0 ≤ off) (hW0 : 0 ≤ w) (hBound : off + w ≤ (len.toNat : Int)) :
    noWrapB (base + BitVec.ofNat 64 off.toNat, BitVec.ofNat 64 w.toNat) = true ∧
    spanInRanges (base + BitVec.ofNat 64 off.toNat) (BitVec.ofNat 64 w.toNat) ranges ∧
    (0 < w → inAnyRangeSpanB (base + BitVec.ofNat 64 off.toNat) w.toNat ranges = true) := by
  have hlenLt := len.isLt
  have hnat : off.toNat + w.toNat ≤ len.toNat := by omega
  have hwLt : w.toNat < 2 ^ 64 := by omega
  have hwBv : (BitVec.ofNat 64 w.toNat).toNat = w.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwLt]
  have hslice : spanInRanges (base + BitVec.ofNat 64 off.toNat) (BitVec.ofNat 64 w.toNat) ranges :=
    spanInRanges_slice hSpan (by rw [hwBv]; exact hnat)
  refine ⟨hslice.1, hslice, fun hwPos => ?_⟩
  exact spanInRanges_subspan hSpan hnat (by omega) hwLt

/-! ============================================================================
    SECTION 5: Structured SSA-with-Bounded-Loops IR, Certified Abstract Interpreter,
               3-Way AI Repair Diagnostics & `checkAccProg_discharges_ProgSafe`
    ============================================================================ -/

/-- Helper linear expression constructors for readability and compact certificates. -/
def linVar (v : Nat) : LinExpr := ⟨[(v, 1)], 0⟩
def linConst (c : Int) : LinExpr := ⟨[], c⟩
def linNeg (e : LinExpr) : LinExpr := ⟨scaleTerms (-1) e.coeffs, -e.const⟩
def linSub (e1 e2 : LinExpr) : LinExpr :=
  ⟨e1.coeffs ++ scaleTerms (-1) e2.coeffs, e1.const - e2.const⟩

/-- Negation of an integer linear inequality `¬ (lhs ≤ rhs)` is `-lhs ≤ -(rhs + 1)`. -/
def negateConstraint (c : LinConstraint) : LinConstraint :=
  ⟨linNeg c.lhs, -(c.rhs + 1)⟩

private theorem evalTerms_append (env : Nat → Int) (t1 t2 : List (Nat × Int)) :
    evalTerms env (t1 ++ t2) = evalTerms env t1 + evalTerms env t2 := by
  induction t1 with
  | nil => simp [evalTerms]
  | cons hd rest ih =>
    rcases hd with ⟨v, c⟩
    simp only [List.cons_append, evalTerms, ih]
    omega

private theorem linSub_eval (env : Nat → Int) (e1 e2 : LinExpr) :
    (linSub e1 e2).eval env = e1.eval env - e2.eval env := by
  simp only [linSub, LinExpr.eval, evalTerms_append, evalTerms_scaleTerms]
  omega

private theorem linNeg_eval (env : Nat → Int) (e : LinExpr) :
    (linNeg e).eval env = -(e.eval env) := by
  simp only [linNeg, LinExpr.eval, evalTerms_scaleTerms]
  omega

private theorem negateConstraint_holds_of_not (env : Nat → Int) (c : LinConstraint)
    (h : ¬ c.holds env) : (negateConstraint c).holds env := by
  simp only [negateConstraint, LinConstraint.holds, linNeg_eval] at h ⊢
  omega

/-- Variable occurrence check in a sparse term list (used to enforce SSA freshness). -/
def termsMentionVar (v : Nat) : List (Nat × Int) → Bool
  | [] => false
  | (u, _) :: rest => (u == v) || termsMentionVar v rest

def exprMentionsVar (v : Nat) (e : LinExpr) : Bool :=
  termsMentionVar v e.coeffs

def constraintMentionsVar (v : Nat) (c : LinConstraint) : Bool :=
  exprMentionsVar v c.lhs

def ctxMentionsVar (v : Nat) : List LinConstraint → Bool
  | [] => false
  | c :: rest => constraintMentionsVar v c || ctxMentionsVar v rest

/-- Pointwise environment update `env[v ↦ val]`. -/
def updateEnv (env : Nat → Int) (v : Nat) (val : Int) : Nat → Int :=
  fun u => if u = v then val else env u

/-- Simultaneous variable update for SSA loop-header phi backedges. -/
def lookupUpdate (ups : List (Nat × LinExpr)) (v : Nat) : Option LinExpr :=
  match ups with
  | [] => none
  | (u, e) :: rest => if u == v then some e else lookupUpdate rest v

def applyUpdates (env : Nat → Int) (ups : List (Nat × LinExpr)) : Nat → Int :=
  fun v =>
    match lookupUpdate ups v with
    | some e => e.eval env
    | none   => env v

/-- Syntactic simultaneous substitution of `ups` into a `LinExpr`. -/
def substTerms (ups : List (Nat × LinExpr)) : List (Nat × Int) → List (Nat × Int) × Int
  | [] => ([], 0)
  | (v, c) :: rest =>
    let (rTerms, rConst) := substTerms ups rest
    match lookupUpdate ups v with
    | some e => (scaleTerms c e.coeffs ++ rTerms, c * e.const + rConst)
    | none   => ((v, c) :: rTerms, rConst)

def substExpr (ups : List (Nat × LinExpr)) (e : LinExpr) : LinExpr :=
  let (ts, extra) := substTerms ups e.coeffs
  ⟨ts, e.const + extra⟩

def substConstraint (ups : List (Nat × LinExpr)) (c : LinConstraint) : LinConstraint :=
  ⟨substExpr ups c.lhs, c.rhs⟩

private theorem evalTerms_updateEnv_fresh (env : Nat → Int) (v : Nat) (val : Int)
    (ts : List (Nat × Int)) (hf : termsMentionVar v ts = false) :
    evalTerms (updateEnv env v val) ts = evalTerms env ts := by
  induction ts with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨u, c⟩
    simp only [termsMentionVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hf
    simp only [evalTerms, updateEnv, hf.1, ↓reduceIte, ih hf.2]

private theorem constraint_holds_updateEnv_fresh (env : Nat → Int) (v : Nat) (val : Int)
    (c : LinConstraint) (hf : constraintMentionsVar v c = false) (h : c.holds env) :
    c.holds (updateEnv env v val) := by
  simp only [LinConstraint.holds, LinExpr.eval] at h ⊢
  rw [evalTerms_updateEnv_fresh env v val c.lhs.coeffs hf]
  exact h

private theorem ctx_holds_updateEnv_fresh (env : Nat → Int) (v : Nat) (val : Int)
    (ctx : List LinConstraint) (hf : ctxMentionsVar v ctx = false)
    (h : ∀ c ∈ ctx, c.holds env) :
    ∀ c ∈ ctx, c.holds (updateEnv env v val) := by
  induction ctx with
  | nil => intro c hc; cases hc
  | cons a rest ih =>
    simp only [ctxMentionsVar, Bool.or_eq_false_iff] at hf
    intro c hc
    rcases List.mem_cons.mp hc with heq | ht
    · subst heq; exact constraint_holds_updateEnv_fresh env v val c hf.1 (h c (List.Mem.head _))
    · exact ih hf.2 (fun x hx => h x (List.Mem.tail _ hx)) c ht

private theorem substTerms_eval (env : Nat → Int) (ups : List (Nat × LinExpr))
    (ts : List (Nat × Int)) :
    let (ts', extra) := substTerms ups ts
    extra + evalTerms env ts' = evalTerms (applyUpdates env ups) ts := by
  induction ts with
  | nil => simp [substTerms, evalTerms]
  | cons hd rest ih =>
    rcases hd with ⟨v, c⟩
    simp only [substTerms]
    cases hlu : lookupUpdate ups v with
    | none =>
      simp only [evalTerms, applyUpdates, hlu]
      have := ih
      omega
    | some e =>
      simp only [evalTerms_append, evalTerms_scaleTerms, evalTerms, applyUpdates, hlu, LinExpr.eval]
      have := ih
      rw [Int.mul_add]
      omega

private theorem substExpr_eval (env : Nat → Int) (ups : List (Nat × LinExpr)) (e : LinExpr) :
    (substExpr ups e).eval env = e.eval (applyUpdates env ups) := by
  unfold substExpr
  have h := substTerms_eval env ups e.coeffs
  dsimp only at h ⊢
  simp only [LinExpr.eval]
  omega

private theorem substConstraint_holds (env : Nat → Int) (ups : List (Nat × LinExpr))
    (c : LinConstraint) :
    (substConstraint ups c).holds env ↔ c.holds (applyUpdates env ups) := by
  simp only [substConstraint, LinConstraint.holds, substExpr_eval]

/-- Structured SSA-with-bounded-loops IR for reflective Abstraction-Carrying Code. -/
inductive AccStmt where
  | assignLin (dst : Nat) (expr : LinExpr)
  | assignAndMask (dst : Nat) (src : Nat) (pow2Exp : Nat)
  | assignU16Diff (dst : Nat) (a : Nat) (b : Nat)
  | loadSpan (dst : Nat) (spanIdx : Nat) (offExpr : LinExpr) (width : Nat)
  | storeSpan (spanIdx : Nat) (offExpr : LinExpr) (width : Nat) (valVar : Nat)
  | ifBranch (cond : LinConstraint) (joinInv : List LinConstraint)
      (thenBody : List AccStmt) (elseBody : List AccStmt)
  | whileLoop (guard : LinConstraint) (inv : List LinConstraint) (variant : LinExpr)
      (body : List AccStmt) (stepUpdates : List (Nat × LinExpr))
  deriving Repr

/-- Syntactic write-set check: returns `true` if `stmt` / `stmts` may assign to variable `v`. -/
def updatesWriteVar (v : Nat) : List (Nat × LinExpr) → Bool
  | [] => false
  | (u, _) :: rest => (u == v) || updatesWriteVar v rest

mutual
def stmtWritesVar (v : Nat) : AccStmt → Bool
  | .assignLin dst _ => dst == v
  | .assignAndMask dst _ _ => dst == v
  | .assignU16Diff dst _ _ => dst == v
  | .loadSpan dst _ _ _ => dst == v
  | .storeSpan _ _ _ _ => false
  | .ifBranch _ _ thenBody elseBody => stmtsWriteVar v thenBody || stmtsWriteVar v elseBody
  | .whileLoop _ _ _ body ups => stmtsWriteVar v body || updatesWriteVar v ups

def stmtsWriteVar (v : Nat) : List AccStmt → Bool
  | [] => false
  | s :: rest => stmtWritesVar v s || stmtsWriteVar v rest
end

/-- Check that every variable occurring in `e` is never written by `stmts`. -/
def termsUnwritten (stmts : List AccStmt) : List (Nat × Int) → Bool
  | [] => true
  | (v, _) :: rest => !stmtsWriteVar v stmts && termsUnwritten stmts rest

def exprUnwritten (stmts : List AccStmt) (e : LinExpr) : Bool :=
  termsUnwritten stmts e.coeffs

/-- Complete ACC program: entry precondition constraints, region-branded span table, and body. -/
structure AccProg where
  entryPre : List LinConstraint
  spans    : List OwnedSpan
  body     : List AccStmt
  deriving Repr

/-- Untrusted AI-proposed proof hints as **plain data** (zero Lean tactics!). -/
inductive StmtHint where
  | none
  | bounds (certLo : FarkasCert) (certHi : FarkasCert)
  | branch (thenHints : List StmtHint) (elseHints : List StmtHint)
      (thenJoinCerts : List FarkasCert) (elseJoinCerts : List FarkasCert)
  | loop (entryCerts : List FarkasCert)
      (variantNonNegCert : FarkasCert)
      (variantDecCert : FarkasCert)
      (preserveCerts : List FarkasCert)
      (bodyHints : List StmtHint)
  deriving Repr

/-- Top-level plain-data hint bundle for an `AccProg`. -/
structure AccHints where
  stmtHints : List StmtHint
  deriving Repr

/-! ### Structured 3-Way AI Repair Diagnostics (`AccDiag`) -/

/-- Counterexample witness for a definite static safety violation (overlap, wrap, RO store). -/
structure CexWitness where
  stepIdx : Nat
  reason  : String
  detail  : String
  deriving DecidableEq, Repr

/-- Counterexample-to-induction witness for a loop invariant or decreasing variant failure. -/
structure CtiWitness where
  stepIdx      : Nat
  invariantIdx : Nat
  reason       : String
  deriving DecidableEq, Repr

/-- Certificate-invalid witness pinpointing the exact step for targeted AI certificate repair. -/
structure CertFailWitness where
  stepIdx : Nat
  kind    : String
  reason  : String
  deriving DecidableEq, Repr

/-- Structured 3-way AI repair diagnostic returned by `diagnoseAccProg`. -/
inductive AccDiag where
  | ok
  | refuted (cex : CexWitness)
  | notInductive (cti : CtiWitness)
  | certInvalidAt (step : CertFailWitness)
  deriving DecidableEq, Repr

/-- Check a list of target constraints against matching Farkas certificates from `ctx`,
returning the failing index if any certificate is rejected. -/
def checkCertList (ctx : List LinConstraint) (idx : Nat) :
    List LinConstraint → List FarkasCert → Option Nat
  | [], _ => none
  | _ :: _, [] => some idx
  | t :: ts, cert :: cs =>
    if checkFarkasCert ctx t cert then
      checkCertList ctx (idx + 1) ts cs
    else
      some idx

private theorem checkCertList_sound (ctx : List LinConstraint) (idx : Nat)
    (targets : List LinConstraint) (certs : List FarkasCert)
    (hok : checkCertList ctx idx targets certs = none)
    (env : Nat → Int) (hctx : ∀ c ∈ ctx, c.holds env) :
    ∀ t ∈ targets, t.holds env := by
  induction targets generalizing idx certs with
  | nil => intro t ht; cases ht
  | cons t ts ih =>
    cases certs with
    | nil => simp [checkCertList] at hok
    | cons cert cs =>
      unfold checkCertList at hok
      split at hok
      · rename_i hc
        intro x hx
        rcases List.mem_cons.mp hx with heq | hxt
        · subst heq; exact checkFarkasCert_sound ctx x cert hc env hctx
        · exact ih (idx + 1) cs hok x hxt
      · cases hok

/-- Helper: build the `0 ≤ offExpr` and `offExpr + width ≤ spanLen` linear constraints. -/
def loBoundConstraint (offExpr : LinExpr) : LinConstraint :=
  ⟨linNeg offExpr, 0⟩

def hiBoundConstraint (offExpr : LinExpr) (width spanLen : Nat) : LinConstraint :=
  ⟨offExpr, (spanLen : Int) - (width : Int)⟩

/-- Helper: check if `offExpr` is a constant clearly violating bounds (triggers `.refuted`). -/
def isConstBoundsRefuted (offExpr : LinExpr) (width spanLen : Nat) : Bool :=
  offExpr.coeffs.isEmpty &&
    decide (offExpr.const < 0 ∨ offExpr.const + (width : Int) > (spanLen : Int))

mutual
/-- Mutual reflective checker + 3-way diagnostic engine over `AccStmt` and `List AccStmt`.
Returns either `Except AccDiag (List LinConstraint)` (error diagnostic or post-context). -/
def checkStmtDiag (spans : List OwnedSpan) (stepIdx : Nat) (ctx : List LinConstraint)
    (stmt : AccStmt) (hint : StmtHint) : Except AccDiag (List LinConstraint) :=
  match stmt with
  | .assignLin dst expr =>
    if ctxMentionsVar dst ctx || exprMentionsVar dst expr then
      .error (.refuted ⟨stepIdx, "ssa_not_fresh", "assignLin destination already bound"⟩)
    else
      let eq1 : LinConstraint := ⟨linSub (linVar dst) expr, 0⟩
      let eq2 : LinConstraint := ⟨linSub expr (linVar dst), 0⟩
      .ok (eq1 :: eq2 :: ctx)
  | .assignAndMask dst _src k =>
    if ctxMentionsVar dst ctx then
      .error (.refuted ⟨stepIdx, "ssa_not_fresh", "assignAndMask destination already bound"⟩)
    else if !(k < 64) then
      .error (.refuted ⟨stepIdx, "mask_exp_oob", "pow2Exp must be < 64"⟩)
    else
      let cLo : LinConstraint := ⟨linNeg (linVar dst), 0⟩
      let cHi : LinConstraint := ⟨linVar dst, ((2 ^ k - 1 : Nat) : Int)⟩
      .ok (cLo :: cHi :: ctx)
  | .assignU16Diff dst _a _b =>
    if ctxMentionsVar dst ctx then
      .error (.refuted ⟨stepIdx, "ssa_not_fresh", "assignU16Diff destination already bound"⟩)
    else
      let cLo : LinConstraint := ⟨linNeg (linVar dst), 0⟩
      let cHi : LinConstraint := ⟨linVar dst, 65535⟩
      .ok (cLo :: cHi :: ctx)
  | .loadSpan dst spanIdx offExpr width =>
    if ctxMentionsVar dst ctx then
      .error (.refuted ⟨stepIdx, "ssa_not_fresh", "loadSpan destination already bound"⟩)
    else if !isValidWidth width then
      .error (.refuted ⟨stepIdx, "invalid_width", "width must be 1, 2, 4, or 8"⟩)
    else
      match spans[spanIdx]? with
      | none => .error (.refuted ⟨stepIdx, "span_idx_oob", "spanIdx out of range"⟩)
      | some sp =>
        if !sp.noWrap then
          .error (.refuted ⟨stepIdx, "prewrap_overflow", "span.noWrap is false"⟩)
        else if width > sp.len || isConstBoundsRefuted offExpr width sp.len then
          .error (.refuted ⟨stepIdx, "extent_overflow", "constant load extent exceeds span.len"⟩)
        else
          match hint with
          | .bounds certLo certHi =>
            if !checkFarkasCert ctx (loBoundConstraint offExpr) certLo then
              .error (.certInvalidAt ⟨stepIdx, "load_lo", "Farkas cert failed for 0 <= off"⟩)
            else if !checkFarkasCert ctx (hiBoundConstraint offExpr width sp.len) certHi then
              .error (.certInvalidAt ⟨stepIdx, "load_hi", "Farkas cert failed for off + w <= len"⟩)
            else
              let cLo : LinConstraint := ⟨linNeg (linVar dst), 0⟩
              let cHi : LinConstraint := ⟨linVar dst, ((2 ^ (8 * width) - 1 : Nat) : Int)⟩
              .ok (cLo :: cHi :: ctx)
          | _ =>
            .error (.certInvalidAt ⟨stepIdx, "load_hint_missing", "expected StmtHint.bounds"⟩)
  | .storeSpan spanIdx offExpr width _valVar =>
    if !isValidWidth width then
      .error (.refuted ⟨stepIdx, "invalid_width", "width must be 1, 2, 4, or 8"⟩)
    else
      match spans[spanIdx]? with
      | none => .error (.refuted ⟨stepIdx, "span_idx_oob", "spanIdx out of range"⟩)
      | some sp =>
        if !sp.noWrap then
          .error (.refuted ⟨stepIdx, "prewrap_overflow", "span.noWrap is false"⟩)
        else if sp.perm != .rw then
          .error (.refuted ⟨stepIdx, "ro_span_write", "cannot store into read-only span"⟩)
        else if width > sp.len || isConstBoundsRefuted offExpr width sp.len then
          .error (.refuted ⟨stepIdx, "extent_overflow", "constant store extent exceeds span.len"⟩)
        else
          match hint with
          | .bounds certLo certHi =>
            if !checkFarkasCert ctx (loBoundConstraint offExpr) certLo then
              .error (.certInvalidAt ⟨stepIdx, "store_lo", "Farkas cert failed for 0 <= off"⟩)
            else if !checkFarkasCert ctx (hiBoundConstraint offExpr width sp.len) certHi then
              .error (.certInvalidAt ⟨stepIdx, "store_hi", "Farkas cert failed for off + w <= len"⟩)
            else
              .ok ctx
          | _ =>
            .error (.certInvalidAt ⟨stepIdx, "store_hint_missing", "expected StmtHint.bounds"⟩)
  | .ifBranch cond joinInv thenBody elseBody =>
    match hint with
    | .branch thenHints elseHints thenJoinCerts elseJoinCerts =>
      match checkStmtsDiag spans (stepIdx + 1) (cond :: ctx) thenBody thenHints with
      | .error d => .error d
      | .ok thenPost =>
        match checkCertList thenPost 0 joinInv thenJoinCerts with
        | some j => .error (.certInvalidAt ⟨stepIdx, "if_then_join", s!"then join cert {j} failed"⟩)
        | none =>
          match checkStmtsDiag spans (stepIdx + 1) (negateConstraint cond :: ctx) elseBody elseHints with
          | .error d => .error d
          | .ok elsePost =>
            match checkCertList elsePost 0 joinInv elseJoinCerts with
            | some j => .error (.certInvalidAt ⟨stepIdx, "if_else_join", s!"else join cert {j} failed"⟩)
            | none => .ok joinInv
    | _ =>
      .error (.certInvalidAt ⟨stepIdx, "branch_hint_missing", "expected StmtHint.branch"⟩)
  | .whileLoop guard inv variant body stepUpdates =>
    match hint with
    | .loop entryCerts varNonNegCert varDecCert preserveCerts bodyHints =>
      if !exprUnwritten body variant then
        .error (.notInductive ⟨stepIdx, 0, "loop body mutates variant variable directly"⟩)
      else
        match checkCertList ctx 0 inv entryCerts with
        | some j => .error (.notInductive ⟨stepIdx, j, "loop invariant not established on entry"⟩)
        | none =>
          let loopCtx := guard :: inv
          let varNonNeg : LinConstraint := ⟨linNeg variant, 0⟩
          if !checkFarkasCert loopCtx varNonNeg varNonNegCert then
            .error (.notInductive ⟨stepIdx, 0, "loop variant not proved non-negative under guard ∧ inv"⟩)
          else
            match checkStmtsDiag spans (stepIdx + 1) loopCtx body bodyHints with
            | .error d => .error d
            | .ok bodyPost =>
              let varDecTarget : LinConstraint := ⟨linSub (substExpr stepUpdates variant) variant, -1⟩
              if !checkFarkasCert bodyPost varDecTarget varDecCert then
                .error (.notInductive ⟨stepIdx, 0, "loop variant not proved strictly decreasing"⟩)
              else
                let substInvs := inv.map (substConstraint stepUpdates)
                match checkCertList bodyPost 0 substInvs preserveCerts with
                | some j => .error (.notInductive ⟨stepIdx, j, "loop invariant not preserved across backedge"⟩)
                | none => .ok (negateConstraint guard :: inv)
    | _ =>
      .error (.certInvalidAt ⟨stepIdx, "loop_hint_missing", "expected StmtHint.loop"⟩)

def checkStmtsDiag (spans : List OwnedSpan) (stepIdx : Nat) (ctx : List LinConstraint) :
    List AccStmt → List StmtHint → Except AccDiag (List LinConstraint)
  | [], _ => .ok ctx
  | _ :: _, [] =>
    .error (.certInvalidAt ⟨stepIdx, "hint_list_short", "missing StmtHint for statement"⟩)
  | s :: rest, h :: hs =>
    match checkStmtDiag spans stepIdx ctx s h with
    | .error d => .error d
    | .ok ctx' => checkStmtsDiag spans (stepIdx + 1) ctx' rest hs
end

/-- Top-level reflective diagnostic checker returning structured 3-way `AccDiag`. -/
def diagnoseAccProg (prog : AccProg) (hints : AccHints) : AccDiag :=
  if !checkFootprintDisjoint prog.spans then
    .refuted ⟨0, "footprint_overlap_or_wrap", "checkFootprintDisjoint rejected span footprint"⟩
  else
    match checkStmtsDiag prog.spans 0 prog.entryPre prog.body hints.stmtHints with
    | .ok _    => .ok
    | .error d =>
      match d with
      | .ok => .refuted ⟨0, "internal_error", "unexpected ok in error branch"⟩
      | _   => d

/-- Pure reflective boolean ACC checker (`true` iff `diagnoseAccProg = .ok`). -/
def checkAccProg (prog : AccProg) (hints : AccHints) : Bool :=
  match diagnoseAccProg prog hints with
  | .ok => true
  | _   => false

theorem diagnoseAccProg_eq_ok_iff (prog : AccProg) (hints : AccHints) :
    diagnoseAccProg prog hints = .ok ↔ checkAccProg prog hints = true := by
  unfold checkAccProg
  cases diagnoseAccProg prog hints <;> simp

/-! ### Operational Semantics & `ProgSafe` -/

/-- Fuel-indexed bounds-and-permission-enforcing operational semantics of `AccStmt`.
Returns `none` on any dynamic out-of-bounds access, wrap violation, RO write, or fuel exhaustion.
Pure structural recursion on `fuel : Nat` (zero well-founded recursion overhead in `nanoda_bin`). -/
def execAccStmts :
    Nat → List OwnedSpan → List AccStmt → (Nat → Int) → Mem → Option ((Nat → Int) × Mem)
  | _, _, [], env, mem => some (env, mem)
  | 0, _, _ :: _, _, _ => none
  | fuel + 1, spans, stmt :: rest, env, mem =>
    match stmt with
    | .assignLin dst expr =>
      execAccStmts fuel spans rest (updateEnv env dst (expr.eval env)) mem
    | .assignAndMask dst src k =>
      if k < 64 then
        let v : Int := (((env src).toNat &&& (2 ^ k - 1) : Nat) : Int)
        execAccStmts fuel spans rest (updateEnv env dst v) mem
      else none
    | .assignU16Diff dst a b =>
      let va := BitVec.ofNat 16 (env a).toNat
      let vb := BitVec.ofNat 16 (env b).toNat
      let v : Int := ((va - vb).toNat : Int)
      execAccStmts fuel spans rest (updateEnv env dst v) mem
    | .loadSpan dst spanIdx offExpr width =>
      match spans[spanIdx]? with
      | none => none
      | some sp =>
        let off := offExpr.eval env
        if isValidWidth width &&
           decide (0 ≤ off ∧ off + (width : Int) ≤ (sp.len : Int) ∧ sp.noWrap = true) then
          let addr := sp.base + BitVec.ofNat 64 (sp.off + off.toNat)
          let val := readWidth mem addr width
          execAccStmts fuel spans rest (updateEnv env dst (val : Int)) mem
        else none
    | .storeSpan spanIdx offExpr width valVar =>
      match spans[spanIdx]? with
      | none => none
      | some sp =>
        let off := offExpr.eval env
        if isValidWidth width &&
           decide (sp.perm = .rw ∧ 0 ≤ off ∧ off + (width : Int) ≤ (sp.len : Int) ∧ sp.noWrap = true) then
          let addr := sp.base + BitVec.ofNat 64 (sp.off + off.toNat)
          let mem' := writeWidth mem addr width (env valVar).toNat
          execAccStmts fuel spans rest env mem'
        else none
    | .ifBranch cond _ thenBody elseBody =>
      let br := if cond.holds env then thenBody else elseBody
      match execAccStmts fuel spans br env mem with
      | none => none
      | some (env1, mem1) => execAccStmts fuel spans rest env1 mem1
    | .whileLoop guard inv variant body stepUpdates =>
      if guard.holds env then
        match execAccStmts fuel spans body env mem with
        | none => none
        | some (envB, memB) =>
          let envNext := applyUpdates envB stepUpdates
          execAccStmts fuel spans (.whileLoop guard inv variant body stepUpdates :: rest) envNext memB
      else
        execAccStmts fuel spans rest env mem

/-- Execute a complete `AccProg` with fuel bound `fuel`. -/
def execAccProg (fuel : Nat) (prog : AccProg) (env0 : Nat → Int) (mem0 : Mem) :
    Option ((Nat → Int) × Mem) :=
  execAccStmts fuel prog.spans prog.body env0 mem0

/-- Inductive safe-execution witness recording that EVERY dynamic memory access along the
execution satisfies `noWrapB`, `inRangeSpanB`, `X86_64CallLinkSem.spanInRanges`, write
permission (`.rw`) on stores, and frame preservation over `rwMemRanges spans`. -/
inductive SafeExec (spans : List OwnedSpan) :
    List AccStmt → (Nat → Int) → Mem → (Nat → Int) → Mem → Prop where
  | nil (env : Nat → Int) (mem : Mem) :
      SafeExec spans [] env mem env mem
  | assignLin {dst : Nat} {expr : LinExpr} {rest : List AccStmt} {env env1 : Nat → Int} {mem mem1 : Mem} :
      SafeExec spans rest (updateEnv env dst (expr.eval env)) mem env1 mem1 →
      SafeExec spans (.assignLin dst expr :: rest) env mem env1 mem1
  | assignAndMask {dst src k : Nat} {rest : List AccStmt} {env env1 : Nat → Int} {mem mem1 : Mem}
      (hk : k < 64) :
      SafeExec spans rest (updateEnv env dst (((env src).toNat &&& (2 ^ k - 1) : Nat) : Int)) mem env1 mem1 →
      SafeExec spans (.assignAndMask dst src k :: rest) env mem env1 mem1
  | assignU16Diff {dst a b : Nat} {rest : List AccStmt} {env env1 : Nat → Int} {mem mem1 : Mem} :
      SafeExec spans rest
        (updateEnv env dst ((BitVec.ofNat 16 (env a).toNat - BitVec.ofNat 16 (env b).toNat).toNat : Int))
        mem env1 mem1 →
      SafeExec spans (.assignU16Diff dst a b :: rest) env mem env1 mem1
  | loadSpan {dst spanIdx width : Nat} {offExpr : LinExpr} {rest : List AccStmt}
      {sp : OwnedSpan} {env env1 : Nat → Int} {mem mem1 : Mem}
      (hsp : spans[spanIdx]? = some sp)
      (hw : isValidWidth width = true)
      (hoff0 : 0 ≤ offExpr.eval env)
      (hbound : offExpr.eval env + (width : Int) ≤ (sp.len : Int))
      (haddrNoWrap : noWrapB (sp.base + BitVec.ofNat 64 (sp.off + (offExpr.eval env).toNat), BitVec.ofNat 64 width) = true)
      (haddrInSpan : inRangeSpanB (sp.base + BitVec.ofNat 64 (sp.off + (offExpr.eval env).toNat)) width sp.memRange = true)
      (haddrInRanges : spanInRanges (sp.base + BitVec.ofNat 64 (sp.off + (offExpr.eval env).toNat)) (BitVec.ofNat 64 width) (spans.map OwnedSpan.memRange)) :
      SafeExec spans rest
        (updateEnv env dst (readWidth mem (sp.base + BitVec.ofNat 64 (sp.off + (offExpr.eval env).toNat)) width : Int))
        mem env1 mem1 →
      SafeExec spans (.loadSpan dst spanIdx offExpr width :: rest) env mem env1 mem1
  | storeSpan {spanIdx width valVar : Nat} {offExpr : LinExpr} {rest : List AccStmt}
      {sp : OwnedSpan} {env env1 : Nat → Int} {mem mem1 : Mem}
      (hsp : spans[spanIdx]? = some sp)
      (hperm : sp.perm = .rw)
      (hw : isValidWidth width = true)
      (hoff0 : 0 ≤ offExpr.eval env)
      (hbound : offExpr.eval env + (width : Int) ≤ (sp.len : Int))
      (haddrNoWrap : noWrapB (sp.base + BitVec.ofNat 64 (sp.off + (offExpr.eval env).toNat), BitVec.ofNat 64 width) = true)
      (haddrInSpan : inRangeSpanB (sp.base + BitVec.ofNat 64 (sp.off + (offExpr.eval env).toNat)) width sp.memRange = true)
      (haddrInRanges : spanInRanges (sp.base + BitVec.ofNat 64 (sp.off + (offExpr.eval env).toNat)) (BitVec.ofNat 64 width) (spans.map OwnedSpan.memRange)) :
      SafeExec spans rest env
        (writeWidth mem (sp.base + BitVec.ofNat 64 (sp.off + (offExpr.eval env).toNat)) width (env valVar).toNat)
        env1 mem1 →
      SafeExec spans (.storeSpan spanIdx offExpr width valVar :: rest) env mem env1 mem1
  | ifThen {cond : LinConstraint} {joinInv : List LinConstraint} {thenBody elseBody rest : List AccStmt}
      {env env1 env2 : Nat → Int} {mem mem1 mem2 : Mem}
      (hc : cond.holds env) :
      SafeExec spans thenBody env mem env1 mem1 →
      SafeExec spans rest env1 mem1 env2 mem2 →
      SafeExec spans (.ifBranch cond joinInv thenBody elseBody :: rest) env mem env2 mem2
  | ifElse {cond : LinConstraint} {joinInv : List LinConstraint} {thenBody elseBody rest : List AccStmt}
      {env env1 env2 : Nat → Int} {mem mem1 mem2 : Mem}
      (hc : ¬ cond.holds env) :
      SafeExec spans elseBody env mem env1 mem1 →
      SafeExec spans rest env1 mem1 env2 mem2 →
      SafeExec spans (.ifBranch cond joinInv thenBody elseBody :: rest) env mem env2 mem2
  | whileExit {guard : LinConstraint} {inv : List LinConstraint} {variant : LinExpr}
      {body rest : List AccStmt} {stepUpdates : List (Nat × LinExpr)}
      {env env1 : Nat → Int} {mem mem1 : Mem}
      (hg : ¬ guard.holds env) :
      SafeExec spans rest env mem env1 mem1 →
      SafeExec spans (.whileLoop guard inv variant body stepUpdates :: rest) env mem env1 mem1
  | whileStep {guard : LinConstraint} {inv : List LinConstraint} {variant : LinExpr}
      {body rest : List AccStmt} {stepUpdates : List (Nat × LinExpr)}
      {env envB env1 : Nat → Int} {mem memB mem1 : Mem}
      (hg : guard.holds env) :
      SafeExec spans body env mem envB memB →
      SafeExec spans (.whileLoop guard inv variant body stepUpdates :: rest)
        (applyUpdates envB stepUpdates) memB env1 mem1 →
      SafeExec spans (.whileLoop guard inv variant body stepUpdates :: rest) env mem env1 mem1

/-- Full program safety (`ProgSafe`):
1. Write-footprint disjointness (`FootprintDisjoint` + byte-level `rangesDisjointB`),
2. Bounded termination under `execAccProg`,
3. Every dynamic load/store satisfies `noWrapB`, `inRangeSpanB`, `X86_64CallLinkSem.spanInRanges`,
   and `.rw` permission on stores (`SafeExec`),
4. Caller-memory frame preservation (`NobleMemSem.memFramePreserved mem0 mem1 (rwMemRanges prog.spans)`). -/
def ProgSafe (prog : AccProg) (_L : RegionLayout) (env0 : Nat → Int) (mem0 : Mem) : Prop :=
  FootprintDisjoint prog.spans ∧
  (∀ (i j : Nat) (hi : i < prog.spans.length) (hj : j < prog.spans.length),
    i ≠ j → (prog.spans[i].perm = .rw ∨ prog.spans[j].perm = .rw) →
    rangesDisjointB prog.spans[i].memRange prog.spans[j].memRange = true) ∧
  (∃ fuel env1 mem1,
    execAccProg fuel prog env0 mem0 = some (env1, mem1) ∧
    SafeExec prog.spans prog.body env0 mem0 env1 mem1 ∧
    memFramePreserved mem0 mem1 (rwMemRanges prog.spans))

private theorem execAccStmts_mono (spans : List OwnedSpan) (stmts : List AccStmt)
    (env : Nat → Int) (mem : Mem) (res : (Nat → Int) × Mem) :
    ∀ f1 f2, f1 ≤ f2 →
      execAccStmts f1 spans stmts env mem = some res →
      execAccStmts f2 spans stmts env mem = some res := by
  intro f1
  induction f1 generalizing stmts env mem res with
  | zero =>
    intro f2 _ h
    cases stmts with
    | nil =>
      simp only [execAccStmts] at h ⊢
      exact h
    | cons _ _ =>
      simp [execAccStmts] at h
  | succ f1' ih =>
    intro f2 hle h
    cases f2 with
    | zero => omega
    | succ f2' =>
      have hle' : f1' ≤ f2' := by omega
      cases stmts with
      | nil => simpa [execAccStmts] using h
      | cons stmt rest =>
        cases stmt with
        | assignLin dst expr =>
          exact ih rest _ _ res f2' hle' h
        | assignAndMask dst src k =>
          simp only [execAccStmts] at h ⊢
          split at h
          · rename_i hk; simp only [hk, ↓reduceIte]; exact ih rest _ _ res f2' hle' h
          · cases h
        | assignU16Diff dst a b =>
          exact ih rest _ _ res f2' hle' h
        | loadSpan dst spanIdx offExpr width =>
          simp only [execAccStmts] at h ⊢
          cases hsp : spans[spanIdx]? with
          | none => simp [hsp] at h
          | some sp =>
            simp only [hsp] at h ⊢
            split at h
            · rename_i hc; simp only [hc, ↓reduceIte]; exact ih rest _ _ res f2' hle' h
            · cases h
        | storeSpan spanIdx offExpr width valVar =>
          simp only [execAccStmts] at h ⊢
          cases hsp : spans[spanIdx]? with
          | none => simp [hsp] at h
          | some sp =>
            simp only [hsp] at h ⊢
            split at h
            · rename_i hc; simp only [hc, ↓reduceIte]; exact ih rest _ _ res f2' hle' h
            · cases h
        | ifBranch cond joinInv thenBody elseBody =>
          simp only [execAccStmts] at h ⊢
          cases hbr : execAccStmts f1' spans (if cond.holds env then thenBody else elseBody) env mem with
          | none => simp [hbr] at h
          | some r1 =>
            simp only [hbr] at h
            rw [ih _ _ _ r1 f2' hle' hbr]
            exact ih rest r1.1 r1.2 res f2' hle' h
        | whileLoop guard inv variant body stepUpdates =>
          simp only [execAccStmts] at h ⊢
          split at h
          · rename_i hg
            simp only [hg, ↓reduceIte]
            cases hb : execAccStmts f1' spans body env mem with
            | none => simp [hb] at h
            | some rB =>
              simp only [hb] at h
              rw [ih body env mem rB f2' hle' hb]
              exact ih (.whileLoop guard inv variant body stepUpdates :: rest)
                (applyUpdates rB.1 stepUpdates) rB.2 res f2' hle' h
          · rename_i hng
            simp only [hng, ↓reduceIte]
            exact ih rest env mem res f2' hle' h

private theorem execAccStmts_append (spans : List OwnedSpan) :
    ∀ f1 f2 s1 s2 env0 mem0 envMid memMid env1 mem1,
      execAccStmts f1 spans s1 env0 mem0 = some (envMid, memMid) →
      execAccStmts f2 spans s2 envMid memMid = some (env1, mem1) →
      execAccStmts (f1 + f2) spans (s1 ++ s2) env0 mem0 = some (env1, mem1) := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 s1 s2 env0 mem0 envMid memMid env1 mem1 h1 h2
    cases s1 with
    | nil =>
      simp only [execAccStmts] at h1
      injection h1 with hpair
      cases hpair
      simpa using h2
    | cons _ _ =>
      simp [execAccStmts] at h1
  | succ f1' ih =>
    intro f2 s1 s2 env0 mem0 envMid memMid env1 mem1 h1 h2
    cases s1 with
    | nil =>
      simp only [execAccStmts] at h1
      injection h1 with hpair
      cases hpair
      exact execAccStmts_mono spans s2 env0 mem0 (env1, mem1) f2 (f1' + 1 + f2) (by omega) h2
    | cons stmt rest =>
      have hsucc : f1' + 1 + f2 = (f1' + f2) + 1 := by omega
      rw [hsucc, List.cons_append]
      cases stmt with
      | assignLin dst expr =>
        exact ih f2 rest s2 _ _ envMid memMid env1 mem1 h1 h2
      | assignAndMask dst src k =>
        simp only [execAccStmts] at h1 ⊢
        split at h1
        · rename_i hk; simp only [hk, ↓reduceIte]; exact ih f2 rest s2 _ _ envMid memMid env1 mem1 h1 h2
        · cases h1
      | assignU16Diff dst a b =>
        exact ih f2 rest s2 _ _ envMid memMid env1 mem1 h1 h2
      | loadSpan dst spanIdx offExpr width =>
        simp only [execAccStmts] at h1 ⊢
        cases hsp : spans[spanIdx]? with
        | none => simp [hsp] at h1
        | some sp =>
          simp only [hsp] at h1 ⊢
          split at h1
          · rename_i hc; simp only [hc, ↓reduceIte]; exact ih f2 rest s2 _ _ envMid memMid env1 mem1 h1 h2
          · cases h1
      | storeSpan spanIdx offExpr width valVar =>
        simp only [execAccStmts] at h1 ⊢
        cases hsp : spans[spanIdx]? with
        | none => simp [hsp] at h1
        | some sp =>
          simp only [hsp] at h1 ⊢
          split at h1
          · rename_i hc; simp only [hc, ↓reduceIte]; exact ih f2 rest s2 _ _ envMid memMid env1 mem1 h1 h2
          · cases h1
      | ifBranch cond joinInv thenBody elseBody =>
        simp only [execAccStmts] at h1 ⊢
        cases hbr : execAccStmts f1' spans (if cond.holds env0 then thenBody else elseBody) env0 mem0 with
        | none => simp [hbr] at h1
        | some rB =>
          simp only [hbr] at h1
          rw [execAccStmts_mono spans _ env0 mem0 rB f1' (f1' + f2) (by omega) hbr]
          exact ih f2 rest s2 rB.1 rB.2 envMid memMid env1 mem1 h1 h2
      | whileLoop guard inv variant body stepUpdates =>
        simp only [execAccStmts] at h1 ⊢
        split at h1
        · rename_i hg
          simp only [hg, ↓reduceIte]
          cases hb : execAccStmts f1' spans body env0 mem0 with
          | none => simp [hb] at h1
          | some rB =>
            simp only [hb] at h1
            rw [execAccStmts_mono spans body env0 mem0 rB f1' (f1' + f2) (by omega) hb]
            have hrec := ih f2 (.whileLoop guard inv variant body stepUpdates :: rest) s2
              (applyUpdates rB.1 stepUpdates) rB.2 envMid memMid env1 mem1 h1 h2
            simpa [List.cons_append] using hrec
        · rename_i hng
          simp only [hng, ↓reduceIte]
          exact ih f2 rest s2 env0 mem0 envMid memMid env1 mem1 h1 h2

private theorem applyUpdates_unwritten (env : Nat → Int) (ups : List (Nat × LinExpr)) (v : Nat)
    (h : updatesWriteVar v ups = false) :
    applyUpdates env ups v = env v := by
  unfold applyUpdates
  suffices lookupUpdate ups v = none by rw [this]
  induction ups with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨u, e⟩
    simp only [updatesWriteVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [lookupUpdate, beq_false_of_ne h.1, Bool.false_eq_true, ↓reduceIte]
    exact ih h.2

private theorem execAccStmts_preserves_unwritten (spans : List OwnedSpan) (v : Nat) :
    ∀ fuel stmts env mem env1 mem1,
      stmtsWriteVar v stmts = false →
      execAccStmts fuel spans stmts env mem = some (env1, mem1) →
      env1 v = env v := by
  intro fuel
  induction fuel with
  | zero =>
    intro stmts env mem env1 mem1 _ hex
    cases stmts with
    | nil =>
      simp only [execAccStmts] at hex; injection hex with hp; cases hp; rfl
    | cons _ _ => simp [execAccStmts] at hex
  | succ f' ih =>
    intro stmts env mem env1 mem1 hnw hex
    cases stmts with
    | nil =>
      simp only [execAccStmts] at hex; injection hex with hp; cases hp; rfl
    | cons stmt rest =>
      simp only [stmtsWriteVar, Bool.or_eq_false_iff] at hnw
      rcases hnw with ⟨hsNw, hrNw⟩
      cases stmt with
      | assignLin dst expr =>
        simp only [stmtWritesVar, beq_eq_false_iff_ne] at hsNw
        have hstep := ih rest (updateEnv env dst (expr.eval env)) mem env1 mem1 hrNw hex
        rw [hstep]; simp [updateEnv, Ne.symm hsNw]
      | assignAndMask dst src k =>
        simp only [stmtWritesVar, beq_eq_false_iff_ne] at hsNw
        simp only [execAccStmts] at hex
        split at hex
        · have hstep := ih rest _ mem env1 mem1 hrNw hex
          rw [hstep]; simp [updateEnv, Ne.symm hsNw]
        · cases hex
      | assignU16Diff dst a b =>
        simp only [stmtWritesVar, beq_eq_false_iff_ne] at hsNw
        have hstep := ih rest _ mem env1 mem1 hrNw hex
        rw [hstep]; simp [updateEnv, Ne.symm hsNw]
      | loadSpan dst spanIdx offExpr width =>
        simp only [stmtWritesVar, beq_eq_false_iff_ne] at hsNw
        simp only [execAccStmts] at hex
        cases hsp : spans[spanIdx]? with
        | none => simp [hsp] at hex
        | some sp =>
          simp only [hsp] at hex
          split at hex
          · have hstep := ih rest _ mem env1 mem1 hrNw hex
            rw [hstep]; simp [updateEnv, Ne.symm hsNw]
          · cases hex
      | storeSpan spanIdx offExpr width valVar =>
        simp only [execAccStmts] at hex
        cases hsp : spans[spanIdx]? with
        | none => simp [hsp] at hex
        | some sp =>
          simp only [hsp] at hex
          split at hex
          · exact ih rest env _ env1 mem1 hrNw hex
          · cases hex
      | ifBranch cond joinInv thenBody elseBody =>
        simp only [stmtWritesVar, Bool.or_eq_false_iff] at hsNw
        simp only [execAccStmts] at hex
        cases hbr : execAccStmts f' spans (if cond.holds env then thenBody else elseBody) env mem with
        | none => simp [hbr] at hex
        | some rB =>
          simp only [hbr] at hex
          have hbrNw : stmtsWriteVar v (if cond.holds env then thenBody else elseBody) = false := by
            by_cases hc : cond.holds env
            · simp [hc, hsNw.1]
            · simp [hc, hsNw.2]
          have h1 := ih _ env mem rB.1 rB.2 hbrNw hbr
          have h2 := ih rest rB.1 rB.2 env1 mem1 hrNw hex
          rw [h2, h1]
      | whileLoop guard inv variant body stepUpdates =>
        simp only [stmtWritesVar, Bool.or_eq_false_iff] at hsNw
        simp only [execAccStmts] at hex
        split at hex
        · cases hb : execAccStmts f' spans body env mem with
          | none => simp [hb] at hex
          | some rB =>
            simp only [hb] at hex
            have h1 := ih body env mem rB.1 rB.2 hsNw.1 hb
            have hloopNw : stmtsWriteVar v (.whileLoop guard inv variant body stepUpdates :: rest) = false := by
              simp [stmtsWriteVar, stmtWritesVar, hsNw.1, hsNw.2, hrNw]
            have h2 := ih (.whileLoop guard inv variant body stepUpdates :: rest)
              (applyUpdates rB.1 stepUpdates) rB.2 env1 mem1 hloopNw hex
            rw [h2, applyUpdates_unwritten rB.1 stepUpdates v hsNw.2, h1]
        · exact ih rest env mem env1 mem1 hrNw hex

private theorem evalTerms_unwritten_eq (spans : List OwnedSpan) (fuel : Nat)
    (stmts : List AccStmt) (env env1 : Nat → Int) (mem mem1 : Mem)
    (hex : execAccStmts fuel spans stmts env mem = some (env1, mem1))
    (ts : List (Nat × Int)) (hu : termsUnwritten stmts ts = true) :
    evalTerms env1 ts = evalTerms env ts := by
  induction ts with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨v, c⟩
    simp only [termsUnwritten, Bool.and_eq_true, Bool.not_eq_true'] at hu
    have hv := execAccStmts_preserves_unwritten spans v fuel stmts env mem env1 mem1 hu.1 hex
    simp only [evalTerms, hv, ih hu.2]

private theorem expr_unwritten_eq (spans : List OwnedSpan) (fuel : Nat)
    (stmts : List AccStmt) (env env1 : Nat → Int) (mem mem1 : Mem)
    (hex : execAccStmts fuel spans stmts env mem = some (env1, mem1))
    (e : LinExpr) (hu : exprUnwritten stmts e = true) :
    e.eval env1 = e.eval env := by
  simp only [LinExpr.eval, evalTerms_unwritten_eq spans fuel stmts env env1 mem mem1 hex e.coeffs hu]

private theorem readWidth_lt_two_pow (m : Mem) (addr : BitVec 64) (w : Nat)
    (hw : isValidWidth w = true) :
    readWidth m addr w < 2 ^ (8 * w) := by
  unfold isValidWidth at hw
  simp only [Bool.or_eq_true, beq_iff_eq] at hw
  rcases hw with ((rfl | rfl) | rfl) | rfl
  · simp only [readWidth, readU8Zext64, BitVec.zeroExtend, BitVec.toNat_setWidth]
    have := (m addr).toBitVec.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    exact this
  · exact (readU16 m addr).isLt
  · exact (readU32 m addr).isLt
  · exact (readU64 m addr).isLt

private theorem isValidWidth_pos (w : Nat) (hw : isValidWidth w = true) : 0 < w := by
  unfold isValidWidth at hw
  simp only [Bool.or_eq_true, beq_iff_eq] at hw
  rcases hw with ((rfl | rfl) | rfl) | rfl <;> omega

private theorem spanInRanges_of_mem_span (L : RegionLayout) (spans : List OwnedSpan)
    (sp : OwnedSpan) (hmem : sp ∈ spans) (hfit : spanFitsLayout L sp)
    (off w : Nat) (hw : 0 < w) (hbound : off + w ≤ sp.len) :
    noWrapB (sp.base + BitVec.ofNat 64 (sp.off + off), BitVec.ofNat 64 w) = true ∧
    inRangeSpanB (sp.base + BitVec.ofNat 64 (sp.off + off)) w sp.memRange = true ∧
    spanInRanges (sp.base + BitVec.ofNat 64 (sp.off + off)) (BitVec.ofNat 64 w) (spans.map OwnedSpan.memRange) := by
  rcases elem_span_inRanges L sp hfit off w hw hbound with ⟨hnw, hin, _⟩
  rcases hfit with ⟨_, _, hlen⟩
  have hr2 := (L.rangeOf sp.region).2.isLt
  refine ⟨hnw, hin, hnw, Or.inr ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact inAnyRangeSpanB_of_mem (List.mem_map.mpr ⟨sp, hmem, rfl⟩) hin

private theorem safeExec_append (spans : List OwnedSpan)
    (s1 s2 : List AccStmt) (env0 env1 env2 : Nat → Int) (mem0 mem1 mem2 : Mem)
    (h1 : SafeExec spans s1 env0 mem0 env1 mem1)
    (h2 : SafeExec spans s2 env1 mem1 env2 mem2) :
    SafeExec spans (s1 ++ s2) env0 mem0 env2 mem2 := by
  induction h1 with
  | nil _ _ => exact h2
  | assignLin _ ih => exact .assignLin (ih h2)
  | assignAndMask hk _ ih => exact .assignAndMask hk (ih h2)
  | assignU16Diff _ ih => exact .assignU16Diff (ih h2)
  | loadSpan hsp hw hoff0 hbound hnw hin hsr _ ih =>
    exact .loadSpan hsp hw hoff0 hbound hnw hin hsr (ih h2)
  | storeSpan hsp hperm hw hoff0 hbound hnw hin hsr _ ih =>
    exact .storeSpan hsp hperm hw hoff0 hbound hnw hin hsr (ih h2)
  | ifThen hc hbr _ _ ih => exact .ifThen hc hbr (ih h2)
  | ifElse hc hbr _ _ ih => exact .ifElse hc hbr (ih h2)
  | whileExit hg _ ih => exact .whileExit hg (ih h2)
  | whileStep hg hbody _ _ ih => exact .whileStep hg hbody (ih h2)

mutual
/-- Combined soundness of `checkStmtDiag` and `checkStmtsDiag`:
every accepted statement / statement list terminates in finite fuel with a safe execution
trace (`SafeExec`), establishes the post-context constraints, and preserves caller memory
outside `rwMemRanges spans`. -/
private theorem checkStmtDiag_sound (L : RegionLayout) (spans : List OwnedSpan)
    (hfits : ∀ s ∈ spans, spanFitsLayout L s)
    (stepIdx : Nat) (ctx ctx' : List LinConstraint) (stmt : AccStmt) (hint : StmtHint)
    (hok : checkStmtDiag spans stepIdx ctx stmt hint = .ok ctx')
    (env0 : Nat → Int) (mem0 : Mem) (hctx : ∀ c ∈ ctx, c.holds env0) :
    ∃ fuel env1 mem1,
      execAccStmts fuel spans [stmt] env0 mem0 = some (env1, mem1) ∧
      SafeExec spans [stmt] env0 mem0 env1 mem1 ∧
      (∀ c ∈ ctx', c.holds env1) ∧
      memFramePreserved mem0 mem1 (rwMemRanges spans) := by
  match stmt with
  | .assignLin dst expr =>
    unfold checkStmtDiag at hok
    split at hok
    · cases hok
    · rename_i hfresh
      injection hok with hctxEq
      subst hctxEq
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hfresh
      let env1 := updateEnv env0 dst (expr.eval env0)
      have hExprEq : expr.eval env1 = expr.eval env0 := by
        simp only [LinExpr.eval, env1, evalTerms_updateEnv_fresh env0 dst _ expr.coeffs hfresh.2]
      have hDstEq : (linVar dst).eval env1 = expr.eval env0 := by
        simp only [linVar, LinExpr.eval, evalTerms, env1, updateEnv, ↓reduceIte]
        omega
      refine ⟨1, env1, mem0, rfl, .assignLin (.nil _ _), ?_, memFramePreserved_refl _ _⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · simp only [LinConstraint.holds, linSub_eval, hDstEq, hExprEq]; omega
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · simp only [LinConstraint.holds, linSub_eval, hDstEq, hExprEq]; omega
        · exact ctx_holds_updateEnv_fresh env0 dst _ ctx hfresh.1 hctx c hc2
  | .assignAndMask dst src k =>
    unfold checkStmtDiag at hok
    split at hok
    · cases hok
    · rename_i hfresh
      split at hok
      · cases hok
      · rename_i hkNot
        injection hok with hctxEq
        subst hctxEq
        have hf : ctxMentionsVar dst ctx = false := by cases h : ctxMentionsVar dst ctx <;> simp_all
        have hk : k < 64 := by
          by_cases hkl : k < 64
          · exact hkl
          · exfalso; exact hkNot (by simp [hkl])
        let v : Int := (((env0 src).toNat &&& (2 ^ k - 1) : Nat) : Int)
        let env1 := updateEnv env0 dst v
        have hlt := and_mask_pow2_lt_nat (env0 src).toNat k
        have hposK : 0 < 2 ^ k := Nat.two_pow_pos k
        have hDstEq : (linVar dst).eval env1 = v := by
          simp only [linVar, LinExpr.eval, evalTerms, env1, updateEnv, ↓reduceIte]; omega
        refine ⟨1, env1, mem0, by simp [execAccStmts, hk, env1, v],
          .assignAndMask hk (.nil _ _), ?_, memFramePreserved_refl _ _⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc1
        · simp only [LinConstraint.holds, linNeg_eval, hDstEq, v]; omega
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · simp only [LinConstraint.holds, hDstEq, v]; omega
          · exact ctx_holds_updateEnv_fresh env0 dst v ctx hf hctx c hc2
  | .assignU16Diff dst a b =>
    unfold checkStmtDiag at hok
    split at hok
    · cases hok
    · rename_i hfresh
      injection hok with hctxEq
      subst hctxEq
      have hf : ctxMentionsVar dst ctx = false := by cases h : ctxMentionsVar dst ctx <;> simp_all
      let v : Int := ((BitVec.ofNat 16 (env0 a).toNat - BitVec.ofNat 16 (env0 b).toNat).toNat : Int)
      let env1 := updateEnv env0 dst v
      have hlt := u16_wrap_diff_lt (BitVec.ofNat 16 (env0 a).toNat) (BitVec.ofNat 16 (env0 b).toNat)
      have hDstEq : (linVar dst).eval env1 = v := by
        simp only [linVar, LinExpr.eval, evalTerms, env1, updateEnv, ↓reduceIte]; omega
      refine ⟨1, env1, mem0, rfl, .assignU16Diff (.nil _ _), ?_, memFramePreserved_refl _ _⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · simp only [LinConstraint.holds, linNeg_eval, hDstEq, v]; omega
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · simp only [LinConstraint.holds, hDstEq, v]; omega
        · exact ctx_holds_updateEnv_fresh env0 dst v ctx hf hctx c hc2
  | .loadSpan dst spanIdx offExpr width =>
    unfold checkStmtDiag at hok
    split at hok
    · cases hok
    · rename_i hfresh
      split at hok
      · cases hok
      · rename_i hwNot
        have hf : ctxMentionsVar dst ctx = false := by cases h : ctxMentionsVar dst ctx <;> simp_all
        have hw : isValidWidth width = true := by cases h : isValidWidth width <;> simp_all
        cases hsp : spans[spanIdx]? with
        | none => simp [hsp] at hok
        | some sp =>
          simp only [hsp] at hok
          split at hok
          · cases hok
          · rename_i hnwNot
            have hnw : sp.noWrap = true := by cases h : sp.noWrap <;> simp_all
            split at hok
            · cases hok
            · cases hint with
              | bounds certLo certHi =>
                simp only at hok
                split at hok
                · cases hok
                · rename_i hloNot
                  split at hok
                  · cases hok
                  · rename_i hhiNot
                    injection hok with hctxEq
                    subst hctxEq
                    have hloOk : checkFarkasCert ctx (loBoundConstraint offExpr) certLo = true := by
                      cases h : checkFarkasCert ctx (loBoundConstraint offExpr) certLo <;> simp_all
                    have hhiOk : checkFarkasCert ctx (hiBoundConstraint offExpr width sp.len) certHi = true := by
                      cases h : checkFarkasCert ctx (hiBoundConstraint offExpr width sp.len) certHi <;> simp_all
                    have hloHold := checkFarkasCert_sound ctx _ certLo hloOk env0 hctx
                    have hhiHold := checkFarkasCert_sound ctx _ certHi hhiOk env0 hctx
                    simp only [loBoundConstraint, hiBoundConstraint, LinConstraint.holds, linNeg_eval] at hloHold hhiHold
                    have hoff0 : 0 ≤ offExpr.eval env0 := by omega
                    have hbound : offExpr.eval env0 + (width : Int) ≤ (sp.len : Int) := by omega
                    have hspMem : sp ∈ spans := by
                      rcases List.getElem?_eq_some_iff.mp hsp with ⟨hi, rfl⟩
                      exact List.getElem_mem hi
                    have hfit := hfits sp hspMem
                    rcases spanInRanges_of_mem_span L spans sp hspMem hfit
                        (offExpr.eval env0).toNat width (isValidWidth_pos width hw) (by omega) with
                      ⟨haddrNw, haddrIn, haddrSr⟩
                    let addr := sp.base + BitVec.ofNat 64 (sp.off + (offExpr.eval env0).toNat)
                    let val := readWidth mem0 addr width
                    let env1 := updateEnv env0 dst (val : Int)
                    have hvalLt := readWidth_lt_two_pow mem0 addr width hw
                    have hposPow : 0 < 2 ^ (8 * width) := Nat.two_pow_pos _
                    have hDstEq : (linVar dst).eval env1 = (val : Int) := by
                      simp only [linVar, LinExpr.eval, evalTerms, env1, updateEnv, ↓reduceIte]; omega
                    refine ⟨1, env1, mem0, ?_,
                      .loadSpan hsp hw hoff0 hbound haddrNw haddrIn haddrSr (.nil _ _),
                      ?_, memFramePreserved_refl _ _⟩
                    · simp only [execAccStmts, hsp, hw, Bool.true_and]
                      have hcond : decide (0 ≤ offExpr.eval env0 ∧
                          offExpr.eval env0 + (width : Int) ≤ (sp.len : Int) ∧
                          sp.noWrap = true) = true := decide_eq_true ⟨hoff0, hbound, hnw⟩
                      simp only [hcond, ↓reduceIte]
                      rfl
                    · intro c hc
                      rcases List.mem_cons.mp hc with rfl | hc1
                      · simp only [LinConstraint.holds, linNeg_eval, hDstEq]; omega
                      · rcases List.mem_cons.mp hc1 with rfl | hc2
                        · simp only [LinConstraint.holds, hDstEq]; omega
                        · exact ctx_holds_updateEnv_fresh env0 dst (val : Int) ctx hf hctx c hc2
              | none => simp at hok
              | branch _ _ _ _ => simp at hok
              | loop _ _ _ _ _ => simp at hok
  | .storeSpan spanIdx offExpr width valVar =>
    unfold checkStmtDiag at hok
    split at hok
    · cases hok
    · rename_i hwNot
      have hw : isValidWidth width = true := by cases h : isValidWidth width <;> simp_all
      cases hsp : spans[spanIdx]? with
      | none => simp [hsp] at hok
      | some sp =>
        simp only [hsp] at hok
        split at hok
        · cases hok
        · rename_i hnwNot
          have hnw : sp.noWrap = true := by cases h : sp.noWrap <;> simp_all
          split at hok
          · cases hok
          · rename_i hpermNot
            have hperm : sp.perm = .rw := by
              cases hp : sp.perm
              · simp [hp] at hpermNot
              · rfl
            split at hok
            · cases hok
            · cases hint with
              | bounds certLo certHi =>
                simp only at hok
                split at hok
                · cases hok
                · rename_i hloNot
                  split at hok
                  · cases hok
                  · rename_i hhiNot
                    injection hok with hctxEq
                    subst hctxEq
                    have hloOk : checkFarkasCert ctx (loBoundConstraint offExpr) certLo = true := by
                      cases h : checkFarkasCert ctx (loBoundConstraint offExpr) certLo <;> simp_all
                    have hhiOk : checkFarkasCert ctx (hiBoundConstraint offExpr width sp.len) certHi = true := by
                      cases h : checkFarkasCert ctx (hiBoundConstraint offExpr width sp.len) certHi <;> simp_all
                    have hloHold := checkFarkasCert_sound ctx _ certLo hloOk env0 hctx
                    have hhiHold := checkFarkasCert_sound ctx _ certHi hhiOk env0 hctx
                    simp only [loBoundConstraint, hiBoundConstraint, LinConstraint.holds, linNeg_eval] at hloHold hhiHold
                    have hoff0 : 0 ≤ offExpr.eval env0 := by omega
                    have hbound : offExpr.eval env0 + (width : Int) ≤ (sp.len : Int) := by omega
                    have hspMem : sp ∈ spans := by
                      rcases List.getElem?_eq_some_iff.mp hsp with ⟨hi, rfl⟩
                      exact List.getElem_mem hi
                    have hfit := hfits sp hspMem
                    rcases spanInRanges_of_mem_span L spans sp hspMem hfit
                        (offExpr.eval env0).toNat width (isValidWidth_pos width hw) (by omega) with
                      ⟨haddrNw, haddrIn, haddrSr⟩
                    let addr := sp.base + BitVec.ofNat 64 (sp.off + (offExpr.eval env0).toNat)
                    let mem1 := writeWidth mem0 addr width (env0 valVar).toNat
                    have hframe := span_writeWidth_preserves_frame L spans sp hspMem hfit hperm
                      (offExpr.eval env0).toNat width (env0 valVar).toNat (by omega) mem0 mem0
                      (memFramePreserved_refl _ _)
                    refine ⟨1, env0, mem1, ?_,
                      .storeSpan hsp hperm hw hoff0 hbound haddrNw haddrIn haddrSr (.nil _ _),
                      hctx, hframe⟩
                    simp only [execAccStmts, hsp, hw, Bool.true_and]
                    have hcond : decide (sp.perm = .rw ∧ 0 ≤ offExpr.eval env0 ∧
                        offExpr.eval env0 + (width : Int) ≤ (sp.len : Int) ∧
                        sp.noWrap = true) = true := decide_eq_true ⟨hperm, hoff0, hbound, hnw⟩
                    simp only [hcond, ↓reduceIte]
                    rfl
              | none => simp at hok
              | branch _ _ _ _ => simp at hok
              | loop _ _ _ _ _ => simp at hok
  | .ifBranch cond joinInv thenBody elseBody =>
    unfold checkStmtDiag at hok
    cases hint with
    | branch thenHints elseHints thenJoinCerts elseJoinCerts =>
      simp only at hok
      cases hThen : checkStmtsDiag spans (stepIdx + 1) (cond :: ctx) thenBody thenHints with
      | error d => simp [hThen] at hok
      | ok thenPost =>
        simp only [hThen] at hok
        cases hTJ : checkCertList thenPost 0 joinInv thenJoinCerts with
        | some j => simp [hTJ] at hok
        | none =>
          simp only [hTJ] at hok
          cases hElse : checkStmtsDiag spans (stepIdx + 1) (negateConstraint cond :: ctx) elseBody elseHints with
          | error d => simp [hElse] at hok
          | ok elsePost =>
            simp only [hElse] at hok
            cases hEJ : checkCertList elsePost 0 joinInv elseJoinCerts with
            | some j => simp [hEJ] at hok
            | none =>
              simp only [hEJ] at hok
              injection hok with hctxEq
              subst hctxEq
              by_cases hc : cond.holds env0
              · have hthenCtx : ∀ c ∈ cond :: ctx, c.holds env0 := by
                  intro c hcm; rcases List.mem_cons.mp hcm with rfl | ht; exact hc; exact hctx c ht
                rcases checkStmtsDiag_sound L spans hfits (stepIdx + 1) (cond :: ctx) thenPost
                    thenBody thenHints hThen env0 mem0 hthenCtx with
                  ⟨fT, env1, mem1, hexT, hsafeT, hpostT, hfrT⟩
                refine ⟨fT + 1, env1, mem1, ?_, .ifThen hc hsafeT (.nil _ _),
                  checkCertList_sound thenPost 0 joinInv thenJoinCerts hTJ env1 hpostT, hfrT⟩
                simp [execAccStmts, hc, hexT]
              · have helseCtx : ∀ c ∈ negateConstraint cond :: ctx, c.holds env0 := by
                  intro c hcm
                  rcases List.mem_cons.mp hcm with rfl | ht
                  · exact negateConstraint_holds_of_not env0 cond hc
                  · exact hctx c ht
                rcases checkStmtsDiag_sound L spans hfits (stepIdx + 1) (negateConstraint cond :: ctx) elsePost
                    elseBody elseHints hElse env0 mem0 helseCtx with
                  ⟨fE, env1, mem1, hexE, hsafeE, hpostE, hfrE⟩
                refine ⟨fE + 1, env1, mem1, ?_, .ifElse hc hsafeE (.nil _ _),
                  checkCertList_sound elsePost 0 joinInv elseJoinCerts hEJ env1 hpostE, hfrE⟩
                simp [execAccStmts, hc, hexE]
    | none => simp at hok
    | bounds _ _ => simp at hok
    | loop _ _ _ _ _ => simp at hok
  | .whileLoop guard inv variant body stepUpdates =>
    unfold checkStmtDiag at hok
    cases hint with
    | loop entryCerts varNonNegCert varDecCert preserveCerts bodyHints =>
      simp only at hok
      split at hok
      · cases hok
      · rename_i hunwNot
        have hunw : exprUnwritten body variant = true := by
          cases h : exprUnwritten body variant <;> simp_all
        cases hEntry : checkCertList ctx 0 inv entryCerts with
        | some j => simp [hEntry] at hok
        | none =>
          simp only [hEntry] at hok
          split at hok
          · cases hok
          · rename_i hvnNot
            have hvnOk : checkFarkasCert (guard :: inv) ⟨linNeg variant, 0⟩ varNonNegCert = true := by
              cases h : checkFarkasCert (guard :: inv) ⟨linNeg variant, 0⟩ varNonNegCert <;> simp_all
            cases hBody : checkStmtsDiag spans (stepIdx + 1) (guard :: inv) body bodyHints with
            | error d => simp [hBody] at hok
            | ok bodyPost =>
              simp only [hBody] at hok
              split at hok
              · cases hok
              · rename_i hvdNot
                have hvdOk : checkFarkasCert bodyPost ⟨linSub (substExpr stepUpdates variant) variant, -1⟩ varDecCert = true := by
                  cases h : checkFarkasCert bodyPost ⟨linSub (substExpr stepUpdates variant) variant, -1⟩ varDecCert <;> simp_all
                cases hPres : checkCertList bodyPost 0 (inv.map (substConstraint stepUpdates)) preserveCerts with
                | some j => simp [hPres] at hok
                | none =>
                  simp only [hPres] at hok
                  injection hok with hctxEq
                  subst hctxEq
                  have hInv0 : ∀ c ∈ inv, c.holds env0 :=
                    checkCertList_sound ctx 0 inv entryCerts hEntry env0 hctx
                  have hLoopRec : ∀ (n : Nat) (e : Nat → Int) (m : Mem),
                      (∀ c ∈ inv, c.holds e) →
                      variant.eval e ≤ (n : Int) →
                      ∃ fuel e1 m1,
                        execAccStmts fuel spans [.whileLoop guard inv variant body stepUpdates] e m = some (e1, m1) ∧
                        SafeExec spans [.whileLoop guard inv variant body stepUpdates] e m e1 m1 ∧
                        (∀ c ∈ negateConstraint guard :: inv, c.holds e1) ∧
                        memFramePreserved m m1 (rwMemRanges spans) := by
                    intro n
                    induction n with
                    | zero =>
                      intro e m hInv hVarLe
                      by_cases hg : guard.holds e
                      · have hLC : ∀ c ∈ guard :: inv, c.holds e := by
                          intro c hc; rcases List.mem_cons.mp hc with rfl | ht; exact hg; exact hInv c ht
                        have hNonNeg := checkFarkasCert_sound _ _ varNonNegCert hvnOk e hLC
                        simp only [LinConstraint.holds, linNeg_eval] at hNonNeg
                        rcases checkStmtsDiag_sound L spans hfits (stepIdx + 1) (guard :: inv) bodyPost
                            body bodyHints hBody e m hLC with
                          ⟨fB, eB, mB, hexB, hsafeB, hpostB, hfrB⟩
                        have hVarEq := expr_unwritten_eq spans fB body e eB m mB hexB variant hunw
                        have hDec := checkFarkasCert_sound _ _ varDecCert hvdOk eB hpostB
                        simp only [LinConstraint.holds, linSub_eval, substExpr_eval] at hDec
                        have hPresHold := checkCertList_sound bodyPost 0 (inv.map (substConstraint stepUpdates))
                          preserveCerts hPres eB hpostB
                        have hInvNext : ∀ c ∈ inv, c.holds (applyUpdates eB stepUpdates) := by
                          intro c hc
                          exact (substConstraint_holds eB stepUpdates c).mp
                            (hPresHold _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
                        have hNextNotGuard : ¬ guard.holds (applyUpdates eB stepUpdates) := by
                          intro hgNext
                          have hLC2 : ∀ c ∈ guard :: inv, c.holds (applyUpdates eB stepUpdates) := by
                            intro c hc; rcases List.mem_cons.mp hc with rfl | ht; exact hgNext; exact hInvNext c ht
                          have hNN2 := checkFarkasCert_sound _ _ varNonNegCert hvnOk _ hLC2
                          simp only [LinConstraint.holds, linNeg_eval] at hNN2
                          omega
                        refine ⟨fB + 2, applyUpdates eB stepUpdates, mB, ?_,
                          .whileStep hg hsafeB (.whileExit hNextNotGuard (.nil _ _)), ?_, hfrB⟩
                        · simp only [execAccStmts, hg, ↓reduceIte]
                          rw [execAccStmts_mono spans body e m (eB, mB) fB (fB + 1) (by omega) hexB]
                          simp [hNextNotGuard]
                        · intro c hc
                          rcases List.mem_cons.mp hc with rfl | ht
                          · exact negateConstraint_holds_of_not _ guard hNextNotGuard
                          · exact hInvNext c ht
                      · refine ⟨1, e, m, ?_, .whileExit hg (.nil _ _), ?_, memFramePreserved_refl _ _⟩
                        · simp [execAccStmts, hg]
                        · intro c hc
                          rcases List.mem_cons.mp hc with rfl | ht
                          · exact negateConstraint_holds_of_not e guard hg
                          · exact hInv c ht
                    | succ n' ihN =>
                      intro e m hInv hVarLe
                      by_cases hg : guard.holds e
                      · have hLC : ∀ c ∈ guard :: inv, c.holds e := by
                          intro c hc; rcases List.mem_cons.mp hc with rfl | ht; exact hg; exact hInv c ht
                        rcases checkStmtsDiag_sound L spans hfits (stepIdx + 1) (guard :: inv) bodyPost
                            body bodyHints hBody e m hLC with
                          ⟨fB, eB, mB, hexB, hsafeB, hpostB, hfrB⟩
                        have hVarEq := expr_unwritten_eq spans fB body e eB m mB hexB variant hunw
                        have hDec := checkFarkasCert_sound _ _ varDecCert hvdOk eB hpostB
                        simp only [LinConstraint.holds, linSub_eval, substExpr_eval] at hDec
                        have hPresHold := checkCertList_sound bodyPost 0 (inv.map (substConstraint stepUpdates))
                          preserveCerts hPres eB hpostB
                        have hInvNext : ∀ c ∈ inv, c.holds (applyUpdates eB stepUpdates) := by
                          intro c hc
                          exact (substConstraint_holds eB stepUpdates c).mp
                            (hPresHold _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
                        have hVarNextLe : variant.eval (applyUpdates eB stepUpdates) ≤ (n' : Int) := by omega
                        rcases ihN (applyUpdates eB stepUpdates) mB hInvNext hVarNextLe with
                          ⟨fTail, e1, m1, hexTail, hsafeTail, hpost1, hfrTail⟩
                        refine ⟨max fB fTail + 1, e1, m1, ?_,
                          .whileStep hg hsafeB hsafeTail, hpost1,
                          memFramePreserved_trans hfrB hfrTail⟩
                        simp only [execAccStmts, hg, ↓reduceIte]
                        rw [execAccStmts_mono spans body e m (eB, mB) fB (max fB fTail) (Nat.le_max_left _ _) hexB]
                        exact execAccStmts_mono spans _ _ mB (e1, m1) fTail (max fB fTail) (Nat.le_max_right _ _) hexTail
                      · refine ⟨1, e, m, ?_, .whileExit hg (.nil _ _), ?_, memFramePreserved_refl _ _⟩
                        · simp [execAccStmts, hg]
                        · intro c hc
                          rcases List.mem_cons.mp hc with rfl | ht
                          · exact negateConstraint_holds_of_not e guard hg
                          · exact hInv c ht
                  exact hLoopRec (variant.eval env0).toNat env0 mem0 hInv0 (by omega)
    | none => simp at hok
    | bounds _ _ => simp at hok
    | branch _ _ _ _ => simp at hok

private theorem checkStmtsDiag_sound (L : RegionLayout) (spans : List OwnedSpan)
    (hfits : ∀ s ∈ spans, spanFitsLayout L s)
    (stepIdx : Nat) (ctx ctx' : List LinConstraint)
    (stmts : List AccStmt) (hints : List StmtHint)
    (hok : checkStmtsDiag spans stepIdx ctx stmts hints = .ok ctx')
    (env0 : Nat → Int) (mem0 : Mem) (hctx : ∀ c ∈ ctx, c.holds env0) :
    ∃ fuel env1 mem1,
      execAccStmts fuel spans stmts env0 mem0 = some (env1, mem1) ∧
      SafeExec spans stmts env0 mem0 env1 mem1 ∧
      (∀ c ∈ ctx', c.holds env1) ∧
      memFramePreserved mem0 mem1 (rwMemRanges spans) := by
  match stmts, hints with
  | [], _ =>
    simp only [checkStmtsDiag] at hok
    injection hok with hEq; subst hEq
    exact ⟨0, env0, mem0, rfl, .nil _ _, hctx, memFramePreserved_refl _ _⟩
  | _ :: _, [] =>
    simp [checkStmtsDiag] at hok
  | s :: rest, h :: hs =>
    unfold checkStmtsDiag at hok
    cases hsOk : checkStmtDiag spans stepIdx ctx s h with
    | error d => simp [hsOk] at hok
    | ok ctxMid =>
      simp only [hsOk] at hok
      rcases checkStmtDiag_sound L spans hfits stepIdx ctx ctxMid s h hsOk env0 mem0 hctx with
        ⟨f1, envMid, memMid, hex1, hsafe1, hctxMid, hfr1⟩
      rcases checkStmtsDiag_sound L spans hfits (stepIdx + 1) ctxMid ctx' rest hs hok envMid memMid hctxMid with
        ⟨f2, env1, mem1, hex2, hsafe2, hctx1, hfr2⟩
      refine ⟨f1 + f2, env1, mem1, ?_, ?_, hctx1, memFramePreserved_trans hfr1 hfr2⟩
      · simpa using execAccStmts_append spans f1 f2 [s] rest env0 mem0 envMid memMid env1 mem1 hex1 hex2
      · simpa using safeExec_append spans [s] rest env0 envMid env1 mem0 memMid mem1 hsafe1 hsafe2
end

/-- Flagship theorem (`checkAccProg_discharges_ProgSafe`):
Any `AccProg` passing the pure reflective `checkAccProg` validator with untrusted
plain-data `hints` satisfies `ProgSafe` for EVERY valid entry state `env0`, `mem0`,
and disjoint `RegionLayout`:
- Write-footprint disjointness (`FootprintDisjoint` + byte-level `rangesDisjointB`),
- Bounds safety, `noWrapB`, and `X86_64CallLinkSem.spanInRanges` at every load/store,
- Caller-memory frame preservation (`memFramePreserved`),
- Bounded loop termination. -/
theorem checkAccProg_discharges_ProgSafe
    (prog : AccProg) (hints : AccHints) (L : RegionLayout)
    (hCheck : checkAccProg prog hints = true)
    (hFits : ∀ s ∈ prog.spans, spanFitsLayout L s)
    (env0 : Nat → Int) (mem0 : Mem)
    (hEntry : ∀ c ∈ prog.entryPre, c.holds env0) :
    ProgSafe prog L env0 mem0 := by
  have hDiag : diagnoseAccProg prog hints = .ok := (diagnoseAccProg_eq_ok_iff prog hints).mpr hCheck
  unfold diagnoseAccProg at hDiag
  split at hDiag
  · cases hDiag
  · rename_i hFootNot
    have hFoot : checkFootprintDisjoint prog.spans = true := by
      cases h : checkFootprintDisjoint prog.spans <;> simp_all
    cases hStmts : checkStmtsDiag prog.spans 0 prog.entryPre prog.body hints.stmtHints with
    | error d => simp [hStmts] at hDiag; cases d <;> cases hDiag
    | ok ctxEnd =>
      have hDisj := checkFootprintDisjoint_sound prog.spans hFoot
      refine ⟨hDisj, ?_, ?_⟩
      · intro i j hi hj hne hperm
        exact spansDisjointPair_to_rangesDisjointB L prog.spans[i] prog.spans[j]
          (hFits _ (List.getElem_mem hi)) (hFits _ (List.getElem_mem hj))
          (hDisj.2 i j hi hj hne hperm)
      · rcases checkStmtsDiag_sound L prog.spans hFits 0 prog.entryPre ctxEnd
            prog.body hints.stmtHints hStmts env0 mem0 hEntry with
          ⟨fuel, env1, mem1, hex, hsafe, _, hfr⟩
        exact ⟨fuel, env1, mem1, hex, hsafe, hfr⟩

/-! ============================================================================
    SECTION 6: Positive Worked Examples & >= 5 Fail-Closed Negative Controls
    ============================================================================ -/

/-- Worked Positive Example 1: Ring-buffer copy loop using `assignAndMask` (`k = 8`, `cap = 256`),
loading from `.ro` span 0 and storing to disjoint `.rw` span 1 for arbitrary data-dependent `n ≤ 256`. -/
def ringBufCopyProg : AccProg :=
  { entryPre :=
      [ ⟨linNeg (linVar 0), 0⟩                  -- 0: 0 <= i
      , ⟨linSub (linVar 0) (linVar 1), 0⟩       -- 1: i <= n
      , ⟨linVar 1, 256⟩                         -- 2: n <= 256
      ]
  , spans :=
      [ ⟨0, 0x10000#64, 0, 256, .ro, true⟩
      , ⟨1, 0x20000#64, 0, 256, .rw, true⟩
      ]
  , body :=
      [ .whileLoop
          ⟨linSub (linVar 0) (linVar 1), -1⟩    -- guard: i < n
          [ ⟨linNeg (linVar 0), 0⟩              -- inv[0]: 0 <= i
          , ⟨linSub (linVar 0) (linVar 1), 0⟩   -- inv[1]: i <= n
          , ⟨linVar 1, 256⟩                     -- inv[2]: n <= 256
          ]
          (linSub (linVar 1) (linVar 0))        -- variant: n - i
          [ .assignAndMask 2 0 8                -- v2 := i &&& 255  (adds 0 <= v2, v2 <= 255)
          , .loadSpan 3 0 (linVar 2) 1          -- v3 := span0[v2]  (adds 0 <= v3, v3 <= 255)
          , .storeSpan 1 (linVar 2) 1 3         -- span1[v2] := v3
          ]
          [(0, ⟨[(0, 1)], 1⟩)]                  -- i := i + 1
      ]
  }

/-- Plain-data AI-proposed Farkas hints certifying `ringBufCopyProg`. -/
def ringBufCopyHints : AccHints :=
  { stmtHints :=
      [ .loop
          [ ⟨[(0, 1)], 1⟩                       -- entry inv[0]: 0 <= i
          , ⟨[(1, 1)], 1⟩                       -- entry inv[1]: i <= n
          , ⟨[(2, 1)], 1⟩                       -- entry inv[2]: n <= 256
          ]
          ⟨[(0, 1)], 1⟩                         -- variantNonNeg: -(n - i) = i - n <= -1 <= 0
          ⟨[], 1⟩                               -- variantDec: (n - (i+1)) - (n - i) = -1 <= -1
          [ ⟨[(5, 1)], 1⟩                       -- preserve inv[0]: -(i+1) <= -i - 1 <= -1 <= 0 (hyp 5 is inv[0])
          , ⟨[(4, 1)], 1⟩                       -- preserve inv[1]: (i+1) - n <= 0 from guard i - n <= -1 (hyp 4)
          , ⟨[(7, 1)], 1⟩                       -- preserve inv[2]: n <= 256 (hyp 7)
          ]
          [ .none                               -- assignAndMask
          , .bounds ⟨[(0, 1)], 1⟩ ⟨[(1, 1)], 1⟩ -- loadSpan: 0 <= v2 (hyp 0), v2 <= 255 (hyp 1)
          , .bounds ⟨[(2, 1)], 1⟩ ⟨[(3, 1)], 1⟩ -- storeSpan: 0 <= v2 (hyp 2), v2 <= 255 (hyp 3)
          ]
      ]
  }

/-- `ringBufCopyProg` is certified purely by kernel `rfl` via `checkAccProg_discharges_ProgSafe`! -/
theorem ringBufCopyProg_safe (L : RegionLayout)
    (hFits : ∀ s ∈ ringBufCopyProg.spans, spanFitsLayout L s)
    (env0 : Nat → Int) (mem0 : Mem)
    (hEntry : ∀ c ∈ ringBufCopyProg.entryPre, c.holds env0) :
    ProgSafe ringBufCopyProg L env0 mem0 :=
  checkAccProg_discharges_ProgSafe ringBufCopyProg ringBufCopyHints L rfl hFits env0 mem0 hEntry

/-- Worked Positive Example 2: VirtIO `u16` ring drain step using `assignU16Diff` + `ifBranch`
+ `assignAndMask` (`k = 8`, 256 entries × 8 bytes = 2048 B used ring) + `loadSpan` (width 8). -/
def virtioDrainProg : AccProg :=
  { entryPre :=
      [ ⟨linNeg (linVar 0), 0⟩                  -- 0: 0 <= usedIdx
      , ⟨linNeg (linVar 1), 0⟩                  -- 1: 0 <= availIdx
      ]
  , spans :=
      [ ⟨0, 0x30000#64, 0, 2048, .ro, true⟩     -- 256 * 8B used-ring entries
      , ⟨1, 0x40000#64, 0, 8, .rw, true⟩        -- 8B output slot
      ]
  , body :=
      [ .assignU16Diff 2 0 1                    -- v2 := (usedIdx - availIdx) mod 65536
      , .assignAndMask 3 1 8                    -- v3 := availIdx &&& 255 (0 <= v3 <= 255)
      , .assignLin 4 ⟨[(3, 8)], 0⟩              -- v4 := 8 * v3 (0 <= v4 <= 2040)
      , .loadSpan 5 0 (linVar 4) 8              -- v5 := usedRing[v4 .. v4+8]
      , .storeSpan 1 (linConst 0) 8 5           -- out[0..8] := v5
      ]
  }

def virtioDrainHints : AccHints :=
  { stmtHints :=
      [ .none                                   -- assignU16Diff
      , .none                                   -- assignAndMask
      , .none                                   -- assignLin (ctx: 0: v4-8*v3<=0, 1: 8*v3-v4<=0, 2: -v3<=0, 3: v3<=255)
      , .bounds ⟨[(1, 1), (2, 8)], 1⟩ ⟨[(0, 1), (3, 8)], 1⟩
      , .bounds ⟨[], 1⟩ ⟨[], 1⟩
      ]
  }

/-- `virtioDrainProg` is certified purely by kernel `rfl` via `checkAccProg_discharges_ProgSafe`! -/
theorem virtioDrainProg_safe (L : RegionLayout)
    (hFits : ∀ s ∈ virtioDrainProg.spans, spanFitsLayout L s)
    (env0 : Nat → Int) (mem0 : Mem)
    (hEntry : ∀ c ∈ virtioDrainProg.entryPre, c.holds env0) :
    ProgSafe virtioDrainProg L env0 mem0 :=
  checkAccProg_discharges_ProgSafe virtioDrainProg virtioDrainHints L rfl hFits env0 mem0 hEntry

/-! ### Mandatory Fail-Closed Negative Controls (6 Proved in Pure Lean) -/

/-- Negative Control 1: Overlapping `rw` borrows (both direct `rw`/`rw` overlap AND
subtle `ro [0, 64)`, `ro [8, 16)`, `rw [32, 48)` overlap) are statically rejected by
`checkFootprintDisjoint` and `diagnoseAccProg` (`.refuted`). -/
theorem overlapping_rw_borrow_rejected :
    let directOverlap : List OwnedSpan :=
      [ ⟨0, 0x10000#64, 0, 32, .rw, true⟩
      , ⟨0, 0x10000#64, 16, 32, .rw, true⟩
      ]
    let nestedRoRwOverlap : List OwnedSpan :=
      [ ⟨0, 0x10000#64, 0, 64, .ro, true⟩
      , ⟨0, 0x10000#64, 8, 8, .ro, true⟩
      , ⟨0, 0x10000#64, 32, 16, .rw, true⟩
      ]
    let badProg : AccProg := ⟨[], directOverlap, []⟩
    checkFootprintDisjoint directOverlap = false ∧
    checkFootprintDisjoint nestedRoRwOverlap = false ∧
    checkAccProg badProg ⟨[]⟩ = false ∧
    (∃ cex, diagnoseAccProg badProg ⟨[]⟩ = .refuted cex) := by
  refine ⟨rfl, rfl, rfl, ⟨_, rfl⟩⟩

/-- Negative Control 2: Pre-wrap address overflow (`noWrap = false`) AND constant extent
overflow (`off = 60, width = 8` on `len = 64`) are rejected fail-closed with `.refuted`. -/
theorem prewrap_extent_overflow_rejected :
    let wrapProg : AccProg :=
      ⟨[], [⟨0, 0xFFFFFFFFFFFFFFF0#64, 0, 32, .rw, false⟩], []⟩
    let overExtentProg : AccProg :=
      ⟨[], [⟨0, 0x10000#64, 0, 64, .ro, true⟩], [.loadSpan 0 0 (linConst 60) 8]⟩
    checkAccProg wrapProg ⟨[]⟩ = false ∧
    (∃ cex, diagnoseAccProg wrapProg ⟨[]⟩ = .refuted cex) ∧
    checkAccProg overExtentProg ⟨[.bounds ⟨[], 1⟩ ⟨[], 1⟩]⟩ = false ∧
    (∃ cex, diagnoseAccProg overExtentProg ⟨[.bounds ⟨[], 1⟩ ⟨[], 1⟩]⟩ = .refuted cex) := by
  refine ⟨rfl, ⟨_, rfl⟩, rfl, ⟨_, rfl⟩⟩

/-- Negative Control 3: Stale generational handle cleanly returns `none` after `freeSlot`. -/
theorem stale_gen_handle_returns_none :
    let pool : GenPool .u64 0 :=
      ⟨⟨0, 0x10000#64, 0, 32, .rw, true⟩, 4, [0, 0, 0, 0]⟩
    let h : GenHandle .u64 0 := ⟨1, 0⟩
    pool.get h = some (0x10000#64 + 8#64) ∧
    (pool.freeSlot 1).get h = none := by
  exact ⟨rfl, rfl⟩

/-- Negative Control 4: Bogus Farkas certificates (unsound target, negative multiplier,
mismatched variable coefficients) are rejected by `checkFarkasCert` and return `.certInvalidAt`. -/
theorem bogus_farkas_cert_rejected :
    let hyps : List LinConstraint := [⟨linVar 0, 20⟩, ⟨linNeg (linVar 0), 0⟩]
    let unsoundTarget : LinConstraint := ⟨linVar 0, 10⟩
    let negMultCert : FarkasCert := ⟨[(0, -1)], 1⟩
    let bogusScaleCert : FarkasCert := ⟨[(0, 1)], 1⟩
    let prog : AccProg :=
      ⟨hyps, [⟨0, 0x10000#64, 0, 16, .ro, true⟩], [.loadSpan 1 0 (linVar 0) 4]⟩
    checkFarkasCert hyps unsoundTarget bogusScaleCert = false ∧
    checkFarkasCert hyps unsoundTarget negMultCert = false ∧
    checkAccProg prog ⟨[.bounds ⟨[(1, 1)], 1⟩ bogusScaleCert]⟩ = false ∧
    (∃ step, diagnoseAccProg prog ⟨[.bounds ⟨[(1, 1)], 1⟩ bogusScaleCert]⟩ = .certInvalidAt step) := by
  refine ⟨rfl, rfl, rfl, ⟨_, rfl⟩⟩

/-- Negative Control 5: Non-decreasing loop variant (`i := i + 1` with increasing variant `i`)
is rejected fail-closed with `.notInductive`. -/
theorem non_decreasing_loop_variant_rejected :
    let prog : AccProg :=
      { entryPre := [⟨linNeg (linVar 0), 0⟩, ⟨linVar 0, 10⟩]
      , spans := []
      , body :=
          [ .whileLoop
              ⟨linVar 0, 9⟩
              [⟨linNeg (linVar 0), 0⟩, ⟨linVar 0, 10⟩]
              (linVar 0)                        -- BUG: variant `i` INCREASES instead of decreasing!
              []
              [(0, ⟨[(0, 1)], 1⟩)]
          ]
      }
    let hints : AccHints :=
      { stmtHints :=
          [ .loop
              [⟨[(0, 1)], 1⟩, ⟨[(1, 1)], 1⟩]
              ⟨[(1, 1)], 1⟩
              ⟨[], 1⟩                           -- bogus variantDec cert (1 <= -1 is false!)
              [⟨[(1, 1)], 1⟩, ⟨[(0, 1)], 1⟩]
              []
          ]
      }
    checkAccProg prog hints = false ∧
    (∃ cti, diagnoseAccProg prog hints = .notInductive cti) := by
  refine ⟨rfl, ⟨_, rfl⟩⟩

/-- Negative Control 6 (bonus): Writing (`storeSpan`) into a `.ro` span is rejected with `.refuted`. -/
theorem ro_span_store_rejected :
    let prog : AccProg :=
      ⟨[], [⟨0, 0x10000#64, 0, 64, .ro, true⟩], [.storeSpan 0 (linConst 0) 8 0]⟩
    checkAccProg prog ⟨[.bounds ⟨[], 1⟩ ⟨[], 1⟩]⟩ = false ∧
    (∃ cex, diagnoseAccProg prog ⟨[.bounds ⟨[], 1⟩ ⟨[], 1⟩]⟩ = .refuted cex) := by
  refine ⟨rfl, ⟨_, rfl⟩⟩

end NobleAccBoundsSem
