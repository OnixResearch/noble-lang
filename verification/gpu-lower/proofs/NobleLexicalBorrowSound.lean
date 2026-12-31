import NobleMemSem

/-!
# Formal Soundness of Explicit Lexical Region Split-Borrows (`NobleLexicalBorrowSound`)

Pure Lean 4.35 mechanized soundness proof for Noble's Austral/Pure-Borrow-inspired
explicit lexical region split-borrow system (`crates/noble-ssa/src/lexical_borrow.rs`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `partial`, zero `native_decide`,
zero `bv_decide` (`#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`).

## Main Exported Theorems
1. `splitMut_disjoint`: `split_mut(r, mid)` partitions any non-wrapping `MemRange` into
   strictly byte-disjoint `left = [base, base + mid)` and `right = [base + mid, base + len)`
   contained exactly inside `r`.
2. `splitMut_nested_three_way_disjoint`: nested `split_mut` into `[header | payload | mac]`
   discharges all 3 pairwise byte-disjointness obligations and exact partition containment.
3. `splitMut_write_left_preserves_right` & `splitMut_write_right_preserves_left`
   (plus `writeU64` corollaries): arbitrary multi-byte writes inside one split half leave
   every byte of the sibling half AND every byte outside parent `r` bit-for-bit unchanged.
4. `lexicalBorrow_checker_sound`: inductive soundness of `checkLexicalStmts` proving
   pairwise disjointness of all live mutable slices, zero writes to active `SharedSlice`s,
   and exact caller-memory frame preservation outside the root `LinearRegion`.
5. Fail-closed negative controls:
   - `neg_overlapping_split_rejected`
   - `neg_write_through_shared_borrow_rejected`
   - `neg_linear_leak_rejected`
   - `neg_parent_access_while_borrowed_rejected`
-/

namespace NobleLexicalBorrowSound

open NobleMemSem

/-! ## 1. Non-Wrapping Ranges & `split_mut` Disjointness Algebra -/

/-- Exact natural-number non-wrapping precondition for a 64-bit byte range `(base, len)`. -/
def noWrapNat (r : MemRange) : Prop :=
  r.1.toNat + r.2.toNat ≤ 2 ^ 64

/-- Left sub-region `[base, base + mid)` produced by `split_mut(r, mid)`. -/
@[simp] def splitLeft (r : MemRange) (mid : BitVec 64) : MemRange :=
  (r.1, mid)

/-- Right sub-region `[base + mid, base + len)` produced by `split_mut(r, mid)`. -/
@[simp] def splitRight (r : MemRange) (mid : BitVec 64) : MemRange :=
  (r.1 + mid, r.2 - mid)

/-- Decidable non-wrapping check matching `noWrapNat`. -/
def noWrapDec (r : MemRange) : Bool :=
  decide (r.1.toNat + r.2.toNat ≤ 2 ^ 64)

theorem noWrapDec_iff (r : MemRange) : noWrapDec r = true ↔ noWrapNat r := by
  simp [noWrapDec, noWrapNat]

theorem noWrapB_implies_noWrapNat (r : MemRange) (h : noWrapB r = true) : noWrapNat r := by
  rcases r with ⟨b, l⟩
  simp only [noWrapB, Bool.or_eq_true, beq_iff_eq, BitVec.ule, decide_eq_true_eq] at h
  unfold noWrapNat
  dsimp only at h ⊢
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hl : l.toNat < 2 ^ 64 := l.isLt
  rcases h with hl0 | hle
  · subst hl0
    simp
    omega
  · by_cases hpos : l.toNat = 0
    · omega
    · simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at hle
      omega

theorem noWrapNat_implies_noWrapB (r : MemRange) (h : noWrapNat r) : noWrapB r = true := by
  rcases r with ⟨b, l⟩
  unfold noWrapNat at h
  simp only [noWrapB, Bool.or_eq_true, beq_iff_eq, BitVec.ule, decide_eq_true_eq]
  dsimp only at h ⊢
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hl : l.toNat < 2 ^ 64 := l.isLt
  by_cases hl0 : l = 0#64
  · exact Or.inl hl0
  · right
    have hlpos : 0 < l.toNat := by
      cases Nat.eq_zero_or_pos l.toNat with
      | inl hzeq =>
        exfalso
        apply hl0
        apply BitVec.eq_of_toNat_eq
        simpa using hzeq
      | inr hgt => exact hgt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

theorem inRange_iff_nat (a : BitVec 64) (r : MemRange) (hNoWrap : noWrapNat r) :
    inRange a r ↔ (r.1.toNat ≤ a.toNat ∧ a.toNat < r.1.toNat + r.2.toNat) := by
  rcases r with ⟨b, l⟩
  unfold noWrapNat at hNoWrap
  simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub]
  dsimp only at hNoWrap ⊢
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hl : l.toNat < 2 ^ 64 := l.isLt
  omega

theorem splitMut_noWrap (r : MemRange) (mid : BitVec 64)
    (hNoWrap : noWrapNat r) (hMid : mid.toNat ≤ r.2.toNat) :
    noWrapNat (splitLeft r mid) ∧ noWrapNat (splitRight r mid) := by
  rcases r with ⟨b, l⟩
  unfold noWrapNat at hNoWrap ⊢
  simp only [splitLeft, splitRight, BitVec.toNat_add, BitVec.toNat_sub]
  dsimp only at hNoWrap hMid ⊢
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hl : l.toNat < 2 ^ 64 := l.isLt
  have hm : mid.toNat < 2 ^ 64 := mid.isLt
  omega

/-- Theorem 1: `split_mut` splits any non-wrapping region `r` at `mid ≤ r.len` into two
strictly byte-disjoint sub-regions whose union is exact containment in `r`. -/
theorem splitMut_disjoint (r : MemRange) (mid : BitVec 64)
    (hNoWrap : noWrapNat r) (hMid : mid.toNat ≤ r.2.toNat) :
    (∀ a : BitVec 64, inRange a (splitLeft r mid) → inRange a (splitRight r mid) → False) ∧
    (∀ a : BitVec 64, (inRange a (splitLeft r mid) ∨ inRange a (splitRight r mid)) ↔ inRange a r) := by
  have hSubNW := splitMut_noWrap r mid hNoWrap hMid
  rcases hSubNW with ⟨hNWLeft, hNWRight⟩
  rcases r with ⟨b, l⟩
  unfold noWrapNat at hNoWrap
  dsimp only at hNoWrap hMid
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hl : l.toNat < 2 ^ 64 := l.isLt
  have hm : mid.toNat < 2 ^ 64 := mid.isLt
  constructor
  · intro a hL hR
    rw [inRange_iff_nat a (splitLeft (b, l) mid) hNWLeft] at hL
    rw [inRange_iff_nat a (splitRight (b, l) mid) hNWRight] at hR
    simp only [splitLeft, splitRight, BitVec.toNat_add, BitVec.toNat_sub] at hL hR
    omega
  · intro a
    rw [inRange_iff_nat a (splitLeft (b, l) mid) hNWLeft,
        inRange_iff_nat a (splitRight (b, l) mid) hNWRight,
        inRange_iff_nat a (b, l) hNoWrap]
    simp only [splitLeft, splitRight, BitVec.toNat_add, BitVec.toNat_sub]
    omega

/-- Theorem 2: Nested 3-way `split_mut` into `[header | payload | mac]` discharges all three
pairwise byte-disjointness obligations and exact partition containment inside `r`. -/
theorem splitMut_nested_three_way_disjoint
    (r : MemRange) (hdrLen payLen : BitVec 64)
    (hNoWrap : noWrapNat r)
    (hHdr : hdrLen.toNat ≤ r.2.toNat)
    (hPay : payLen.toNat ≤ (r.2 - hdrLen).toNat) :
    let hdr := splitLeft r hdrLen
    let rest := splitRight r hdrLen
    let payload := splitLeft rest payLen
    let mac := splitRight rest payLen
    (∀ a : BitVec 64, inRange a hdr → inRange a payload → False) ∧
    (∀ a : BitVec 64, inRange a hdr → inRange a mac → False) ∧
    (∀ a : BitVec 64, inRange a payload → inRange a mac → False) ∧
    (∀ a : BitVec 64, (inRange a hdr ∨ inRange a payload ∨ inRange a mac) ↔ inRange a r) := by
  dsimp only
  have h1 := splitMut_disjoint r hdrLen hNoWrap hHdr
  have hNWRest : noWrapNat (splitRight r hdrLen) := (splitMut_noWrap r hdrLen hNoWrap hHdr).2
  have h2 := splitMut_disjoint (splitRight r hdrLen) payLen hNWRest hPay
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a hH hP
    exact h1.1 a hH ((h2.2 a).mp (Or.inl hP))
  · intro a hH hM
    exact h1.1 a hH ((h2.2 a).mp (Or.inr hM))
  · exact h2.1
  · intro a
    constructor
    · intro hU
      rcases hU with hH | hP | hM
      · exact (h1.2 a).mp (Or.inl hH)
      · exact (h1.2 a).mp (Or.inr ((h2.2 a).mp (Or.inl hP)))
      · exact (h1.2 a).mp (Or.inr ((h2.2 a).mp (Or.inr hM)))
    · intro hR
      rcases (h1.2 a).mpr hR with hH | hRest
      · exact Or.inl hH
      · rcases (h2.2 a).mpr hRest with hP | hM
        · exact Or.inr (Or.inl hP)
        · exact Or.inr (Or.inr hM)

/-! ## 2. Multi-Byte Write & Frame Preservation Theorems -/

/-- Sequential multi-byte write of byte list `bs` starting at `addr`. -/
def writeBytes : Mem → BitVec 64 → List UInt8 → Mem
  | m, _, [] => m
  | m, addr, b :: bs => writeBytes (writeU8 m addr b) (addr + 1#64) bs

private theorem writeU8_preserves_ne (m : Mem) (addr a : BitVec 64) (v : UInt8)
    (hne : a ≠ addr) :
    writeU8 m addr v a = m a := by
  simp only [writeU8]
  have hbeq : (a == addr) = false := beq_false_of_ne hne
  simp [hbeq]

theorem writeBytes_preserves_outside (bs : List UInt8) (m : Mem) (addr a : BitVec 64)
    (hOut : ∀ k : Nat, k < bs.length → a ≠ addr + BitVec.ofNat 64 k) :
    writeBytes m addr bs a = m a := by
  induction bs generalizing m addr with
  | nil => rfl
  | cons b rest ih =>
    simp only [writeBytes]
    have h0 : a ≠ addr := by
      have hk := hOut 0 (by simp)
      simpa [BitVec.add_zero] using hk
    have hRest : ∀ k : Nat, k < rest.length → a ≠ (addr + 1#64) + BitVec.ofNat 64 k := by
      intro k hk
      have hk1 := hOut (k + 1) (by simp; omega)
      have heq : (addr + 1#64) + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [heq]
      exact hk1
    rw [ih (writeU8 m addr b) (addr + 1#64) hRest]
    exact writeU8_preserves_ne m addr a b h0

/-- Theorem 3a: Writing any byte sequence completely inside `splitLeft r mid` leaves EVERY
byte of `splitRight r mid` AND every byte outside `r` bit-for-bit unchanged. -/
theorem splitMut_write_left_preserves_right
    (r : MemRange) (mid addr : BitVec 64) (m : Mem) (bs : List UInt8)
    (hNoWrap : noWrapNat r) (hMid : mid.toNat ≤ r.2.toNat)
    (hInLeft : ∀ k : Nat, k < bs.length → inRange (addr + BitVec.ofNat 64 k) (splitLeft r mid)) :
    (∀ a : BitVec 64, inRange a (splitRight r mid) → writeBytes m addr bs a = m a) ∧
    (∀ a : BitVec 64, ¬ inRange a r → writeBytes m addr bs a = m a) := by
  have hDisj := splitMut_disjoint r mid hNoWrap hMid
  constructor
  · intro a hRight
    apply writeBytes_preserves_outside
    intro k hk heq
    rw [heq] at hRight
    exact hDisj.1 _ (hInLeft k hk) hRight
  · intro a hOutR
    apply writeBytes_preserves_outside
    intro k hk heq
    rw [heq] at hOutR
    exact hOutR ((hDisj.2 _).mp (Or.inl (hInLeft k hk)))

/-- Theorem 3b: Writing any byte sequence completely inside `splitRight r mid` leaves EVERY
byte of `splitLeft r mid` AND every byte outside `r` bit-for-bit unchanged. -/
theorem splitMut_write_right_preserves_left
    (r : MemRange) (mid addr : BitVec 64) (m : Mem) (bs : List UInt8)
    (hNoWrap : noWrapNat r) (hMid : mid.toNat ≤ r.2.toNat)
    (hInRight : ∀ k : Nat, k < bs.length → inRange (addr + BitVec.ofNat 64 k) (splitRight r mid)) :
    (∀ a : BitVec 64, inRange a (splitLeft r mid) → writeBytes m addr bs a = m a) ∧
    (∀ a : BitVec 64, ¬ inRange a r → writeBytes m addr bs a = m a) := by
  have hDisj := splitMut_disjoint r mid hNoWrap hMid
  constructor
  · intro a hLeft
    apply writeBytes_preserves_outside
    intro k hk heq
    rw [heq] at hLeft
    exact hDisj.1 _ hLeft (hInRight k hk)
  · intro a hOutR
    apply writeBytes_preserves_outside
    intro k hk heq
    rw [heq] at hOutR
    exact hOutR ((hDisj.2 _).mp (Or.inr (hInRight k hk)))

/-- Corollary: `writeU64` inside `splitLeft r mid` preserves `splitRight r mid` and outside `r`. -/
theorem splitMut_writeU64_left_preserves_right
    (r : MemRange) (mid addr v : BitVec 64) (m : Mem)
    (hNoWrap : noWrapNat r) (hMid : mid.toNat ≤ r.2.toNat)
    (hSpan : inRangeSpanB addr 8 (splitLeft r mid) = true) :
    (∀ a : BitVec 64, inRange a (splitRight r mid) → writeU64 m addr v a = m a) ∧
    (∀ a : BitVec 64, ¬ inRange a r → writeU64 m addr v a = m a) := by
  have hDisj := splitMut_disjoint r mid hNoWrap hMid
  have hByte : ∀ k : Nat, k < 8 → inRange (addr + BitVec.ofNat 64 k) (splitLeft r mid) :=
    fun k hk => span_byte_inRange_offset addr 8 k (splitLeft r mid) (by omega) hk hSpan
  have hWriteNe : ∀ a : BitVec 64, (∀ k : Nat, k < 8 → a ≠ addr + BitVec.ofNat 64 k) →
      writeU64 m addr v a = m a := by
    intro a hne
    have h0 : a ≠ addr := by simpa [BitVec.add_zero] using hne 0 (by omega)
    have h1 : a ≠ addr + 1#64 := hne 1 (by omega)
    have h2 : a ≠ addr + 2#64 := hne 2 (by omega)
    have h3 : a ≠ addr + 3#64 := hne 3 (by omega)
    have h4 : a ≠ addr + 4#64 := hne 4 (by omega)
    have h5 : a ≠ addr + 5#64 := hne 5 (by omega)
    have h6 : a ≠ addr + 6#64 := hne 6 (by omega)
    have h7 : a ≠ addr + 7#64 := hne 7 (by omega)
    simp only [writeU64, writeU8Bv]
    rw [writeU8_preserves_ne _ _ _ _ h7, writeU8_preserves_ne _ _ _ _ h6,
        writeU8_preserves_ne _ _ _ _ h5, writeU8_preserves_ne _ _ _ _ h4,
        writeU8_preserves_ne _ _ _ _ h3, writeU8_preserves_ne _ _ _ _ h2,
        writeU8_preserves_ne _ _ _ _ h1, writeU8_preserves_ne _ _ _ _ h0]
  constructor
  · intro a hRight
    apply hWriteNe
    intro k hk heq
    rw [heq] at hRight
    exact hDisj.1 _ (hByte k hk) hRight
  · intro a hOutR
    apply hWriteNe
    intro k hk heq
    rw [heq] at hOutR
    exact hOutR ((hDisj.2 _).mp (Or.inl (hByte k hk)))

/-- Corollary: `writeU64` inside `splitRight r mid` preserves `splitLeft r mid` and outside `r`. -/
theorem splitMut_writeU64_right_preserves_left
    (r : MemRange) (mid addr v : BitVec 64) (m : Mem)
    (hNoWrap : noWrapNat r) (hMid : mid.toNat ≤ r.2.toNat)
    (hSpan : inRangeSpanB addr 8 (splitRight r mid) = true) :
    (∀ a : BitVec 64, inRange a (splitLeft r mid) → writeU64 m addr v a = m a) ∧
    (∀ a : BitVec 64, ¬ inRange a r → writeU64 m addr v a = m a) := by
  have hDisj := splitMut_disjoint r mid hNoWrap hMid
  have hByte : ∀ k : Nat, k < 8 → inRange (addr + BitVec.ofNat 64 k) (splitRight r mid) :=
    fun k hk => span_byte_inRange_offset addr 8 k (splitRight r mid) (by omega) hk hSpan
  have hWriteNe : ∀ a : BitVec 64, (∀ k : Nat, k < 8 → a ≠ addr + BitVec.ofNat 64 k) →
      writeU64 m addr v a = m a := by
    intro a hne
    have h0 : a ≠ addr := by simpa [BitVec.add_zero] using hne 0 (by omega)
    have h1 : a ≠ addr + 1#64 := hne 1 (by omega)
    have h2 : a ≠ addr + 2#64 := hne 2 (by omega)
    have h3 : a ≠ addr + 3#64 := hne 3 (by omega)
    have h4 : a ≠ addr + 4#64 := hne 4 (by omega)
    have h5 : a ≠ addr + 5#64 := hne 5 (by omega)
    have h6 : a ≠ addr + 6#64 := hne 6 (by omega)
    have h7 : a ≠ addr + 7#64 := hne 7 (by omega)
    simp only [writeU64, writeU8Bv]
    rw [writeU8_preserves_ne _ _ _ _ h7, writeU8_preserves_ne _ _ _ _ h6,
        writeU8_preserves_ne _ _ _ _ h5, writeU8_preserves_ne _ _ _ _ h4,
        writeU8_preserves_ne _ _ _ _ h3, writeU8_preserves_ne _ _ _ _ h2,
        writeU8_preserves_ne _ _ _ _ h1, writeU8_preserves_ne _ _ _ _ h0]
  constructor
  · intro a hLeft
    apply hWriteNe
    intro k hk heq
    rw [heq] at hLeft
    exact hDisj.1 _ hLeft (hByte k hk)
  · intro a hOutR
    apply hWriteNe
    intro k hk heq
    rw [heq] at hOutR
    exact hOutR ((hDisj.2 _).mp (Or.inr (hByte k hk)))

/-! ## 3. Inductive Lexical Borrow Checker & Operational Semantics -/

/-- Austral closed type universes. -/
inductive Universe where
  | free
  | linear
  deriving DecidableEq, Repr

/-- Region handle kinds in the lexical borrow checker. -/
inductive BorrowKind where
  | linearRegion
  | sharedSlice
  | mutSlice
  deriving DecidableEq, Repr

def BorrowKind.universe : BorrowKind → Universe
  | .linearRegion => .linear
  | .sharedSlice => .linear
  | .mutSlice => .linear

/-- Lexical borrow lifecycle status of a region binding. -/
inductive RegionStatus where
  | live
  | frozenRO (readers : Nat)
  | frozenMut
  | moved
  deriving DecidableEq, Repr

/-- Active region binding in the lexical borrow environment. -/
structure Binding where
  id : Nat
  kind : BorrowKind
  status : RegionStatus
  range : MemRange
  deriving DecidableEq, Repr

/-- Lexical borrow IR statement language (strictly total, finite, first-order). -/
inductive LStmt where
  | loadU8 (handle : Nat) (off : BitVec 64)
  | storeU8 (handle : Nat) (off : BitVec 64) (val : UInt8)
  | borrowRo (parent : Nat) (childId : Nat) (body : List LStmt)
  | borrowMut (parent : Nat) (childId : Nat) (body : List LStmt)
  | splitMut (parent : Nat) (mid : BitVec 64) (leftId : Nat) (rightId : Nat) (body : List LStmt)
  | splitOverlap (parent : Nat) (lOff lLen rOff rLen : BitVec 64)
      (leftId rightId : Nat) (body : List LStmt)
  | consume (handle : Nat)
  deriving Repr

/-- Lookup binding by handle ID. -/
def findBinding : List Binding → Nat → Option Binding
  | [], _ => none
  | b :: bs, target => if b.id == target then some b else findBinding bs target

/-- Update status of the binding with handle `target`. -/
def setStatus : List Binding → Nat → RegionStatus → List Binding
  | [], _, _ => []
  | b :: bs, target, st =>
      if b.id == target then { b with status := st } :: bs
      else b :: setStatus bs target st

/-- Check whether subrange `(parent.1 + off, len)` lies non-wrapping inside `parent`. -/
def subrangeValidB (parent : MemRange) (off len : BitVec 64) : Bool :=
  decide (off.toNat + len.toNat ≤ parent.2.toNat)

/-- Decidable check whether a `LinearRegion` environment has zero leaked live linear regions. -/
def allLinearConsumed : List Binding → Bool
  | [] => true
  | b :: bs =>
      (match b.kind, b.status with
       | .linearRegion, .moved => true
       | .linearRegion, _ => false
       | _, _ => true) && allLinearConsumed bs

mutual
/-- Total structural lexical borrow checker for a single statement. -/
def checkLexicalStmt (env : List Binding) : LStmt → Option (List Binding)
  | .loadU8 handle off =>
      match findBinding env handle with
      | none => none
      | some b =>
          match b.status with
          | .live | .frozenRO _ =>
              if BitVec.ult off b.range.2 then some env else none
          | .frozenMut | .moved => none
  | .storeU8 handle off _ =>
      match findBinding env handle with
      | none => none
      | some b =>
          match b.kind, b.status with
          | .sharedSlice, _ => none
          | _, .live =>
              if BitVec.ult off b.range.2 then some env else none
          | _, _ => none
  | .consume handle =>
      match findBinding env handle with
      | none => none
      | some b =>
          match b.kind, b.status with
          | .linearRegion, .live => some (setStatus env handle .moved)
          | _, _ => none
  | .borrowRo parent childId body =>
      match findBinding env parent, findBinding env childId with
      | some p, none =>
          let nextParentStatus :=
            match p.status with
            | .live => some (RegionStatus.frozenRO 1)
            | .frozenRO k => some (RegionStatus.frozenRO (k + 1))
            | .frozenMut | .moved => none
          match nextParentStatus with
          | none => none
          | some newSt =>
              let env1 := ⟨childId, .sharedSlice, .live, p.range⟩ :: setStatus env parent newSt
              match checkLexicalStmts env1 body with
              | some (_ :: rest) => some (setStatus rest parent p.status)
              | _ => none
      | _, _ => none
  | .borrowMut parent childId body =>
      match findBinding env parent, findBinding env childId with
      | some p, none =>
          match p.kind, p.status with
          | .sharedSlice, _ => none
          | _, .live =>
              let env1 := ⟨childId, .mutSlice, .live, p.range⟩ :: setStatus env parent .frozenMut
              match checkLexicalStmts env1 body with
              | some (_ :: rest) => some (setStatus rest parent .live)
              | _ => none
          | _, _ => none
      | _, _ => none
  | .splitMut parent mid leftId rightId body =>
      if leftId == rightId then none
      else
        match findBinding env parent, findBinding env leftId, findBinding env rightId with
        | some p, none, none =>
            match p.kind, p.status with
            | .sharedSlice, _ => none
            | _, .live =>
                if decide (mid.toNat ≤ p.range.2.toNat) then
                  let l := ⟨leftId, .mutSlice, .live, splitLeft p.range mid⟩
                  let r := ⟨rightId, .mutSlice, .live, splitRight p.range mid⟩
                  let env1 := l :: r :: setStatus env parent .frozenMut
                  match checkLexicalStmts env1 body with
                  | some (_ :: _ :: rest) => some (setStatus rest parent .live)
                  | _ => none
                else none
            | _, _ => none
        | _, _, _ => none
  | .splitOverlap parent lOff lLen rOff rLen leftId rightId body =>
      if leftId == rightId then none
      else
        match findBinding env parent, findBinding env leftId, findBinding env rightId with
        | some p, none, none =>
            match p.kind, p.status with
            | .sharedSlice, _ => none
            | _, .live =>
                let lRange : MemRange := (p.range.1 + lOff, lLen)
                let rRange : MemRange := (p.range.1 + rOff, rLen)
                if subrangeValidB p.range lOff lLen && subrangeValidB p.range rOff rLen &&
                   rangesDisjointB lRange rRange then
                  let l := ⟨leftId, .mutSlice, .live, lRange⟩
                  let r := ⟨rightId, .mutSlice, .live, rRange⟩
                  let env1 := l :: r :: setStatus env parent .frozenMut
                  match checkLexicalStmts env1 body with
                  | some (_ :: _ :: rest) => some (setStatus rest parent .live)
                  | _ => none
                else none
            | _, _ => none
        | _, _, _ => none

/-- Total structural lexical borrow checker for a list of statements. -/
def checkLexicalStmts (env : List Binding) : List LStmt → Option (List Binding)
  | [] => some env
  | s :: ss =>
      match checkLexicalStmt env s with
      | none => none
      | some env' => checkLexicalStmts env' ss
end

/-- Complete top-level lexical borrow program checker (including linear-leak check). -/
def checkProgram (rootRange : MemRange) (stmts : List LStmt) : Bool :=
  if noWrapDec rootRange then
    match checkLexicalStmts [⟨0, .linearRegion, .live, rootRange⟩] stmts with
    | some envEnd => allLinearConsumed envEnd
    | none => false
  else false

mutual
/-- Operational memory semantics of lexical borrow statements. -/
def execLexicalStmt (env : List Binding) (m : Mem) : LStmt → Mem
  | .loadU8 _ _ => m
  | .storeU8 handle off val =>
      match findBinding env handle with
      | none => m
      | some b => writeU8 m (b.range.1 + off) val
  | .consume _ => m
  | .borrowRo parent childId body =>
      match findBinding env parent with
      | none => m
      | some p =>
          let newSt :=
            match p.status with
            | .frozenRO k => RegionStatus.frozenRO (k + 1)
            | _ => RegionStatus.frozenRO 1
          let env1 := ⟨childId, .sharedSlice, .live, p.range⟩ :: setStatus env parent newSt
          execLexicalStmts env1 m body
  | .borrowMut parent childId body =>
      match findBinding env parent with
      | none => m
      | some p =>
          let env1 := ⟨childId, .mutSlice, .live, p.range⟩ :: setStatus env parent .frozenMut
          execLexicalStmts env1 m body
  | .splitMut parent mid leftId rightId body =>
      match findBinding env parent with
      | none => m
      | some p =>
          let l := ⟨leftId, .mutSlice, .live, splitLeft p.range mid⟩
          let r := ⟨rightId, .mutSlice, .live, splitRight p.range mid⟩
          let env1 := l :: r :: setStatus env parent .frozenMut
          execLexicalStmts env1 m body
  | .splitOverlap parent lOff lLen rOff rLen leftId rightId body =>
      match findBinding env parent with
      | none => m
      | some p =>
          let l := ⟨leftId, .mutSlice, .live, (p.range.1 + lOff, lLen)⟩
          let r := ⟨rightId, .mutSlice, .live, (p.range.1 + rOff, rLen)⟩
          let env1 := l :: r :: setStatus env parent .frozenMut
          execLexicalStmts env1 m body

/-- Operational memory semantics of a statement sequence (tracking checker env transitions). -/
def execLexicalStmts (env : List Binding) (m : Mem) : List LStmt → Mem
  | [] => m
  | s :: ss =>
      let m1 := execLexicalStmt env m s
      match checkLexicalStmt env s with
      | none => m1
      | some env' => execLexicalStmts env' m1 ss
end

/-! ## 4. Soundness Invariants & Mutual Structural Induction Proof -/

/-- Live writable handle (`LinearRegion` or `MutSlice` with status `.live`). -/
def isLiveWritable (b : Binding) : Prop :=
  b.status = .live ∧ (b.kind = .linearRegion ∨ b.kind = .mutSlice)

/-- Read-protected handle (live `SharedSlice` OR `frozenRO` parent). -/
def isReadProtected (b : Binding) : Prop :=
  (b.status = .live ∧ b.kind = .sharedSlice) ∨ (∃ k, b.status = .frozenRO k)

/-- Global lexical-borrow environment invariant anchored at root `LinearRegion` `root`. -/
structure EnvInv (root : MemRange) (env : List Binding) : Prop where
  contained : ∀ b ∈ env, noWrapNat b.range ∧ (∀ a, inRange a b.range → inRange a root)
  uniqueIds : env.Pairwise (fun b1 b2 => b1.id ≠ b2.id)
  mutDisjoint : env.Pairwise (fun b1 b2 =>
      isLiveWritable b1 → isLiveWritable b2 → ∀ a, inRange a b1.range → inRange a b2.range → False)
  mutReadDisjoint : ∀ b1 ∈ env, ∀ b2 ∈ env,
      isLiveWritable b1 → isReadProtected b2 → ∀ a, inRange a b1.range → inRange a b2.range → False

/-- Monotonicity relation between pre- and post-environment of a checked block:
identical binding IDs/kinds/ranges, and statuses only shrink (`.live` linear -> `.moved`). -/
inductive EnvMono : List Binding → List Binding → Prop where
  | nil : EnvMono [] []
  | cons {b1 b2 : Binding} {bs1 bs2 : List Binding}
      (hid : b2.id = b1.id)
      (hkind : b2.kind = b1.kind)
      (hrange : b2.range = b1.range)
      (hst : b2.status = b1.status ∨ (b1.kind = .linearRegion ∧ b1.status = .live ∧ b2.status = .moved))
      (htail : EnvMono bs1 bs2) :
      EnvMono (b1 :: bs1) (b2 :: bs2)

/-- Frame invariant: every byte outside all live writable handles in `env` is preserved. -/
def PreservesOutsideLiveWritable (env : List Binding) (m0 m1 : Mem) : Prop :=
  ∀ a : BitVec 64, (∀ b ∈ env, isLiveWritable b → ¬ inRange a b.range) → m1 a = m0 a

private theorem subrangeValidB_sound (parent : MemRange) (off len : BitVec 64)
    (hNW : noWrapNat parent) (hOk : subrangeValidB parent off len = true) :
    noWrapNat (parent.1 + off, len) ∧
    (∀ a : BitVec 64, inRange a (parent.1 + off, len) → inRange a parent) := by
  rcases parent with ⟨b, l⟩
  unfold noWrapNat at hNW ⊢
  simp only [subrangeValidB, decide_eq_true_eq] at hOk
  dsimp only at hNW hOk ⊢
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hl : l.toNat < 2 ^ 64 := l.isLt
  have ho : off.toNat < 2 ^ 64 := off.isLt
  have hln : len.toNat < 2 ^ 64 := len.isLt
  have hSubNW : noWrapNat (b + off, len) := by
    unfold noWrapNat
    simp only [BitVec.toNat_add]
    omega
  refine ⟨hSubNW, ?_⟩
  intro a ha
  rw [inRange_iff_nat a (b + off, len) hSubNW] at ha
  rw [inRange_iff_nat a (b, l) hNW]
  simp only [BitVec.toNat_add] at ha
  dsimp only at ha ⊢
  omega

private theorem ult_implies_inRange (r : MemRange) (off : BitVec 64)
    (hNW : noWrapNat r) (hUlt : BitVec.ult off r.2 = true) :
    inRange (r.1 + off) r := by
  rcases r with ⟨b, l⟩
  unfold noWrapNat at hNW
  simp only [BitVec.ult, decide_eq_true_eq] at hUlt
  dsimp only at hNW hUlt ⊢
  rw [inRange_iff_nat (b + off) (b, l) hNW]
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hl : l.toNat < 2 ^ 64 := l.isLt
  have ho : off.toNat < 2 ^ 64 := off.isLt
  simp only [BitVec.toNat_add]
  omega

private theorem envMono_refl (env : List Binding) : EnvMono env env := by
  induction env with
  | nil => exact EnvMono.nil
  | cons b bs ih => exact EnvMono.cons rfl rfl rfl (Or.inl rfl) ih

private theorem envMono_trans {e1 e2 e3 : List Binding}
    (h12 : EnvMono e1 e2) (h23 : EnvMono e2 e3) : EnvMono e1 e3 := by
  induction h12 generalizing e3 with
  | nil => cases h23; exact EnvMono.nil
  | cons hid1 hkind1 hrange1 hst1 _ ih =>
    cases h23 with
    | cons hid2 hkind2 hrange2 hst2 htail2 =>
      refine EnvMono.cons (hid2.trans hid1) (hkind2.trans hkind1) (hrange2.trans hrange1) ?_ (ih htail2)
      rcases hst1 with h1 | ⟨hk1, hs1, hm1⟩
      · rcases hst2 with h2 | ⟨hk2, hs2, hm2⟩
        · exact Or.inl (h2.trans h1)
        · exact Or.inr ⟨hkind1 ▸ hk2, h1 ▸ hs2, hm2⟩
      · rcases hst2 with h2 | ⟨_, hs2, _⟩
        · exact Or.inr ⟨hk1, hs1, h2.trans hm1⟩
        · rw [hm1] at hs2; cases hs2

private theorem envMono_mem_back {e1 e2 : List Binding} (hMono : EnvMono e1 e2)
    {b2 : Binding} (hm2 : b2 ∈ e2) :
    ∃ b1 ∈ e1, b2.id = b1.id ∧ b2.kind = b1.kind ∧ b2.range = b1.range ∧
      (b2.status = b1.status ∨ (b1.kind = .linearRegion ∧ b1.status = .live ∧ b2.status = .moved)) := by
  induction hMono with
  | nil => cases hm2
  | cons hid hkind hrange hst _ ih =>
    cases hm2 with
    | head => exact ⟨_, List.Mem.head _, hid, hkind, hrange, hst⟩
    | tail _ htail =>
      rcases ih htail with ⟨b1, hm1, r1, r2, r3, r4⟩
      exact ⟨b1, List.Mem.tail _ hm1, r1, r2, r3, r4⟩

private theorem envMono_preserves_writable_back {b1 b2 : Binding}
    (hkind : b2.kind = b1.kind)
    (hst : b2.status = b1.status ∨ (b1.kind = .linearRegion ∧ b1.status = .live ∧ b2.status = .moved))
    (hw2 : isLiveWritable b2) : isLiveWritable b1 := by
  rcases hw2 with ⟨hs2, hk2⟩
  rcases hst with hs | ⟨_, _, hm⟩
  · exact ⟨hs ▸ hs2, hkind ▸ hk2⟩
  · rw [hm] at hs2; cases hs2

private theorem envMono_preserves_read_back {b1 b2 : Binding}
    (hkind : b2.kind = b1.kind)
    (hst : b2.status = b1.status ∨ (b1.kind = .linearRegion ∧ b1.status = .live ∧ b2.status = .moved))
    (hr2 : isReadProtected b2) : isReadProtected b1 := by
  rcases hst with hs | ⟨_, _, hm⟩
  · rcases hr2 with ⟨hs2, hk2⟩ | ⟨k, hk2⟩
    · exact Or.inl ⟨hs ▸ hs2, hkind ▸ hk2⟩
    · exact Or.inr ⟨k, hs ▸ hk2⟩
  · rcases hr2 with ⟨hs2, _⟩ | ⟨_, hk2⟩
    · rw [hm] at hs2; cases hs2
    · rw [hm] at hk2; cases hk2

private theorem envMono_restore_parent {env rest : List Binding} {parent : Nat}
    {prevSt newSt : RegionStatus}
    (hUniq : env.Pairwise (fun b1 b2 => b1.id ≠ b2.id))
    (hFind : ∀ b ∈ env, b.id = parent → b.status = prevSt)
    (hMono : EnvMono (setStatus env parent newSt) rest) :
    EnvMono env (setStatus rest parent prevSt) := by
  induction env generalizing rest with
  | nil =>
    cases hMono
    exact EnvMono.nil
  | cons x xs ih =>
    cases hUniq with
    | cons hne hUniqTail =>
      simp only [setStatus] at hMono
      cases hEq : (x.id == parent)
      · rw [hEq] at hMono
        cases hMono with
        | @cons _ b2 _ _ hid hkind hrange hst htail =>
          simp only [setStatus]
          have hEq2 : (b2.id == parent) = false := by rw [hid]; exact hEq
          rw [hEq2]
          refine EnvMono.cons hid hkind hrange hst ?_
          exact ih hUniqTail (fun b hm hidb => hFind b (List.Mem.tail _ hm) hidb) htail
      · rw [hEq] at hMono
        cases hMono with
        | @cons _ b2 _ _ hid hkind hrange hst htail =>
          simp only [setStatus]
          have hEq2 : (b2.id == parent) = true := by rw [hid]; exact hEq
          rw [hEq2]
          have hxprev : x.status = prevSt := hFind x (List.Mem.head _) (beq_iff_eq.mp hEq)
          refine EnvMono.cons hid hkind hrange (Or.inl hxprev.symm) ?_
          exact htail

private theorem envInv_of_envMono {root : MemRange} {e1 e2 : List Binding}
    (hInv : EnvInv root e1) (hMono : EnvMono e1 e2) : EnvInv root e2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b2 hm2
    rcases envMono_mem_back hMono hm2 with ⟨b1, hm1, _, _, hrange, _⟩
    rw [hrange]
    exact hInv.contained b1 hm1
  · have hP : ∀ {l1 l2 : List Binding},
        l1.Pairwise (fun a b => a.id ≠ b.id) → EnvMono l1 l2 →
        l2.Pairwise (fun a b => a.id ≠ b.id) := by
      intro l1 l2 hp hm
      induction hm with
      | nil => exact List.Pairwise.nil
      | cons hid _ _ _ htail ih =>
        cases hp with
        | cons h1 h2 =>
          refine List.Pairwise.cons ?_ (ih h2)
          intro c hc
          rcases envMono_mem_back htail hc with ⟨c1, hc1, hcid, _, _, _⟩
          rw [hid, hcid]
          exact h1 c1 hc1
    exact hP hInv.uniqueIds hMono
  · have hP : ∀ {l1 l2 : List Binding},
        l1.Pairwise (fun b1 b2 => isLiveWritable b1 → isLiveWritable b2 →
          ∀ a, inRange a b1.range → inRange a b2.range → False) →
        EnvMono l1 l2 →
        l2.Pairwise (fun b1 b2 => isLiveWritable b1 → isLiveWritable b2 →
          ∀ a, inRange a b1.range → inRange a b2.range → False) := by
      intro l1 l2 hp hm
      induction hm with
      | nil => exact List.Pairwise.nil
      | cons _ hkind hrange hst htail ih =>
        cases hp with
        | cons h1 h2 =>
          refine List.Pairwise.cons ?_ (ih h2)
          intro c hc hwA hwC a ha hcRange
          rcases envMono_mem_back htail hc with ⟨c1, hc1, _, hck, hcr, hcs⟩
          have hwA1 := envMono_preserves_writable_back hkind hst hwA
          have hwC1 := envMono_preserves_writable_back hck hcs hwC
          rw [hrange] at ha
          rw [hcr] at hcRange
          exact h1 c1 hc1 hwA1 hwC1 a ha hcRange
    exact hP hInv.mutDisjoint hMono
  · intro b1 hm1 b2 hm2 hw1 hr2 a ha1 ha2
    rcases envMono_mem_back hMono hm1 with ⟨o1, ho1, _, hk1, hrg1, hs1⟩
    rcases envMono_mem_back hMono hm2 with ⟨o2, ho2, _, hk2, hrg2, hs2⟩
    have hw1' := envMono_preserves_writable_back hk1 hs1 hw1
    have hr2' := envMono_preserves_read_back hk2 hs2 hr2
    rw [hrg1] at ha1
    rw [hrg2] at ha2
    exact hInv.mutReadDisjoint o1 ho1 o2 ho2 hw1' hr2' a ha1 ha2

private theorem findBinding_mem {env : List Binding} {id : Nat} {b : Binding}
    (h : findBinding env id = some b) : b ∈ env ∧ b.id = id := by
  induction env with
  | nil => simp [findBinding] at h
  | cons x xs ih =>
    simp only [findBinding] at h
    cases hEq : (x.id == id)
    · rw [hEq] at h
      rcases ih h with ⟨hm, hid⟩
      exact ⟨List.Mem.tail _ hm, hid⟩
    · rw [hEq] at h
      injection h with hx
      subst hx
      exact ⟨List.Mem.head _, beq_iff_eq.mp hEq⟩

private theorem findBinding_none_not_mem {env : List Binding} {id : Nat}
    (h : findBinding env id = none) : ∀ b ∈ env, b.id ≠ id := by
  induction env with
  | nil => intro b hb; cases hb
  | cons x xs ih =>
    simp only [findBinding] at h
    cases hEq : (x.id == id)
    · rw [hEq] at h
      intro b hb
      cases hb with
      | head => exact fun heq => by rw [heq, beq_self_eq_true] at hEq; cases hEq
      | tail _ hmem => exact ih h b hmem
    · rw [hEq] at h; cases h

private theorem uniqueIds_eq_of_mem {env : List Binding}
    (hUniq : env.Pairwise (fun b1 b2 => b1.id ≠ b2.id))
    {b1 b2 : Binding} (h1 : b1 ∈ env) (h2 : b2 ∈ env) (hid : b1.id = b2.id) :
    b1 = b2 := by
  induction env with
  | nil => cases h1
  | cons x xs ih =>
    cases hUniq with
    | cons hne htail =>
      cases h1 with
      | head =>
        cases h2 with
        | head => rfl
        | tail _ hm2 => exact absurd hid (hne b2 hm2)
      | tail _ hm1 =>
        cases h2 with
        | head => exact absurd hid.symm (hne b1 hm1)
        | tail _ hm2 => exact ih htail hm1 hm2

private theorem pairwise_symm_lookup {env : List Binding}
    (hUniq : env.Pairwise (fun b1 b2 => b1.id ≠ b2.id))
    (hMut : env.Pairwise (fun b1 b2 =>
      isLiveWritable b1 → isLiveWritable b2 → ∀ a, inRange a b1.range → inRange a b2.range → False))
    {b1 b2 : Binding} (h1 : b1 ∈ env) (h2 : b2 ∈ env) (hne : b1.id ≠ b2.id)
    (hw1 : isLiveWritable b1) (hw2 : isLiveWritable b2)
    (a : BitVec 64) (ha1 : inRange a b1.range) (ha2 : inRange a b2.range) : False := by
  induction env with
  | nil => cases h1
  | cons x xs ih =>
    cases hUniq with
    | cons _ hUniqT =>
      cases hMut with
      | cons hHead hTail =>
        cases h1 with
        | head =>
          cases h2 with
          | head => exact hne rfl
          | tail _ hm2 => exact hHead b2 hm2 hw1 hw2 a ha1 ha2
        | tail _ hm1 =>
          cases h2 with
          | head => exact hHead b1 hm1 hw2 hw1 a ha2 ha1
          | tail _ hm2 => exact ih hUniqT hTail hm1 hm2

private theorem setStatus_mem_back {env : List Binding} {target : Nat} {st : RegionStatus}
    (hUniq : env.Pairwise (fun b1 b2 => b1.id ≠ b2.id))
    {b : Binding} (hm : b ∈ setStatus env target st) :
    (b ∈ env ∧ b.id ≠ target) ∨
    (∃ orig ∈ env, orig.id = target ∧ b = { orig with status := st }) := by
  induction env with
  | nil => simp [setStatus] at hm
  | cons x xs ih =>
    cases hUniq with
    | cons hne htail =>
      simp only [setStatus] at hm
      cases hEq : (x.id == target)
      · rw [hEq] at hm
        cases hm with
        | head =>
          left
          refine ⟨List.Mem.head _, fun heq => ?_⟩
          rw [heq, beq_self_eq_true] at hEq; cases hEq
        | tail _ hmt =>
          rcases ih htail hmt with ⟨hm1, hne1⟩ | ⟨orig, hm1, hid1, hbe⟩
          · exact Or.inl ⟨List.Mem.tail _ hm1, hne1⟩
          · exact Or.inr ⟨orig, List.Mem.tail _ hm1, hid1, hbe⟩
      · rw [hEq] at hm
        cases hm with
        | head =>
          exact Or.inr ⟨x, List.Mem.head _, beq_iff_eq.mp hEq, rfl⟩
        | tail _ hmt =>
          left
          have hxid : x.id = target := beq_iff_eq.mp hEq
          exact ⟨List.Mem.tail _ hmt, fun hbt => hne b hmt (hxid.trans hbt.symm)⟩

private theorem setStatus_uniqueIds {env : List Binding} {target : Nat} {st : RegionStatus}
    (hUniq : env.Pairwise (fun b1 b2 => b1.id ≠ b2.id)) :
    (setStatus env target st).Pairwise (fun b1 b2 => b1.id ≠ b2.id) := by
  induction env with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    cases hUniq with
    | cons hne htail =>
      simp only [setStatus]
      cases hEq : (x.id == target)
      · refine List.Pairwise.cons ?_ (ih htail)
        intro b hb
        rcases setStatus_mem_back htail hb with ⟨hm, _⟩ | ⟨orig, hm, _, rfl⟩
        · exact hne b hm
        · exact hne orig hm
      · refine List.Pairwise.cons ?_ htail
        intro b hb
        exact hne b hb

private theorem setStatus_consume_envMono {env : List Binding} {target : Nat} {p : Binding}
    (hUniq : env.Pairwise (fun b1 b2 => b1.id ≠ b2.id))
    (hFind : findBinding env target = some p)
    (hKind : p.kind = .linearRegion) (hLive : p.status = .live) :
    EnvMono env (setStatus env target .moved) := by
  induction env with
  | nil => simp [findBinding] at hFind
  | cons x xs ih =>
    cases hUniq with
    | cons _ htail =>
      simp only [findBinding] at hFind
      simp only [setStatus]
      cases hEq : (x.id == target)
      · rw [hEq] at hFind
        exact EnvMono.cons rfl rfl rfl (Or.inl rfl) (ih htail hFind)
      · rw [hEq] at hFind
        injection hFind with hx
        subst hx
        exact EnvMono.cons rfl rfl rfl (Or.inr ⟨hKind, hLive, rfl⟩) (envMono_refl xs)

private theorem setStatus_nonlive_mutDisjoint {env : List Binding} {target : Nat} {st : RegionStatus}
    (hUniq : env.Pairwise (fun b1 b2 => b1.id ≠ b2.id))
    (hMut : env.Pairwise (fun b1 b2 =>
      isLiveWritable b1 → isLiveWritable b2 → ∀ a, inRange a b1.range → inRange a b2.range → False))
    (hNotLive : st ≠ .live) :
    (setStatus env target st).Pairwise (fun b1 b2 =>
      isLiveWritable b1 → isLiveWritable b2 → ∀ a, inRange a b1.range → inRange a b2.range → False) := by
  induction env with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    cases hUniq with
    | cons _ hUniqT =>
      cases hMut with
      | cons hHead hMutT =>
        simp only [setStatus]
        cases hEq : (x.id == target)
        · refine List.Pairwise.cons ?_ (ih hUniqT hMutT)
          intro b hb hwX hwB a haX haB
          rcases setStatus_mem_back hUniqT hb with ⟨hm, _⟩ | ⟨orig, _, _, rfl⟩
          · exact hHead b hm hwX hwB a haX haB
          · exact absurd hwB.1 hNotLive
        · refine List.Pairwise.cons ?_ hMutT
          intro b _ hwX
          exact absurd hwX.1 hNotLive

private theorem envInv_borrowRo_step {root : MemRange} {env : List Binding}
    {parent childId : Nat} {p : Binding} {newSt : RegionStatus}
    (hInv : EnvInv root env)
    (hFindP : findBinding env parent = some p)
    (hFresh : findBinding env childId = none)
    (hParentOk : p.status = .live ∨ ∃ k, p.status = .frozenRO k)
    (hNewSt : ∃ k, newSt = .frozenRO k) :
    EnvInv root (⟨childId, .sharedSlice, .live, p.range⟩ :: setStatus env parent newSt) := by
  rcases findBinding_mem hFindP with ⟨hpMem, hpId⟩
  rcases hNewSt with ⟨kNew, rfl⟩
  have hNotLive : RegionStatus.frozenRO kNew ≠ .live := by intro h; cases h
  have hFreshMem := findBinding_none_not_mem hFresh
  have hParentDisj : ∀ w ∈ env, w.id ≠ parent → isLiveWritable w →
      ∀ a, inRange a w.range → inRange a p.range → False := by
    intro w hwMem hwNe hwW a haW haP
    rcases hParentOk with hpLive | ⟨k, hpk⟩
    · cases hpKind : p.kind with
      | sharedSlice =>
        exact hInv.mutReadDisjoint w hwMem p hpMem hwW (Or.inl ⟨hpLive, hpKind⟩) a haW haP
      | linearRegion =>
        exact pairwise_symm_lookup hInv.uniqueIds hInv.mutDisjoint hwMem hpMem (hpId ▸ hwNe)
          hwW ⟨hpLive, Or.inl hpKind⟩ a haW haP
      | mutSlice =>
        exact pairwise_symm_lookup hInv.uniqueIds hInv.mutDisjoint hwMem hpMem (hpId ▸ hwNe)
          hwW ⟨hpLive, Or.inr hpKind⟩ a haW haP
    · exact hInv.mutReadDisjoint w hwMem p hpMem hwW (Or.inr ⟨k, hpk⟩) a haW haP
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    cases hb with
    | head => exact hInv.contained p hpMem
    | tail _ hmt =>
      rcases setStatus_mem_back hInv.uniqueIds hmt with ⟨hm, _⟩ | ⟨orig, hm, _, rfl⟩
      · exact hInv.contained b hm
      · exact hInv.contained orig hm
  · refine List.Pairwise.cons ?_ (setStatus_uniqueIds hInv.uniqueIds)
    intro b hb
    rcases setStatus_mem_back hInv.uniqueIds hb with ⟨hm, _⟩ | ⟨orig, hm, _, rfl⟩
    · exact (hFreshMem b hm).symm
    · exact (hFreshMem orig hm).symm
  · refine List.Pairwise.cons ?_ (setStatus_nonlive_mutDisjoint hInv.uniqueIds hInv.mutDisjoint hNotLive)
    intro _ _ hwC
    rcases hwC with ⟨_, hk | hk⟩ <;> cases hk
  · intro b1 hb1 b2 hb2 hw1 hr2 a ha1 ha2
    have hb1Tail : b1 ∈ setStatus env parent (.frozenRO kNew) := by
      cases hb1 with
      | head => rcases hw1 with ⟨_, hk | hk⟩ <;> cases hk
      | tail _ hmt => exact hmt
    rcases setStatus_mem_back hInv.uniqueIds hb1Tail with ⟨hb1Orig, hb1Ne⟩ | ⟨_, _, _, rfl⟩
    · cases hb2 with
      | head => exact hParentDisj b1 hb1Orig hb1Ne hw1 a ha1 ha2
      | tail _ hb2Tail =>
        rcases setStatus_mem_back hInv.uniqueIds hb2Tail with ⟨hb2Orig, _⟩ | ⟨orig, horigMem, horigId, rfl⟩
        · exact hInv.mutReadDisjoint b1 hb1Orig b2 hb2Orig hw1 hr2 a ha1 ha2
        · have heqP : orig = p := uniqueIds_eq_of_mem hInv.uniqueIds horigMem hpMem (horigId.trans hpId.symm)
          subst heqP
          exact hParentDisj b1 hb1Orig hb1Ne hw1 a ha1 ha2
    · exact absurd hw1.1 hNotLive

private theorem envInv_borrowMut_step {root : MemRange} {env : List Binding}
    {parent childId : Nat} {p : Binding}
    (hInv : EnvInv root env)
    (hFindP : findBinding env parent = some p)
    (hFresh : findBinding env childId = none)
    (hParentW : isLiveWritable p) :
    EnvInv root (⟨childId, .mutSlice, .live, p.range⟩ :: setStatus env parent .frozenMut) := by
  rcases findBinding_mem hFindP with ⟨hpMem, hpId⟩
  have hNotLive : RegionStatus.frozenMut ≠ .live := by intro h; cases h
  have hFreshMem := findBinding_none_not_mem hFresh
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    cases hb with
    | head => exact hInv.contained p hpMem
    | tail _ hmt =>
      rcases setStatus_mem_back hInv.uniqueIds hmt with ⟨hm, _⟩ | ⟨orig, hm, _, rfl⟩
      · exact hInv.contained b hm
      · exact hInv.contained orig hm
  · refine List.Pairwise.cons ?_ (setStatus_uniqueIds hInv.uniqueIds)
    intro b hb
    rcases setStatus_mem_back hInv.uniqueIds hb with ⟨hm, _⟩ | ⟨orig, hm, _, rfl⟩
    · exact (hFreshMem b hm).symm
    · exact (hFreshMem orig hm).symm
  · refine List.Pairwise.cons ?_ (setStatus_nonlive_mutDisjoint hInv.uniqueIds hInv.mutDisjoint hNotLive)
    intro b hb _ hwB a haC haB
    rcases setStatus_mem_back hInv.uniqueIds hb with ⟨hm, hne⟩ | ⟨_, _, _, rfl⟩
    · exact pairwise_symm_lookup hInv.uniqueIds hInv.mutDisjoint hpMem hm (hpId.symm ▸ hne.symm)
        hParentW hwB a haC haB
    · exact absurd hwB.1 hNotLive
  · intro b1 hb1 b2 hb2 hw1 hr2 a ha1 ha2
    have hb2Orig : b2 ∈ env := by
      cases hb2 with
      | head =>
        rcases hr2 with ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk
      | tail _ hmt =>
        rcases setStatus_mem_back hInv.uniqueIds hmt with ⟨hm, _⟩ | ⟨_, _, _, rfl⟩
        · exact hm
        · rcases hr2 with ⟨hs, _⟩ | ⟨_, hs⟩ <;> cases hs
    cases hb1 with
    | head =>
      exact hInv.mutReadDisjoint p hpMem b2 hb2Orig hParentW hr2 a ha1 ha2
    | tail _ hmt1 =>
      rcases setStatus_mem_back hInv.uniqueIds hmt1 with ⟨hm1, _⟩ | ⟨_, _, _, rfl⟩
      · exact hInv.mutReadDisjoint b1 hm1 b2 hb2Orig hw1 hr2 a ha1 ha2
      · exact absurd hw1.1 hNotLive

private theorem envInv_splitTwo_step {root : MemRange} {env : List Binding}
    {parent leftId rightId : Nat} {p : Binding} {lRange rRange : MemRange}
    (hInv : EnvInv root env)
    (hFindP : findBinding env parent = some p)
    (hFreshL : findBinding env leftId = none)
    (hFreshR : findBinding env rightId = none)
    (hLRNe : leftId ≠ rightId)
    (hParentW : isLiveWritable p)
    (hLNW : noWrapNat lRange)
    (hRNW : noWrapNat rRange)
    (hLSub : ∀ a, inRange a lRange → inRange a p.range)
    (hRSub : ∀ a, inRange a rRange → inRange a p.range)
    (hLRDisj : ∀ a, inRange a lRange → inRange a rRange → False) :
    EnvInv root
      (⟨leftId, .mutSlice, .live, lRange⟩ ::
       ⟨rightId, .mutSlice, .live, rRange⟩ ::
       setStatus env parent .frozenMut) := by
  rcases findBinding_mem hFindP with ⟨hpMem, hpId⟩
  have hNotLive : RegionStatus.frozenMut ≠ .live := by intro h; cases h
  have hFreshLMem := findBinding_none_not_mem hFreshL
  have hFreshRMem := findBinding_none_not_mem hFreshR
  have hpCont := (hInv.contained p hpMem).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    cases hb with
    | head => exact ⟨hLNW, fun a ha => hpCont a (hLSub a ha)⟩
    | tail _ hb' =>
      cases hb' with
      | head => exact ⟨hRNW, fun a ha => hpCont a (hRSub a ha)⟩
      | tail _ hmt =>
        rcases setStatus_mem_back hInv.uniqueIds hmt with ⟨hm, _⟩ | ⟨orig, hm, _, rfl⟩
        · exact hInv.contained b hm
        · exact hInv.contained orig hm
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (setStatus_uniqueIds hInv.uniqueIds))
    · intro b hb
      cases hb with
      | head => exact hLRNe
      | tail _ hmt =>
        rcases setStatus_mem_back hInv.uniqueIds hmt with ⟨hm, _⟩ | ⟨orig, hm, _, rfl⟩
        · exact (hFreshLMem b hm).symm
        · exact (hFreshLMem orig hm).symm
    · intro b hb
      rcases setStatus_mem_back hInv.uniqueIds hb with ⟨hm, _⟩ | ⟨orig, hm, _, rfl⟩
      · exact (hFreshRMem b hm).symm
      · exact (hFreshRMem orig hm).symm
  · refine List.Pairwise.cons ?_
      (List.Pairwise.cons ?_ (setStatus_nonlive_mutDisjoint hInv.uniqueIds hInv.mutDisjoint hNotLive))
    · intro b hb _ hwB a haL haB
      cases hb with
      | head => exact hLRDisj a haL haB
      | tail _ hmt =>
        rcases setStatus_mem_back hInv.uniqueIds hmt with ⟨hm, hne⟩ | ⟨_, _, _, rfl⟩
        · exact pairwise_symm_lookup hInv.uniqueIds hInv.mutDisjoint hpMem hm (hpId.symm ▸ hne.symm)
            hParentW hwB a (hLSub a haL) haB
        · exact absurd hwB.1 hNotLive
    · intro b hb _ hwB a haR haB
      rcases setStatus_mem_back hInv.uniqueIds hb with ⟨hm, hne⟩ | ⟨_, _, _, rfl⟩
      · exact pairwise_symm_lookup hInv.uniqueIds hInv.mutDisjoint hpMem hm (hpId.symm ▸ hne.symm)
          hParentW hwB a (hRSub a haR) haB
      · exact absurd hwB.1 hNotLive
  · intro b1 hb1 b2 hb2 hw1 hr2 a ha1 ha2
    have hb2Orig : b2 ∈ env := by
      cases hb2 with
      | head => rcases hr2 with ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk
      | tail _ hb2' =>
        cases hb2' with
        | head => rcases hr2 with ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk
        | tail _ hmt =>
          rcases setStatus_mem_back hInv.uniqueIds hmt with ⟨hm, _⟩ | ⟨_, _, _, rfl⟩
          · exact hm
          · rcases hr2 with ⟨hs, _⟩ | ⟨_, hs⟩ <;> cases hs
    cases hb1 with
    | head =>
      exact hInv.mutReadDisjoint p hpMem b2 hb2Orig hParentW hr2 a (hLSub a ha1) ha2
    | tail _ hb1' =>
      cases hb1' with
      | head =>
        exact hInv.mutReadDisjoint p hpMem b2 hb2Orig hParentW hr2 a (hRSub a ha1) ha2
      | tail _ hmt1 =>
        rcases setStatus_mem_back hInv.uniqueIds hmt1 with ⟨hm1, _⟩ | ⟨_, _, _, rfl⟩
        · exact hInv.mutReadDisjoint b1 hm1 b2 hb2Orig hw1 hr2 a ha1 ha2
        · exact absurd hw1.1 hNotLive

private theorem preservesOutside_trans {e1 e2 : List Binding} {m0 m1 m2 : Mem}
    (hMono : EnvMono e1 e2)
    (h01 : PreservesOutsideLiveWritable e1 m0 m1)
    (h12 : PreservesOutsideLiveWritable e2 m1 m2) :
    PreservesOutsideLiveWritable e1 m0 m2 := by
  intro a hOut1
  have hOut2 : ∀ b2 ∈ e2, isLiveWritable b2 → ¬ inRange a b2.range := by
    intro b2 hm2 hw2
    rcases envMono_mem_back hMono hm2 with ⟨b1, hm1, _, hk, hrg, hs⟩
    rw [hrg]
    exact hOut1 b1 hm1 (envMono_preserves_writable_back hk hs hw2)
  rw [h12 a hOut2, h01 a hOut1]

private theorem preservesOutside_lift_borrowRo {env : List Binding} {parent childId : Nat}
    {p : Binding} {newSt : RegionStatus} {m0 m1 : Mem}
    (hUniq : env.Pairwise (fun b1 b2 => b1.id ≠ b2.id))
    (hNotLive : newSt ≠ .live)
    (hPres : PreservesOutsideLiveWritable
      (⟨childId, .sharedSlice, .live, p.range⟩ :: setStatus env parent newSt) m0 m1) :
    PreservesOutsideLiveWritable env m0 m1 := by
  intro a hOut
  apply hPres a
  intro b hb hw
  cases hb with
  | head => rcases hw with ⟨_, hk | hk⟩ <;> cases hk
  | tail _ hmt =>
    rcases setStatus_mem_back hUniq hmt with ⟨hm, _⟩ | ⟨_, _, _, rfl⟩
    · exact hOut b hm hw
    · exact absurd hw.1 hNotLive

private theorem preservesOutside_lift_borrowMut {env : List Binding} {parent childId : Nat}
    {p : Binding} {m0 m1 : Mem}
    (hUniq : env.Pairwise (fun b1 b2 => b1.id ≠ b2.id))
    (hpMem : p ∈ env) (hpW : isLiveWritable p)
    (hPres : PreservesOutsideLiveWritable
      (⟨childId, .mutSlice, .live, p.range⟩ :: setStatus env parent .frozenMut) m0 m1) :
    PreservesOutsideLiveWritable env m0 m1 := by
  intro a hOut
  apply hPres a
  intro b hb hw
  cases hb with
  | head => exact hOut p hpMem hpW
  | tail _ hmt =>
    rcases setStatus_mem_back hUniq hmt with ⟨hm, _⟩ | ⟨_, _, _, rfl⟩
    · exact hOut b hm hw
    · cases hw.1

private theorem preservesOutside_lift_splitTwo {env : List Binding}
    {parent leftId rightId : Nat} {p : Binding} {lRange rRange : MemRange} {m0 m1 : Mem}
    (hUniq : env.Pairwise (fun b1 b2 => b1.id ≠ b2.id))
    (hpMem : p ∈ env) (hpW : isLiveWritable p)
    (hLSub : ∀ a, inRange a lRange → inRange a p.range)
    (hRSub : ∀ a, inRange a rRange → inRange a p.range)
    (hPres : PreservesOutsideLiveWritable
      (⟨leftId, .mutSlice, .live, lRange⟩ ::
       ⟨rightId, .mutSlice, .live, rRange⟩ ::
       setStatus env parent .frozenMut) m0 m1) :
    PreservesOutsideLiveWritable env m0 m1 := by
  intro a hOut
  apply hPres a
  intro b hb hw
  cases hb with
  | head => exact fun haL => hOut p hpMem hpW (hLSub a haL)
  | tail _ hb' =>
    cases hb' with
    | head => exact fun haR => hOut p hpMem hpW (hRSub a haR)
    | tail _ hmt =>
      rcases setStatus_mem_back hUniq hmt with ⟨hm, _⟩ | ⟨_, _, _, rfl⟩
      · exact hOut b hm hw
      · cases hw.1

mutual
/-- Core mutual soundness theorem for a single checked lexical-borrow statement. -/
theorem checkLexicalStmt_sound (root : MemRange) (env env' : List Binding)
    (s : LStmt) (m : Mem)
    (hInv : EnvInv root env)
    (hChk : checkLexicalStmt env s = some env') :
    EnvInv root env' ∧ EnvMono env env' ∧ PreservesOutsideLiveWritable env m (execLexicalStmt env m s) := by
  cases s with
  | loadU8 handle off =>
    simp only [checkLexicalStmt, execLexicalStmt] at hChk ⊢
    cases hFind : findBinding env handle with
    | none => rw [hFind] at hChk; cases hChk
    | some b =>
      rw [hFind] at hChk
      dsimp only at hChk
      cases hst : b.status <;> simp only [hst] at hChk
      · split at hChk
        · injection hChk with hEq; subst hEq
          exact ⟨hInv, envMono_refl _, fun _ _ => rfl⟩
        · cases hChk
      · split at hChk
        · injection hChk with hEq; subst hEq
          exact ⟨hInv, envMono_refl _, fun _ _ => rfl⟩
        · cases hChk
      · cases hChk
      · cases hChk
  | storeU8 handle off val =>
    simp only [checkLexicalStmt, execLexicalStmt] at hChk ⊢
    cases hFind : findBinding env handle with
    | none => rw [hFind] at hChk; cases hChk
    | some b =>
      rw [hFind] at hChk
      dsimp only at hChk ⊢
      rcases findBinding_mem hFind with ⟨hbMem, _⟩
      cases hKind : b.kind <;> simp only [hKind] at hChk
      · cases hSt : b.status <;> simp only [hSt] at hChk
        · split at hChk
          · rename_i hUlt
            injection hChk with hEq; subst hEq
            refine ⟨hInv, envMono_refl _, ?_⟩
            intro a hOut
            have hIn : inRange (b.range.1 + off) b.range :=
              ult_implies_inRange b.range off (hInv.contained b hbMem).1 hUlt
            have hNe : a ≠ b.range.1 + off := by
              intro hEqA; subst hEqA
              exact hOut b hbMem ⟨hSt, Or.inl hKind⟩ hIn
            exact writeU8_preserves_ne m (b.range.1 + off) a val hNe
          · cases hChk
        · cases hChk
        · cases hChk
        · cases hChk
      · cases hChk
      · cases hSt : b.status <;> simp only [hSt] at hChk
        · split at hChk
          · rename_i hUlt
            injection hChk with hEq; subst hEq
            refine ⟨hInv, envMono_refl _, ?_⟩
            intro a hOut
            have hIn : inRange (b.range.1 + off) b.range :=
              ult_implies_inRange b.range off (hInv.contained b hbMem).1 hUlt
            have hNe : a ≠ b.range.1 + off := by
              intro hEqA; subst hEqA
              exact hOut b hbMem ⟨hSt, Or.inr hKind⟩ hIn
            exact writeU8_preserves_ne m (b.range.1 + off) a val hNe
          · cases hChk
        · cases hChk
        · cases hChk
        · cases hChk
  | consume handle =>
    simp only [checkLexicalStmt, execLexicalStmt] at hChk ⊢
    cases hFind : findBinding env handle with
    | none => rw [hFind] at hChk; cases hChk
    | some b =>
      rw [hFind] at hChk
      dsimp only at hChk
      cases hKind : b.kind <;> simp only [hKind] at hChk
      · cases hSt : b.status <;> simp only [hSt] at hChk
        · injection hChk with hEq; subst hEq
          have hMono := setStatus_consume_envMono hInv.uniqueIds hFind hKind hSt
          exact ⟨envInv_of_envMono hInv hMono, hMono, fun _ _ => rfl⟩
        · cases hChk
        · cases hChk
        · cases hChk
      · cases hChk
      · cases hChk
  | borrowRo parent childId body =>
    simp only [checkLexicalStmt, execLexicalStmt] at hChk ⊢
    cases hFindP : findBinding env parent with
    | none => rw [hFindP] at hChk; cases hChk
    | some p =>
      rw [hFindP] at hChk
      dsimp only at hChk ⊢
      cases hFresh : findBinding env childId with
      | some _ => rw [hFresh] at hChk; cases hChk
      | none =>
        rw [hFresh] at hChk
        dsimp only at hChk
        cases hSt : p.status <;> simp only [hSt] at hChk ⊢
        · cases hBody : checkLexicalStmts (⟨childId, .sharedSlice, .live, p.range⟩ :: setStatus env parent (.frozenRO 1)) body with
          | none => rw [hBody] at hChk; cases hChk
          | some envOut =>
            rw [hBody] at hChk
            cases envOut with
            | nil => cases hChk
            | cons cOut rest =>
              injection hChk with hEq; subst hEq
              have hInv1 := envInv_borrowRo_step hInv hFindP hFresh (Or.inl hSt) ⟨1, rfl⟩
              rcases checkLexicalStmts_sound root _ _ body m hInv1 hBody with ⟨_, hMono1, hPres1⟩
              cases hMono1 with
              | cons _ _ _ _ hMonoTail =>
                have hFindAll : ∀ b ∈ env, b.id = parent → b.status = .live := by
                  intro b hm hid
                  rcases findBinding_mem hFindP with ⟨hpMem, hpId⟩
                  have heq := uniqueIds_eq_of_mem hInv.uniqueIds hm hpMem (hid.trans hpId.symm)
                  subst heq; exact hSt
                have hMonoRest := envMono_restore_parent hInv.uniqueIds hFindAll hMonoTail
                exact ⟨envInv_of_envMono hInv hMonoRest, hMonoRest,
                  preservesOutside_lift_borrowRo hInv.uniqueIds (by intro h; cases h) hPres1⟩
        · rename_i k
          cases hBody : checkLexicalStmts (⟨childId, .sharedSlice, .live, p.range⟩ :: setStatus env parent (.frozenRO (k + 1))) body with
          | none => rw [hBody] at hChk; cases hChk
          | some envOut =>
            rw [hBody] at hChk
            cases envOut with
            | nil => cases hChk
            | cons cOut rest =>
              injection hChk with hEq; subst hEq
              have hInv1 := envInv_borrowRo_step hInv hFindP hFresh (Or.inr ⟨k, hSt⟩) ⟨k + 1, rfl⟩
              rcases checkLexicalStmts_sound root _ _ body m hInv1 hBody with ⟨_, hMono1, hPres1⟩
              cases hMono1 with
              | cons _ _ _ _ hMonoTail =>
                have hFindAll : ∀ b ∈ env, b.id = parent → b.status = .frozenRO k := by
                  intro b hm hid
                  rcases findBinding_mem hFindP with ⟨hpMem, hpId⟩
                  have heq := uniqueIds_eq_of_mem hInv.uniqueIds hm hpMem (hid.trans hpId.symm)
                  subst heq; exact hSt
                have hMonoRest := envMono_restore_parent hInv.uniqueIds hFindAll hMonoTail
                exact ⟨envInv_of_envMono hInv hMonoRest, hMonoRest,
                  preservesOutside_lift_borrowRo hInv.uniqueIds (by intro h; cases h) hPres1⟩
        · cases hChk
        · cases hChk
  | borrowMut parent childId body =>
    simp only [checkLexicalStmt, execLexicalStmt] at hChk ⊢
    cases hFindP : findBinding env parent with
    | none => rw [hFindP] at hChk; cases hChk
    | some p =>
      rw [hFindP] at hChk
      dsimp only at hChk ⊢
      cases hFresh : findBinding env childId with
      | some _ => rw [hFresh] at hChk; cases hChk
      | none =>
        rw [hFresh] at hChk
        dsimp only at hChk
        cases hKind : p.kind <;> simp only [hKind] at hChk
        · cases hSt : p.status <;> simp only [hSt] at hChk
          · cases hBody : checkLexicalStmts (⟨childId, .mutSlice, .live, p.range⟩ :: setStatus env parent .frozenMut) body with
            | none => rw [hBody] at hChk; cases hChk
            | some envOut =>
              rw [hBody] at hChk
              cases envOut with
              | nil => cases hChk
              | cons cOut rest =>
                injection hChk with hEq; subst hEq
                have hpW : isLiveWritable p := ⟨hSt, Or.inl hKind⟩
                have hInv1 := envInv_borrowMut_step hInv hFindP hFresh hpW
                rcases checkLexicalStmts_sound root _ _ body m hInv1 hBody with ⟨_, hMono1, hPres1⟩
                cases hMono1 with
                | cons _ _ _ _ hMonoTail =>
                  have hFindAll : ∀ b ∈ env, b.id = parent → b.status = .live := by
                    intro b hm hid
                    rcases findBinding_mem hFindP with ⟨hpMem, hpId⟩
                    have heq := uniqueIds_eq_of_mem hInv.uniqueIds hm hpMem (hid.trans hpId.symm)
                    subst heq; exact hSt
                  have hMonoRest := envMono_restore_parent hInv.uniqueIds hFindAll hMonoTail
                  exact ⟨envInv_of_envMono hInv hMonoRest, hMonoRest,
                    preservesOutside_lift_borrowMut hInv.uniqueIds (findBinding_mem hFindP).1 hpW hPres1⟩
          · cases hChk
          · cases hChk
          · cases hChk
        · cases hChk
        · cases hSt : p.status <;> simp only [hSt] at hChk
          · cases hBody : checkLexicalStmts (⟨childId, .mutSlice, .live, p.range⟩ :: setStatus env parent .frozenMut) body with
            | none => rw [hBody] at hChk; cases hChk
            | some envOut =>
              rw [hBody] at hChk
              cases envOut with
              | nil => cases hChk
              | cons cOut rest =>
                injection hChk with hEq; subst hEq
                have hpW : isLiveWritable p := ⟨hSt, Or.inr hKind⟩
                have hInv1 := envInv_borrowMut_step hInv hFindP hFresh hpW
                rcases checkLexicalStmts_sound root _ _ body m hInv1 hBody with ⟨_, hMono1, hPres1⟩
                cases hMono1 with
                | cons _ _ _ _ hMonoTail =>
                  have hFindAll : ∀ b ∈ env, b.id = parent → b.status = .live := by
                    intro b hm hid
                    rcases findBinding_mem hFindP with ⟨hpMem, hpId⟩
                    have heq := uniqueIds_eq_of_mem hInv.uniqueIds hm hpMem (hid.trans hpId.symm)
                    subst heq; exact hSt
                  have hMonoRest := envMono_restore_parent hInv.uniqueIds hFindAll hMonoTail
                  exact ⟨envInv_of_envMono hInv hMonoRest, hMonoRest,
                    preservesOutside_lift_borrowMut hInv.uniqueIds (findBinding_mem hFindP).1 hpW hPres1⟩
          · cases hChk
          · cases hChk
          · cases hChk
  | splitMut parent mid leftId rightId body =>
    simp only [checkLexicalStmt, execLexicalStmt] at hChk ⊢
    cases hLR : (leftId == rightId)
    · rw [hLR] at hChk
      simp only [Bool.false_eq_true, ite_false] at hChk
      have hLRNe : leftId ≠ rightId := fun heq => by rw [heq, beq_self_eq_true] at hLR; cases hLR
      cases hFindP : findBinding env parent with
      | none => rw [hFindP] at hChk; cases hChk
      | some p =>
        rw [hFindP] at hChk
        dsimp only at hChk ⊢
        cases hFreshL : findBinding env leftId with
        | some _ => rw [hFreshL] at hChk; cases hChk
        | none =>
          rw [hFreshL] at hChk
          cases hFreshR : findBinding env rightId with
          | some _ => rw [hFreshR] at hChk; cases hChk
          | none =>
            rw [hFreshR] at hChk
            dsimp only at hChk
            cases hKind : p.kind <;> simp only [hKind] at hChk
            · cases hSt : p.status <;> simp only [hSt] at hChk
              · split at hChk
                · rename_i hMidDec
                  have hMid : mid.toNat ≤ p.range.2.toNat := of_decide_eq_true hMidDec
                  cases hBody : checkLexicalStmts
                    (⟨leftId, .mutSlice, .live, splitLeft p.range mid⟩ ::
                     ⟨rightId, .mutSlice, .live, splitRight p.range mid⟩ ::
                     setStatus env parent .frozenMut) body with
                  | none => rw [hBody] at hChk; cases hChk
                  | some envOut =>
                    rw [hBody] at hChk
                    cases envOut with
                    | nil => cases hChk
                    | cons _ tl =>
                      cases tl with
                      | nil => cases hChk
                      | cons _ rest =>
                        injection hChk with hEq; subst hEq
                        have hpMem := (findBinding_mem hFindP).1
                        have hpNW := (hInv.contained p hpMem).1
                        have hpW : isLiveWritable p := ⟨hSt, Or.inl hKind⟩
                        have hSubNW := splitMut_noWrap p.range mid hpNW hMid
                        have hSubDisj := splitMut_disjoint p.range mid hpNW hMid
                        have hInv1 := envInv_splitTwo_step hInv hFindP hFreshL hFreshR hLRNe hpW
                          hSubNW.1 hSubNW.2
                          (fun a ha => (hSubDisj.2 a).mp (Or.inl ha))
                          (fun a ha => (hSubDisj.2 a).mp (Or.inr ha))
                          hSubDisj.1
                        rcases checkLexicalStmts_sound root _ _ body m hInv1 hBody with ⟨_, hMono1, hPres1⟩
                        cases hMono1 with
                        | cons _ _ _ _ hMono2 =>
                          cases hMono2 with
                          | cons _ _ _ _ hMonoTail =>
                            have hFindAll : ∀ b ∈ env, b.id = parent → b.status = .live := by
                              intro b hm hid
                              have heq := uniqueIds_eq_of_mem hInv.uniqueIds hm hpMem (hid.trans (findBinding_mem hFindP).2.symm)
                              subst heq; exact hSt
                            have hMonoRest := envMono_restore_parent hInv.uniqueIds hFindAll hMonoTail
                            exact ⟨envInv_of_envMono hInv hMonoRest, hMonoRest,
                              preservesOutside_lift_splitTwo hInv.uniqueIds hpMem hpW
                                (fun a ha => (hSubDisj.2 a).mp (Or.inl ha))
                                (fun a ha => (hSubDisj.2 a).mp (Or.inr ha)) hPres1⟩
                · cases hChk
              · cases hChk
              · cases hChk
              · cases hChk
            · cases hChk
            · cases hSt : p.status <;> simp only [hSt] at hChk
              · split at hChk
                · rename_i hMidDec
                  have hMid : mid.toNat ≤ p.range.2.toNat := of_decide_eq_true hMidDec
                  cases hBody : checkLexicalStmts
                    (⟨leftId, .mutSlice, .live, splitLeft p.range mid⟩ ::
                     ⟨rightId, .mutSlice, .live, splitRight p.range mid⟩ ::
                     setStatus env parent .frozenMut) body with
                  | none => rw [hBody] at hChk; cases hChk
                  | some envOut =>
                    rw [hBody] at hChk
                    cases envOut with
                    | nil => cases hChk
                    | cons _ tl =>
                      cases tl with
                      | nil => cases hChk
                      | cons _ rest =>
                        injection hChk with hEq; subst hEq
                        have hpMem := (findBinding_mem hFindP).1
                        have hpNW := (hInv.contained p hpMem).1
                        have hpW : isLiveWritable p := ⟨hSt, Or.inr hKind⟩
                        have hSubNW := splitMut_noWrap p.range mid hpNW hMid
                        have hSubDisj := splitMut_disjoint p.range mid hpNW hMid
                        have hInv1 := envInv_splitTwo_step hInv hFindP hFreshL hFreshR hLRNe hpW
                          hSubNW.1 hSubNW.2
                          (fun a ha => (hSubDisj.2 a).mp (Or.inl ha))
                          (fun a ha => (hSubDisj.2 a).mp (Or.inr ha))
                          hSubDisj.1
                        rcases checkLexicalStmts_sound root _ _ body m hInv1 hBody with ⟨_, hMono1, hPres1⟩
                        cases hMono1 with
                        | cons _ _ _ _ hMono2 =>
                          cases hMono2 with
                          | cons _ _ _ _ hMonoTail =>
                            have hFindAll : ∀ b ∈ env, b.id = parent → b.status = .live := by
                              intro b hm hid
                              have heq := uniqueIds_eq_of_mem hInv.uniqueIds hm hpMem (hid.trans (findBinding_mem hFindP).2.symm)
                              subst heq; exact hSt
                            have hMonoRest := envMono_restore_parent hInv.uniqueIds hFindAll hMonoTail
                            exact ⟨envInv_of_envMono hInv hMonoRest, hMonoRest,
                              preservesOutside_lift_splitTwo hInv.uniqueIds hpMem hpW
                                (fun a ha => (hSubDisj.2 a).mp (Or.inl ha))
                                (fun a ha => (hSubDisj.2 a).mp (Or.inr ha)) hPres1⟩
                · cases hChk
              · cases hChk
              · cases hChk
              · cases hChk
    · rw [hLR] at hChk; cases hChk
  | splitOverlap parent lOff lLen rOff rLen leftId rightId body =>
    simp only [checkLexicalStmt, execLexicalStmt] at hChk ⊢
    cases hLR : (leftId == rightId)
    · rw [hLR] at hChk
      simp only [Bool.false_eq_true, ite_false] at hChk
      have hLRNe : leftId ≠ rightId := fun heq => by rw [heq, beq_self_eq_true] at hLR; cases hLR
      cases hFindP : findBinding env parent with
      | none => rw [hFindP] at hChk; cases hChk
      | some p =>
        rw [hFindP] at hChk
        dsimp only at hChk ⊢
        cases hFreshL : findBinding env leftId with
        | some _ => rw [hFreshL] at hChk; cases hChk
        | none =>
          rw [hFreshL] at hChk
          cases hFreshR : findBinding env rightId with
          | some _ => rw [hFreshR] at hChk; cases hChk
          | none =>
            rw [hFreshR] at hChk
            dsimp only at hChk
            cases hKind : p.kind <;> simp only [hKind] at hChk
            · cases hSt : p.status <;> simp only [hSt] at hChk
              · split at hChk
                · rename_i hCond
                  simp only [Bool.and_eq_true] at hCond
                  rcases hCond with ⟨⟨hSubL, hSubR⟩, hDisjB⟩
                  cases hBody : checkLexicalStmts
                    (⟨leftId, .mutSlice, .live, (p.range.1 + lOff, lLen)⟩ ::
                     ⟨rightId, .mutSlice, .live, (p.range.1 + rOff, rLen)⟩ ::
                     setStatus env parent .frozenMut) body with
                  | none => rw [hBody] at hChk; cases hChk
                  | some envOut =>
                    rw [hBody] at hChk
                    cases envOut with
                    | nil => cases hChk
                    | cons _ tl =>
                      cases tl with
                      | nil => cases hChk
                      | cons _ rest =>
                        injection hChk with hEq; subst hEq
                        have hpMem := (findBinding_mem hFindP).1
                        have hpNW := (hInv.contained p hpMem).1
                        have hpW : isLiveWritable p := ⟨hSt, Or.inl hKind⟩
                        have hL := subrangeValidB_sound p.range lOff lLen hpNW hSubL
                        have hR := subrangeValidB_sound p.range rOff rLen hpNW hSubR
                        have hLRDisj : ∀ a, inRange a (p.range.1 + lOff, lLen) →
                            inRange a (p.range.1 + rOff, rLen) → False :=
                          fun a haL haR => rangesDisjointB_sound _ _ a
                            (noWrapNat_implies_noWrapB _ hL.1)
                            (noWrapNat_implies_noWrapB _ hR.1) hDisjB haL haR
                        have hInv1 := envInv_splitTwo_step hInv hFindP hFreshL hFreshR hLRNe hpW
                          hL.1 hR.1 hL.2 hR.2 hLRDisj
                        rcases checkLexicalStmts_sound root _ _ body m hInv1 hBody with ⟨_, hMono1, hPres1⟩
                        cases hMono1 with
                        | cons _ _ _ _ hMono2 =>
                          cases hMono2 with
                          | cons _ _ _ _ hMonoTail =>
                            have hFindAll : ∀ b ∈ env, b.id = parent → b.status = .live := by
                              intro b hm hid
                              have heq := uniqueIds_eq_of_mem hInv.uniqueIds hm hpMem (hid.trans (findBinding_mem hFindP).2.symm)
                              subst heq; exact hSt
                            have hMonoRest := envMono_restore_parent hInv.uniqueIds hFindAll hMonoTail
                            exact ⟨envInv_of_envMono hInv hMonoRest, hMonoRest,
                              preservesOutside_lift_splitTwo hInv.uniqueIds hpMem hpW hL.2 hR.2 hPres1⟩
                · cases hChk
              · cases hChk
              · cases hChk
              · cases hChk
            · cases hChk
            · cases hSt : p.status <;> simp only [hSt] at hChk
              · split at hChk
                · rename_i hCond
                  simp only [Bool.and_eq_true] at hCond
                  rcases hCond with ⟨⟨hSubL, hSubR⟩, hDisjB⟩
                  cases hBody : checkLexicalStmts
                    (⟨leftId, .mutSlice, .live, (p.range.1 + lOff, lLen)⟩ ::
                     ⟨rightId, .mutSlice, .live, (p.range.1 + rOff, rLen)⟩ ::
                     setStatus env parent .frozenMut) body with
                  | none => rw [hBody] at hChk; cases hChk
                  | some envOut =>
                    rw [hBody] at hChk
                    cases envOut with
                    | nil => cases hChk
                    | cons _ tl =>
                      cases tl with
                      | nil => cases hChk
                      | cons _ rest =>
                        injection hChk with hEq; subst hEq
                        have hpMem := (findBinding_mem hFindP).1
                        have hpNW := (hInv.contained p hpMem).1
                        have hpW : isLiveWritable p := ⟨hSt, Or.inr hKind⟩
                        have hL := subrangeValidB_sound p.range lOff lLen hpNW hSubL
                        have hR := subrangeValidB_sound p.range rOff rLen hpNW hSubR
                        have hLRDisj : ∀ a, inRange a (p.range.1 + lOff, lLen) →
                            inRange a (p.range.1 + rOff, rLen) → False :=
                          fun a haL haR => rangesDisjointB_sound _ _ a
                            (noWrapNat_implies_noWrapB _ hL.1)
                            (noWrapNat_implies_noWrapB _ hR.1) hDisjB haL haR
                        have hInv1 := envInv_splitTwo_step hInv hFindP hFreshL hFreshR hLRNe hpW
                          hL.1 hR.1 hL.2 hR.2 hLRDisj
                        rcases checkLexicalStmts_sound root _ _ body m hInv1 hBody with ⟨_, hMono1, hPres1⟩
                        cases hMono1 with
                        | cons _ _ _ _ hMono2 =>
                          cases hMono2 with
                          | cons _ _ _ _ hMonoTail =>
                            have hFindAll : ∀ b ∈ env, b.id = parent → b.status = .live := by
                              intro b hm hid
                              have heq := uniqueIds_eq_of_mem hInv.uniqueIds hm hpMem (hid.trans (findBinding_mem hFindP).2.symm)
                              subst heq; exact hSt
                            have hMonoRest := envMono_restore_parent hInv.uniqueIds hFindAll hMonoTail
                            exact ⟨envInv_of_envMono hInv hMonoRest, hMonoRest,
                              preservesOutside_lift_splitTwo hInv.uniqueIds hpMem hpW hL.2 hR.2 hPres1⟩
                · cases hChk
              · cases hChk
              · cases hChk
              · cases hChk
    · rw [hLR] at hChk; cases hChk

/-- Core mutual soundness theorem for a checked statement sequence. -/
theorem checkLexicalStmts_sound (root : MemRange) (env env' : List Binding)
    (stmts : List LStmt) (m : Mem)
    (hInv : EnvInv root env)
    (hChk : checkLexicalStmts env stmts = some env') :
    EnvInv root env' ∧ EnvMono env env' ∧ PreservesOutsideLiveWritable env m (execLexicalStmts env m stmts) := by
  cases stmts with
  | nil =>
    simp only [checkLexicalStmts, execLexicalStmts] at hChk ⊢
    injection hChk with hEq; subst hEq
    exact ⟨hInv, envMono_refl _, fun _ _ => rfl⟩
  | cons s ss =>
    simp only [checkLexicalStmts, execLexicalStmts] at hChk ⊢
    cases hStep : checkLexicalStmt env s with
    | none => rw [hStep] at hChk; cases hChk
    | some env1 =>
      rw [hStep] at hChk
      dsimp only at hChk ⊢
      rcases checkLexicalStmt_sound root env env1 s m hInv hStep with ⟨hInv1, hMono1, hPres1⟩
      rcases checkLexicalStmts_sound root env1 env' ss (execLexicalStmt env m s) hInv1 hChk with
        ⟨hInv2, hMono2, hPres2⟩
      exact ⟨hInv2, envMono_trans hMono1 hMono2, preservesOutside_trans hMono1 hPres1 hPres2⟩
end

/-- Theorem 4: Top-level soundness of `checkLexicalStmts`:
Every accepted lexical-borrow sequence preserves pairwise disjointness of all live `MutSlice`s,
never mutates any active `SharedSlice`, and preserves EVERY byte outside the root `LinearRegion`. -/
theorem lexicalBorrow_checker_sound
    (root : MemRange) (env env' : List Binding) (stmts : List LStmt) (m : Mem)
    (hInv : EnvInv root env)
    (hChk : checkLexicalStmts env stmts = some env') :
    EnvInv root env' ∧
    (∀ s ∈ env, isReadProtected s →
      ∀ a : BitVec 64, inRange a s.range → execLexicalStmts env m stmts a = m a) ∧
    memFramePreserved m (execLexicalStmts env m stmts) [root] := by
  rcases checkLexicalStmts_sound root env env' stmts m hInv hChk with ⟨hInv', _, hPres⟩
  refine ⟨hInv', ?_, ?_⟩
  · intro s hsMem hsProt a haS
    apply hPres a
    intro b hbMem hbW haB
    exact hInv.mutReadDisjoint b hbMem s hsMem hbW hsProt a haB haS
  · intro a hOutList
    have hOutRoot : ¬ inRange a root := hOutList root (List.Mem.head _)
    apply hPres a
    intro b hbMem _ haB
    exact hOutRoot ((hInv.contained b hbMem).2 a haB)

/-- Corollary for a complete top-level `checkProgram` run from root `LinearRegion` `root`. -/
theorem checkProgram_preserves_caller_frame
    (root : MemRange) (stmts : List LStmt) (m : Mem)
    (hOk : checkProgram root stmts = true) :
    memFramePreserved m (execLexicalStmts [⟨0, .linearRegion, .live, root⟩] m stmts) [root] := by
  unfold checkProgram at hOk
  split at hOk
  · rename_i hNWDec
    have hNW : noWrapNat root := (noWrapDec_iff root).mp hNWDec
    cases hChk : checkLexicalStmts [⟨0, .linearRegion, .live, root⟩] stmts with
    | none => rw [hChk] at hOk; cases hOk
    | some envEnd =>
      have hInv0 : EnvInv root [⟨0, .linearRegion, .live, root⟩] := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro b hb; cases hb with
          | head => exact ⟨hNW, fun _ h => h⟩
          | tail _ h => cases h
        · exact List.Pairwise.cons (by simp) List.Pairwise.nil
        · exact List.Pairwise.cons (by simp) List.Pairwise.nil
        · intro b1 h1 b2 h2 _ hr2
          cases h2 with
          | head => rcases hr2 with ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk
          | tail _ h => cases h
      exact (lexicalBorrow_checker_sound root _ envEnd stmts m hInv0 hChk).2.2
  · cases hOk

/-! ## 5. Fail-Closed Negative Controls -/

/-- Negative Control 1: Overlapping sub-slices `[0..32)` and `[16..48)` inside `[0x1000, 0x1040)`
are statically rejected (`false`). -/
theorem neg_overlapping_split_rejected :
    checkProgram (0x1000#64, 64#64)
      [ .splitOverlap 0 0#64 32#64 16#64 32#64 1 2
          [ .storeU8 1 16#64 0xAA, .storeU8 2 0#64 0xBB ]
      , .consume 0 ] = false := by
  decide

/-- Negative Control 2: Storing through a `SharedSlice` created by `borrowRo` is rejected. -/
theorem neg_write_through_shared_borrow_rejected :
    checkProgram (0x1000#64, 64#64)
      [ .borrowRo 0 1 [ .storeU8 1 0#64 0x42 ]
      , .consume 0 ] = false := by
  decide

/-- Negative Control 3: Leaving the root `LinearRegion` unconsumed (`linear leak`) is rejected. -/
theorem neg_linear_leak_rejected :
    checkProgram (0x1000#64, 64#64)
      [ .borrowMut 0 1 [ .storeU8 1 0#64 0x07 ] ] = false := by
  decide

/-- Negative Control 4: Accessing parent handle `0` while exclusively borrowed by `splitMut`
is rejected. -/
theorem neg_parent_access_while_borrowed_rejected :
    checkProgram (0x1000#64, 64#64)
      [ .splitMut 0 16#64 1 2
          [ .loadU8 0 0#64, .storeU8 1 0#64 0x01 ]
      , .consume 0 ] = false := by
  decide

/-- Positive Sanity Control: Nested 3-way `[header | payload | mac]` split + `borrowRo` +
`borrowMut` + linear `consume` is accepted by `checkProgram`. -/
theorem pos_nested_three_way_program_accepted :
    checkProgram (0x1000#64, 64#64)
      [ .splitMut 0 16#64 1 2
          [ .storeU8 1 0#64 0x11
          , .splitMut 2 32#64 3 4
              [ .loadU8 1 0#64
              , .storeU8 3 0#64 0x22
              , .storeU8 4 0#64 0x33 ] ]
      , .borrowRo 0 5 [ .loadU8 5 0#64 ]
      , .borrowMut 0 6 [ .storeU8 6 8#64 0x44 ]
      , .consume 0 ] = true := by
  decide

end NobleLexicalBorrowSound
