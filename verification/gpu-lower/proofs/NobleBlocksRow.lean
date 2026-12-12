import NobleBlocksLevenshtein

/-!
# Specialized first row and lower-lane congruence for the native x86 Blocks kernel

`NobleByteLev.Blocks` models a row of 64-bit words with the general update
`scan`/`emit`.  The native kernel computes the first row of the distance matrix
with a specialized single-word sequence instead: for a match mask `eq` it
builds `first eq` from `eq &&& (0 - eq)`, the least significant set bit of
`eq`.  `first_ok` proves that this specialized word equals the general update
applied to the seeded row `initial`.

The second half isolates what a native word needs to reproduce a lane of the
general update: the two previous planes may only agree with the abstract row
on the lanes `j < n` that the word actually uses (a partial trailing word has
arbitrary unused lanes).  `lower_lane_congr` proves that agreement on those
lanes, together with the match mask on the same lanes and the incoming
`Cell`, determines both the outgoing `r` plane and the emit planes on `j < n`.
-/
set_option autoImplicit false
-- Every initial-row bit computation uses the same reduction set; a few of its
-- entries apply to only one of the four projected planes.
set_option linter.unusedSimpArgs false

namespace NobleByteLev.Blocks.Native

open NobleByteLev.Packed (Cell Planes Chunk lane eqMask zero)
open NobleByteLev (Word inject shiftIn)
open NobleByteLev.Blocks (Scan scan emit initial)

/-! ### Bit bookkeeping -/

/-- `low x i` is true when some bit strictly below `i` is set in `x`. -/
def low (x : Word) (i : Nat) : Bool := decide (∃ j, j < i ∧ x.getLsbD j = true)

theorem low_zero (x : Word) : low x 0 = false := by
  simp [low]

theorem low_succ (x : Word) (i : Nat) : low x (i+1) = (low x i || x.getLsbD i) := by
  unfold low
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | rfl
    · exact Or.inl ⟨j, h', h⟩
    · exact Or.inr h
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, by omega, h⟩
    · exact ⟨i, by omega, h⟩

theorem low_congr {x y : Word} {i : Nat} (h : ∀ j, j < i → x.getLsbD j = y.getLsbD j) :
    low x i = low y i := by
  unfold low
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hb⟩
    exact ⟨j, hj, by rw [← h j hj]; exact hb⟩
  · rintro ⟨j, hj, hb⟩
    exact ⟨j, hj, by rw [h j hj]; exact hb⟩

theorem allOnes_getLsbD (j : Nat) (hj : j < 64) :
    (BitVec.allOnes 64).getLsbD j = true := by
  rw [BitVec.getLsbD_allOnes]; simp; omega

/-- The carry out of `i` for `allOnes + y` records whether any lower bit of `y`
is set. -/
theorem carry_allOnes (y : Word) (i : Nat) (hi : i ≤ 64) :
    BitVec.carry i (BitVec.allOnes 64) y false = low y i := by
  induction i with
  | zero => simp [low_zero]
  | succ i ih =>
    rw [BitVec.carry_succ, ih (by omega), allOnes_getLsbD i (by omega)]
    change ((true && y.getLsbD i) || (true && low y i) || (y.getLsbD i && low y i)) = _
    rw [show low y (i+1) = (low y i || y.getLsbD i) from low_succ y i]
    cases y.getLsbD i <;> cases low y i <;> rfl

theorem low_and_allOnes (e : Word) (i : Nat) (hi : i ≤ 64) :
    low ((BitVec.allOnes 64) &&& e) i = low e i := by
  apply low_congr
  intro j hj
  rw [BitVec.getLsbD_and, allOnes_getLsbD j (by omega)]
  rfl

/-- Bit `i` of the two's complement negation: the sign bit is flipped exactly
when a strictly lower bit of the input is set. -/
theorem neg_getLsbD (x : Word) (i : Nat) (hi : i < 64) :
    (-x).getLsbD i = (x.getLsbD i ^^ low x i) := by
  rw [BitVec.getLsbD_neg]
  have h64 : decide (i < 64) = true := by simp; omega
  rw [h64]
  simp [low]

/-! ### The specialized first row -/

/-- The first row as produced by the x86 single-word kernel: `hit` is the least
significant set bit of the match mask. -/
def first (eq : Word) : Planes :=
  let hit := eq &&& (0 - eq)
  ⟨hit ^^^ 1, (hit ||| 1) ^^^ (-1)⟩

/-- Bit `i` of `eq &&& (0 - eq)` is `eq`'s bit `i` when no lower bit is set. -/
theorem hit_getLsbD (e : Word) (i : Nat) (hi : i < 64) :
    (e &&& (0 - e)).getLsbD i = (e.getLsbD i && !low e i) := by
  rw [BitVec.getLsbD_and]
  change (e.getLsbD i && (-e).getLsbD i) = _
  rw [neg_getLsbD e i hi]
  cases e.getLsbD i <;> cases low e i <;> rfl

theorem scan_initial_lo (e : Word) (j : Nat) (hj : j < 64) :
    (scan initial e false).r.lo.getLsbD j = !(e.getLsbD j || low e j) := by
  simp only [scan, initial, inject, BitVec.ofNat_eq_ofNat, BitVec.ofBool_false, BitVec.setWidth_zero,
    BitVec.add_zero, BitVec.getLsbD_add hj, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_zero, allOnes_getLsbD j hj,
    carry_allOnes ((BitVec.allOnes 64) &&& e) j (by omega),
    low_and_allOnes e j (by omega)]
  cases e.getLsbD j <;> cases low e j <;> rfl

theorem scan_initial_hi (e : Word) (j : Nat) (hj : j < 64) :
    (scan initial e false).r.hi.getLsbD j = (e.getLsbD j || low e j) := by
  simp only [scan, initial, inject, BitVec.ofNat_eq_ofNat, BitVec.ofBool_false, BitVec.setWidth_zero,
    BitVec.add_zero, BitVec.getLsbD_add hj, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_zero, allOnes_getLsbD j hj,
    carry_allOnes ((BitVec.allOnes 64) &&& e) j (by omega),
    low_and_allOnes e j (by omega)]
  cases e.getLsbD j <;> cases low e j <;> rfl

theorem scan_initial_advance (e : Word) (j : Nat) (hj : j < 64) :
    (scan initial e false).advance.getLsbD j = !(e.getLsbD j || low e j) := by
  simp only [scan, initial, inject, BitVec.ofNat_eq_ofNat, BitVec.ofBool_false, BitVec.setWidth_zero,
    BitVec.add_zero, BitVec.getLsbD_add hj, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_zero, allOnes_getLsbD j hj,
    carry_allOnes ((BitVec.allOnes 64) &&& e) j (by omega),
    low_and_allOnes e j (by omega)]
  cases e.getLsbD j <;> cases low e j <;> rfl

theorem scan_initial_carries (e : Word) (j : Nat) (hj : j < 64) :
    (scan initial e false).carries.getLsbD j = low e j := by
  simp only [scan, initial, inject, BitVec.ofNat_eq_ofNat, BitVec.ofBool_false, BitVec.setWidth_zero,
    BitVec.add_zero, BitVec.getLsbD_add hj, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_zero, allOnes_getLsbD j hj,
    carry_allOnes ((BitVec.allOnes 64) &&& e) j (by omega),
    low_and_allOnes e j (by omega)]
  cases e.getLsbD j <;> cases low e j <;> rfl

/-! ### Emit bits -/

theorem shiftIn_bit_zero (w : Word) (b : Bool) : (shiftIn w b 0).getLsbD 0 = b := by
  simp [shiftIn, inject]

theorem shiftIn_bit_succ (w : Word) (b : Bool) (k : Nat) (hk : k+1 < 64) :
    (shiftIn w b 0).getLsbD (k+1) = w.getLsbD k := by
  simp only [shiftIn, inject, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hk,
    BitVec.getLsbD_ofBool, BitVec.getLsbD_setWidth]
  simp

theorem emit_lo_zero (s : Scan) (edge : Bool) :
    (emit s edge).lo.getLsbD 0 = (edge ^^ s.advance.getLsbD 0) := by
  simp only [emit, BitVec.getLsbD_xor, shiftIn_bit_zero]

theorem emit_lo_succ (s : Scan) (edge : Bool) (k : Nat) (hk : k+1 < 64) :
    (emit s edge).lo.getLsbD (k+1) = (s.r.lo.getLsbD k ^^ s.advance.getLsbD (k+1)) := by
  simp only [emit, BitVec.getLsbD_xor, shiftIn_bit_succ _ _ _ hk]

theorem emit_hi_zero (s : Scan) (edge : Bool) :
    (emit s edge).hi.getLsbD 0 = (s.carries.getLsbD 0 || (edge && s.advance.getLsbD 0)) := by
  simp only [emit, BitVec.getLsbD_or, BitVec.getLsbD_and, shiftIn_bit_zero]

theorem emit_hi_succ (s : Scan) (edge : Bool) (k : Nat) (hk : k+1 < 64) :
    (emit s edge).hi.getLsbD (k+1) =
      (s.carries.getLsbD (k+1) || (s.r.lo.getLsbD k && s.advance.getLsbD (k+1))) := by
  simp only [emit, BitVec.getLsbD_or, BitVec.getLsbD_and, shiftIn_bit_succ _ _ _ hk]

theorem first_lo_zero (hit : Word) : (hit ^^^ 1).getLsbD 0 = !hit.getLsbD 0 := by
  simp only [BitVec.ofNat_eq_ofNat]
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_one]
  simp

theorem first_lo_succ (hit : Word) (k : Nat) (_hk : k+1 < 64) :
    (hit ^^^ 1).getLsbD (k+1) = hit.getLsbD (k+1) := by
  simp only [BitVec.ofNat_eq_ofNat]
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_one]
  simp

theorem first_hi_zero (hit : Word) : ((hit ||| 1) ^^^ (-1)).getLsbD 0 = false := by
  simp only [BitVec.ofNat_eq_ofNat]
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_one, BitVec.neg_one_eq_allOnes,
    BitVec.getLsbD_allOnes]
  simp

theorem first_hi_succ (hit : Word) (k : Nat) (hk : k+1 < 64) :
    ((hit ||| 1) ^^^ (-1)).getLsbD (k+1) = !hit.getLsbD (k+1) := by
  simp only [BitVec.ofNat_eq_ofNat]
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_one, BitVec.neg_one_eq_allOnes,
    BitVec.getLsbD_allOnes]
  have h : decide (k + 1 < 64) = true := by simp; omega
  rw [h]
  cases hit.getLsbD (k+1) <;> rfl

theorem planes_ext {a b : Planes} (h : a.lo = b.lo) (h' : a.hi = b.hi) : a = b := by
  obtain ⟨al, ah⟩ := a
  obtain ⟨bl, bh⟩ := b
  simp_all

/-- The specialized first row equals `emit` of the general scan seeded with
`initial`, for an arbitrary 64-bit match mask. -/
theorem first_ok (eq : Word) : first eq = emit (scan initial eq false) false := by
  apply planes_ext
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rcases j with _ | k
    · simp only [first]
      rw [first_lo_zero (eq &&& (0 - eq)), hit_getLsbD eq 0 (by decide),
        emit_lo_zero (scan initial eq false) false,
        scan_initial_advance eq 0 (by decide)]
      simp [low_zero]
    · simp only [first]
      rw [first_lo_succ (eq &&& (0 - eq)) k hj, hit_getLsbD eq (k+1) hj,
        emit_lo_succ (scan initial eq false) false k hj,
        scan_initial_advance eq (k+1) hj, scan_initial_lo eq k (by omega)]
      rw [show low eq (k+1) = (low eq k || eq.getLsbD k) from low_succ eq k]
      cases low eq k <;> cases eq.getLsbD k <;> cases eq.getLsbD (k+1) <;> rfl
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rcases j with _ | k
    · simp only [first]
      rw [first_hi_zero (eq &&& (0 - eq)),
        emit_hi_zero (scan initial eq false) false,
        scan_initial_carries eq 0 (by decide)]
      simp [low_zero]
    · simp only [first]
      rw [first_hi_succ (eq &&& (0 - eq)) k hj, hit_getLsbD eq (k+1) hj,
        emit_hi_succ (scan initial eq false) false k hj,
        scan_initial_carries eq (k+1) hj, scan_initial_lo eq k (by omega),
        scan_initial_advance eq (k+1) hj]
      rw [show low eq (k+1) = (low eq k || eq.getLsbD k) from low_succ eq k]
      cases low eq k <;> cases eq.getLsbD k <;> cases eq.getLsbD (k+1) <;> rfl

/-! ### Lower-lane congruence

The native kernel may process a partial trailing word: lanes at and above the
used prefix are arbitrary.  These lemmas show that only the used prefix (and
the match mask and incoming cell, lane for lane) can influence the used prefix
of the next word. -/

/-- Carry lookahead below `i` depends only on the input bits below `i`. -/
theorem carry_congr {x x' y y' : Word} {i : Nat}
    (hx : ∀ j, j < i → x.getLsbD j = x'.getLsbD j)
    (hy : ∀ j, j < i → y.getLsbD j = y'.getLsbD j) (c : Bool) :
    BitVec.carry i x y c = BitVec.carry i x' y' c := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [BitVec.carry_succ, BitVec.carry_succ,
      ih (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega)),
      hx i (by omega), hy i (by omega)]

theorem scan_lo_congr (hh hh' : Planes) (eq eq' : Word) (cin : Bool) (j : Nat) (hj : j < 64)
    (hlo : ∀ i, i ≤ j → hh.lo.getLsbD i = hh'.lo.getLsbD i)
    (hhi : ∀ i, i ≤ j → hh.hi.getLsbD i = hh'.hi.getLsbD i)
    (he : ∀ i, i ≤ j → eq.getLsbD i = eq'.getLsbD i) :
    (scan hh eq cin).r.lo.getLsbD j = (scan hh' eq' cin).r.lo.getLsbD j := by
  have hcarry : BitVec.carry j hh.hi (hh.hi &&& eq) cin
      = BitVec.carry j hh'.hi (hh'.hi &&& eq') cin := by
    apply carry_congr
    · exact fun i hi => hhi i (Nat.le_of_lt hi)
    · intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hhi i (Nat.le_of_lt hi),
        he i (Nat.le_of_lt hi)]
  simp only [scan, inject, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_add_add_bool hj]
  rw [hcarry, hlo j (Nat.le_refl j), hhi j (Nat.le_refl j), he j (Nat.le_refl j)]

theorem scan_hi_congr (hh hh' : Planes) (eq eq' : Word) (cin : Bool) (j : Nat) (hj : j < 64)
    (_hlo : ∀ i, i ≤ j → hh.lo.getLsbD i = hh'.lo.getLsbD i)
    (hhi : ∀ i, i ≤ j → hh.hi.getLsbD i = hh'.hi.getLsbD i)
    (he : ∀ i, i ≤ j → eq.getLsbD i = eq'.getLsbD i) :
    (scan hh eq cin).r.hi.getLsbD j = (scan hh' eq' cin).r.hi.getLsbD j := by
  have hcarry : BitVec.carry j hh.hi (hh.hi &&& eq) cin
      = BitVec.carry j hh'.hi (hh'.hi &&& eq') cin := by
    apply carry_congr
    · exact fun i hi => hhi i (Nat.le_of_lt hi)
    · intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hhi i (Nat.le_of_lt hi),
        he i (Nat.le_of_lt hi)]
  simp only [scan, inject, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_add_add_bool hj]
  rw [hcarry, hhi j (Nat.le_refl j), he j (Nat.le_refl j)]

theorem scan_advance_congr (hh hh' : Planes) (eq eq' : Word) (cin : Bool) (j : Nat) (hj : j < 64)
    (hlo : ∀ i, i ≤ j → hh.lo.getLsbD i = hh'.lo.getLsbD i)
    (hhi : ∀ i, i ≤ j → hh.hi.getLsbD i = hh'.hi.getLsbD i)
    (he : ∀ i, i ≤ j → eq.getLsbD i = eq'.getLsbD i) :
    (scan hh eq cin).advance.getLsbD j = (scan hh' eq' cin).advance.getLsbD j := by
  have hcarry : BitVec.carry j hh.hi (hh.hi &&& eq) cin
      = BitVec.carry j hh'.hi (hh'.hi &&& eq') cin := by
    apply carry_congr
    · exact fun i hi => hhi i (Nat.le_of_lt hi)
    · intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hhi i (Nat.le_of_lt hi),
        he i (Nat.le_of_lt hi)]
  simp only [scan, inject, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_add_add_bool hj]
  rw [hcarry, hlo j (Nat.le_refl j), hhi j (Nat.le_refl j), he j (Nat.le_refl j)]

theorem scan_carries_congr (hh hh' : Planes) (eq eq' : Word) (cin : Bool) (j : Nat) (hj : j < 64)
    (_hlo : ∀ i, i ≤ j → hh.lo.getLsbD i = hh'.lo.getLsbD i)
    (hhi : ∀ i, i ≤ j → hh.hi.getLsbD i = hh'.hi.getLsbD i)
    (he : ∀ i, i ≤ j → eq.getLsbD i = eq'.getLsbD i) :
    (scan hh eq cin).carries.getLsbD j = (scan hh' eq' cin).carries.getLsbD j := by
  have hcarry : BitVec.carry j hh.hi (hh.hi &&& eq) cin
      = BitVec.carry j hh'.hi (hh'.hi &&& eq') cin := by
    apply carry_congr
    · exact fun i hi => hhi i (Nat.le_of_lt hi)
    · intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hhi i (Nat.le_of_lt hi),
        he i (Nat.le_of_lt hi)]
  simp only [scan, inject, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_add_add_bool hj]
  rw [hcarry, hhi j (Nat.le_refl j), he j (Nat.le_refl j)]

theorem emit_lo_congr (s s' : Scan) (edge : Bool) (j : Nat) (hj : j < 64)
    (rlo : ∀ i, i ≤ j → s.r.lo.getLsbD i = s'.r.lo.getLsbD i)
    (adv : s.advance.getLsbD j = s'.advance.getLsbD j) :
    (emit s edge).lo.getLsbD j = (emit s' edge).lo.getLsbD j := by
  cases j with
  | zero =>
    rw [emit_lo_zero s edge, emit_lo_zero s' edge, adv]
  | succ k =>
    rw [emit_lo_succ s edge k hj, emit_lo_succ s' edge k hj, rlo k (by omega), adv]

theorem emit_hi_congr (s s' : Scan) (edge : Bool) (j : Nat) (hj : j < 64)
    (rlo : ∀ i, i ≤ j → s.r.lo.getLsbD i = s'.r.lo.getLsbD i)
    (adv : s.advance.getLsbD j = s'.advance.getLsbD j)
    (car : s.carries.getLsbD j = s'.carries.getLsbD j) :
    (emit s edge).hi.getLsbD j = (emit s' edge).hi.getLsbD j := by
  cases j with
  | zero =>
    rw [emit_hi_zero s edge, emit_hi_zero s' edge, adv, car]
  | succ k =>
    rw [emit_hi_succ s edge k hj, emit_hi_succ s' edge k hj, rlo k (by omega), adv, car]

theorem digits_ext {a b : Cell} (h : a.lo = b.lo) (h' : a.hi = b.hi) : a = b := by
  obtain ⟨al, ah⟩ := a
  obtain ⟨bl, bh⟩ := b
  simp_all

theorem lane_lo {a b : Planes} {j : Nat} (h : lane a j = lane b j) :
    a.lo.getLsbD j = b.lo.getLsbD j := by
  simpa [lane] using congrArg (fun c : Cell => c.lo) h

theorem lane_hi {a b : Planes} {j : Nat} (h : lane a j = lane b j) :
    a.hi.getLsbD j = b.hi.getLsbD j := by
  simpa [lane] using congrArg (fun c : Cell => c.hi) h

/-- The outgoing `r` plane of the general update agrees on the used lanes when
the two input plane words agree there, bit for bit. -/
theorem scan_lane_congr (hh hh' : Planes) (eq eq' : Word) (cin : Bool) (n : Nat) (hn : n ≤ 64)
    (hl : ∀ j, j < n → lane hh j = lane hh' j)
    (he : ∀ j, j < n → eq.getLsbD j = eq'.getLsbD j) :
    ∀ j, j < n → lane (scan hh eq cin).r j = lane (scan hh' eq' cin).r j := by
  intro j hj
  have hlo : ∀ i, i ≤ j → hh.lo.getLsbD i = hh'.lo.getLsbD i :=
    fun i hi => lane_lo (hl i (by omega))
  have hhi : ∀ i, i ≤ j → hh.hi.getLsbD i = hh'.hi.getLsbD i :=
    fun i hi => lane_hi (hl i (by omega))
  have he' : ∀ i, i ≤ j → eq.getLsbD i = eq'.getLsbD i :=
    fun i hi => he i (by omega)
  apply digits_ext
  · exact scan_lo_congr hh hh' eq eq' cin j (by omega) hlo hhi he'
  · exact scan_hi_congr hh hh' eq eq' cin j (by omega) hlo hhi he'

/-- The emit planes of the general update agree on the used lanes under the same
lower-lane hypotheses. -/
theorem emit_lane_congr (hh hh' : Planes) (eq eq' : Word) (c : Cell) (n : Nat) (hn : n ≤ 64)
    (hl : ∀ j, j < n → lane hh j = lane hh' j)
    (he : ∀ j, j < n → eq.getLsbD j = eq'.getLsbD j) :
    ∀ j, j < n →
      lane (emit (scan hh eq c.hi) c.lo) j = lane (emit (scan hh' eq' c.hi) c.lo) j := by
  intro j hj
  have hlo : ∀ i, i ≤ j → hh.lo.getLsbD i = hh'.lo.getLsbD i :=
    fun i hi => lane_lo (hl i (by omega))
  have hhi : ∀ i, i ≤ j → hh.hi.getLsbD i = hh'.hi.getLsbD i :=
    fun i hi => lane_hi (hl i (by omega))
  have he' : ∀ i, i ≤ j → eq.getLsbD i = eq'.getLsbD i :=
    fun i hi => he i (by omega)
  have rlo : ∀ i, i ≤ j →
      (scan hh eq c.hi).r.lo.getLsbD i = (scan hh' eq' c.hi).r.lo.getLsbD i :=
    fun i hi => scan_lo_congr hh hh' eq eq' c.hi i (by omega)
      (fun x hx => hlo x (by omega)) (fun x hx => hhi x (by omega)) (fun x hx => he' x (by omega))
  have adv := scan_advance_congr hh hh' eq eq' c.hi j (by omega) hlo hhi he'
  have car := scan_carries_congr hh hh' eq eq' c.hi j (by omega) hlo hhi he'
  apply digits_ext
  · exact emit_lo_congr (scan hh eq c.hi) (scan hh' eq' c.hi) c.lo j (by omega) rlo adv
  · exact emit_hi_congr (scan hh eq c.hi) (scan hh' eq' c.hi) c.lo j (by omega) rlo adv car

/-- Lower-lane congruence for one update: equal input lanes on `j < n`, equal
match-mask bits on `j < n` and the same incoming `Cell` produce equal outgoing
`r` lanes and equal emit lanes on `j < n`, whatever the unused lanes hold. -/
theorem lower_lane_congr (hh hh' : Planes) (eq eq' : Word) (c : Cell) (n : Nat) (hn : n ≤ 64)
    (hl : ∀ j, j < n → lane hh j = lane hh' j)
    (he : ∀ j, j < n → eq.getLsbD j = eq'.getLsbD j) :
    (∀ j, j < n → lane (scan hh eq c.hi).r j = lane (scan hh' eq' c.hi).r j) ∧
    (∀ j, j < n →
      lane (emit (scan hh eq c.hi) c.lo) j = lane (emit (scan hh' eq' c.hi) c.lo) j) :=
  ⟨scan_lane_congr hh hh' eq eq' c.hi n hn hl he,
    emit_lane_congr hh hh' eq eq' c n hn hl he⟩

end NobleByteLev.Blocks.Native
