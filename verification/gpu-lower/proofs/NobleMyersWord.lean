/-!
The 64-bit arithmetic in kernels/search/levenshtein.nssa, independent of
memory layout and lowering. P/M encode increments/decrements along an edge
of the distance matrix. The carry of the word addition is exactly the M bit
of the preceding horizontal edge, including across word boundaries.
-/
namespace NobleByteLev

abbrev Word := BitVec 64

structure Signs (α : Type) where
  p : α
  m : α

abbrev Edge := Signs Bool
abbrev Plane := Signs Word

def bits (v : Plane) (i : Nat) : Edge := ⟨v.p.getLsbD i, v.m.getLsbD i⟩

def Delta (a b : Nat) (s : Edge) : Prop :=
  a + s.p.toNat = b + s.m.toNat ∧ (s.p && s.m) = false

def first : Edge := ⟨true, false⟩

def inject (b : Bool) : Word := (BitVec.ofBool b).setWidth 64

def horizontal (v : Plane) (eq : Word) (cin : Bool) : Plane :=
  let t := eq &&& v.p
  let u := t + v.p
  let xh := ((u + inject cin) ^^^ v.p) ||| eq
  ⟨v.m ||| ~~~(v.p ||| xh), v.p &&& xh⟩

def shiftIn (w : Word) (b : Bool) (pad : Nat) : Word :=
  (w <<< 1) ||| (inject b <<< pad)

def vertical (v h : Plane) (eq : Word) (c : Edge) (pad : Nat) : Plane :=
  let xv := eq ||| v.m
  let ph := shiftIn h.p c.p pad
  let mh := shiftIn h.m c.m pad
  ⟨mh ||| ~~~(xv ||| ph), ph &&& xv⟩

def carryOut (a b : Word) (cin : Bool) : Bool :=
  let u := a + b
  u.ult a || (u + inject cin).ult u

theorem carryOut_exact (a b : Word) (cin : Bool) :
    carryOut a b cin = BitVec.carry 64 a b cin := by
  have ha := a.isLt
  have hb := b.isLt
  apply Bool.eq_iff_iff.mpr
  cases cin <;> simp only [carryOut, BitVec.ult, inject, BitVec.toNat_add,
    BitVec.toNat_setWidth, BitVec.toNat_ofBool, BitVec.carry_width,
    Bool.toNat_false, Bool.toNat_true, Bool.or_eq_true, decide_eq_true_eq] <;>
    omega

-- Local truth table for the unit-cost recurrence. No hypotheses about
-- global distance bounds: the two incoming edges already encode them.
private def hBit (v : Edge) (eq cin : Bool) : Edge :=
  let xh := (((eq && v.p) ^^ (v.p ^^ cin)) ^^ v.p) || eq
  ⟨v.m || !(v.p || xh), v.p && xh⟩

private def vBit (v left : Edge) (eq : Bool) : Edge :=
  let xv := eq || v.m
  ⟨left.m || !(xv || left.p), left.p && xv⟩

set_option maxHeartbeats 2000000 in
private theorem cell (d up left : Nat) (v l : Edge) (eq : Bool)
    (hv : Delta d up v) (hl : Delta d left l) :
    let best := min (min (up + 1) (left + 1)) (d + (!eq).toNat)
    Delta up best (hBit v eq l.m) ∧ Delta left best (vBit v l eq) := by
  rcases v with ⟨vp, vm⟩
  rcases l with ⟨lp, lm⟩
  cases vp <;> cases vm <;> cases lp <;> cases lm <;> cases eq <;>
    simp [Delta, hBit, vBit] at * <;> omega

private theorem carry_bit (v : Plane) (eq : Word) (cin : Bool) (i : Nat) (hi : i < 64) :
    BitVec.carry (i+1) (eq &&& v.p) v.p cin = (horizontal v eq cin).m.getLsbD i := by
  simp only [horizontal, inject, BitVec.carry_succ, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_add_add_bool hi]
  cases eq.getLsbD i <;> cases v.p.getLsbD i <;>
    cases BitVec.carry i (eq &&& v.p) v.p cin <;> rfl

theorem carryOut_eq_mh (v : Plane) (eq : Word) (cin : Bool) :
    carryOut (eq &&& v.p) v.p cin = (horizontal v eq cin).m.getLsbD 63 := by
  rw [carryOut_exact]; exact carry_bit v eq cin 63 (by decide)

-- Short patterns use the high end of the word. Only equality bits need
-- be zero below the start bit: unused P/M bits are otherwise unconstrained.
private theorem carry_pad (v : Plane) (eq : Word) (p : Nat)
    (low : ∀ i < p, eq.getLsbD i = false) :
    BitVec.carry p (eq &&& v.p) v.p false = false := by
  induction p with
  | zero => simp
  | succ i ih =>
    rw [BitVec.carry_succ, BitVec.getLsbD_and, low i (by omega),
      ih (fun j hj => low j (by omega))]
    cases v.p.getLsbD i <;> rfl

private theorem shifted_next (w : Word) (b : Bool) {p i : Nat} (hi : p + (i+1) < 64) :
    (shiftIn w b p).getLsbD (p + (i+1)) = w.getLsbD (p+i) := by
  simp [shiftIn, inject, hi, show ¬p+(i+1) < p by omega,
    BitVec.getLsbD_eq_getElem (show p+i < 64 by omega)]

def incoming (h : Plane) (c : Edge) (p : Nat) : Nat → Edge
  | 0 => c
  | i+1 => bits h (p+i)

private theorem first_shift (v : Plane) (eq : Word) (c : Edge) (p : Nat)
    (hp : p < 64) (align : p = 0 ∨ c = first) (low : ∀ i < p, eq.getLsbD i = false) :
    let h := horizontal v eq c.m
    (shiftIn h.p c.p p).getLsbD p = c.p ∧ (shiftIn h.m c.m p).getLsbD p = c.m ∧
    BitVec.carry p (eq &&& v.p) v.p c.m = c.m := by
  rcases align with rfl | rfl
  · simp [shiftIn, inject]
  · have hc := carry_pad v eq p low
    cases p with
    | zero => simp [first, shiftIn, inject]
    | succ j =>
      have hm := (carry_bit v eq false j (by omega)).symm.trans hc
      rw [BitVec.getLsbD_eq_getElem (by omega)] at hm
      simp [first, shiftIn, inject, hp, hm, hc]

theorem word_cell (v : Plane) (eq : Word) (c : Edge) (p i d up left : Nat)
    (hi : p+i < 64) (align : p = 0 ∨ c = first) (low : ∀ j < p, eq.getLsbD j = false)
    (hv : Delta d up (bits v (p+i)))
    (hl : Delta d left (incoming (horizontal v eq c.m) c p i)) :
    let h := horizontal v eq c.m
    let best := min (min (up + 1) (left + 1)) (d + (!(eq.getLsbD (p+i))).toNat)
    Delta up best (incoming h c p (i+1)) ∧
    Delta left best (bits (vertical v h eq c p) (p+i)) := by
  let h := horizontal v eq c.m
  let l := incoming h c p i
  have step : (shiftIn h.p c.p p).getLsbD (p+i) = l.p ∧
      (shiftIn h.m c.m p).getLsbD (p+i) = l.m ∧
      BitVec.carry (p+i) (eq &&& v.p) v.p c.m = l.m := by
    cases i with
    | zero => exact first_shift v eq c p hi align low
    | succ i => exact ⟨shifted_next _ _ hi, shifted_next _ _ hi,
        carry_bit v eq c.m (p+i) (by omega)⟩
  have hh : bits h (p+i) = hBit (bits v (p+i)) (eq.getLsbD (p+i)) l.m := by
    simp only [h, bits, horizontal, hBit, inject, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_xor, BitVec.getLsbD_add_add_bool hi, hi,
      decide_true, Bool.true_and, step.2.2]
  have vv : bits (vertical v h eq c p) (p+i) = vBit (bits v (p+i)) l (eq.getLsbD (p+i)) := by
    simp only [bits, vertical, vBit, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, hi, decide_true, Bool.true_and, step.1, step.2.1]
  dsimp only [incoming]
  rw [hh, vv]
  exact cell d up left _ _ _ hv hl

end NobleByteLev
