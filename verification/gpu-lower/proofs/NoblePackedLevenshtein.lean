import NobleByteLevenshtein

/-!
Two-row Wagner–Fischer with the Pipeline encoding. A column stores the
low and high bit of (distance - row index) modulo four. The old row is
read as pairs of words; an ordinary wrapping addition propagates the
left dependency across 64 columns. Bit zero represents column ONE.

This is an executable algorithm model. Equality masks denote the results
of byte comparisons and the final reduction sums signed steps in Nat.
It does not model the lookup memory, unrolling, SWAR reduction schedule,
NSSA translation or native instructions.
-/
set_option autoImplicit false
namespace NobleByteLev.Packed

structure Digit (α : Type) where
  lo : α
  hi : α

abbrev Cell := Digit Bool
abbrev Planes := Digit Word

def lane (v : Planes) (j : Nat) : Cell := ⟨v.lo.getLsbD j, v.hi.getLsbD j⟩

def zero : Cell := ⟨false, false⟩

def Encodes (i d : Nat) (a : Cell) : Prop :=
  a.lo.toNat + 2 * a.hi.toNat = (d + 3 * i) % 4

-- Adjacent distances differ by at most one, so the residues determine
-- the signed difference. No bound on the absolute score is needed.
def slope (a b : Cell) : Edge :=
  let t := b.lo ^^ a.lo
  let p := t && (b.hi ^^ a.hi ^^ b.lo)
  ⟨p, t ^^ p⟩

private theorem adjacent (x y : Bytes) (a : UInt8) :
    D (x ++ [a]) y ≤ D x y + 1 ∧ D x y ≤ D (x ++ [a]) y + 1 := by
  suffices h : ∀ z, drev (a :: x.reverse) z ≤ drev x.reverse z + 1 ∧
      drev x.reverse z ≤ drev (a :: x.reverse) z + 1 by
    simpa [D] using h y.reverse
  intro z
  induction z with
  | nil => simp [drev_nil_right]; omega
  | cons b z ih =>
    have := drev_ins_le x.reverse b z
    rw [drev_cons_cons]
    omega

set_option maxHeartbeats 800000 in
private theorem slope_ok {i d u : Nat} {a b : Cell} (da : Encodes i d a) (ub : Encodes i u b)
    (near : u ≤ d + 1 ∧ d ≤ u + 1) : Delta d u (slope a b) := by
  obtain ⟨al, ah⟩ := a
  obtain ⟨bl, bh⟩ := b
  cases al <;> cases ah <;> cases bl <;> cases bh <;>
    simp [Encodes, slope, Delta] at * <;> omega

-- If best = diagonal + 1 - s, the new biased digit is the old diagonal
-- minus s. Its high bit borrows exactly when s and the NEW low bit are set.
def decrement (a : Cell) (s : Bool) : Cell :=
  let lo := a.lo ^^ s
  ⟨lo, a.hi ^^ (lo && s)⟩

private theorem decrement_ok {i d best : Nat} {a : Cell} {s : Bool}
    (h : Encodes i d a) (e : best + s.toNat = d + 1) :
    Encodes (i+1) best (decrement a s) := by
  obtain ⟨l, r⟩ := a
  cases l <;> cases r <;> cases s <;> simp [Encodes, decrement] at * <;> omega

-- A match, a falling upper edge or a falling left edge removes the unit
-- from diagonal + 1. Only a rising upper edge can propagate that fall.
private theorem minimum {d up left : Nat} (v : Edge) (eq cin : Bool)
    (top : Delta d up v) (side : left ≤ d + 1 ∧ d ≤ left + 1)
    (incoming : cin = decide (left < d)) :
    let s := eq || v.m || cin
    let best := min (min (up + 1) (left + 1)) (d + (!eq).toNat)
    best + s.toNat = d + 1 ∧ (v.p && s) = decide (best < up) := by
  obtain ⟨p,m⟩ := v
  cases p <;> cases m <;> cases eq <;> cases cin <;>
    simp [Delta] at * <;> omega

def diagonals (v : Planes) (a : Cell) : Planes :=
  ⟨shiftIn v.lo a.lo 0, shiftIn v.hi a.hi 0⟩

def moving (v : Planes) (a : Cell) : Word := v.lo ^^^ (diagonals v a).lo

def rising (v : Planes) (a : Cell) : Word :=
  moving v a &&& (v.hi ^^^ (diagonals v a).hi ^^^ v.lo)

def skip (v : Planes) (a : Cell) (eq : Word) (cin : Bool) : Word :=
  let p := rising v a
  let t := moving v a
  let sum := p + (p &&& eq) + inject cin
  (sum ^^^ t) ||| eq ||| (t ^^^ p)

def step (v : Planes) (a : Cell) (eq : Word) (cin : Bool) : Planes :=
  let d := diagonals v a
  let s := skip v a eq cin
  let lo := d.lo ^^^ s
  ⟨lo, d.hi ^^^ (lo &&& s)⟩

def carry (v : Planes) (a : Cell) (eq : Word) (cin : Bool) (j : Nat) : Bool :=
  let p := rising v a
  BitVec.carry j p (p &&& eq) cin

private theorem diag_bit (v : Planes) (a : Cell) (j : Nat) (bound : j+1 < 64) :
    lane (diagonals v a) (j+1) = lane v j := by
  simp [lane, diagonals, shiftIn, inject, bound, BitVec.getLsbD_eq_getElem (show j < 64 by omega)]

private theorem skip_bit (v : Planes) (a : Cell) (eq : Word) (cin : Bool) (j : Nat)
    (bound : j < 64) :
    (skip v a eq cin).getLsbD j = (eq.getLsbD j ||
      (slope (lane (diagonals v a) j) (lane v j)).m || carry v a eq cin j) := by
  simp only [skip, inject, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    BitVec.getLsbD_add_add_bool bound, BitVec.getLsbD_and, carry]
  generalize BitVec.carry j (rising v a) (rising v a &&& eq) cin = c
  simp only [rising, moving, slope, lane, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  generalize (v.lo.getLsbD j ^^ (diagonals v a).lo.getLsbD j) = t
  generalize (v.hi.getLsbD j ^^ (diagonals v a).hi.getLsbD j ^^ v.lo.getLsbD j) = dir
  cases t <;> cases dir <;> cases eq.getLsbD j <;> cases c <;> rfl

-- Also the outgoing bit used at j = 63. This accounts for overflow from
-- either addition, not just the overflow of the final addition of cin.
theorem carry_bit (v : Planes) (a : Cell) (eq : Word) (cin : Bool) (j : Nat) (bound : j < 64) :
    carry v a eq cin (j+1) = (rising v a &&& skip v a eq cin).getLsbD j := by
  rw [BitVec.getLsbD_and, skip_bit _ _ _ _ _ bound]
  simp only [carry, BitVec.carry_succ, BitVec.getLsbD_and]
  generalize BitVec.carry j (rising v a) (rising v a &&& eq) cin = c
  simp only [rising, moving, slope, lane, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  generalize (v.lo.getLsbD j ^^ (diagonals v a).lo.getLsbD j) = t
  generalize (v.hi.getLsbD j ^^ (diagonals v a).hi.getLsbD j ^^ v.lo.getLsbD j) = dir
  cases t <;> cases dir <;> cases eq.getLsbD j <;> cases c <;> rfl

/-- One lane of the actual word operations, including its carry into the next lane. -/
theorem word_cell (v : Planes) (a : Cell) (eq : Word) (cin : Bool) (j i d up left : Nat)
    (bound : j < 64) (diag : Encodes i d (lane (diagonals v a) j))
    (above : Encodes i up (lane v j)) (top : up ≤ d+1 ∧ d ≤ up+1)
    (side : left ≤ d+1 ∧ d ≤ left+1) (input : carry v a eq cin j = decide (left < d)) :
    let best := min (min (up+1) (left+1)) (d + (!(eq.getLsbD j)).toNat)
    Encodes (i+1) best (lane (step v a eq cin) j) ∧
      carry v a eq cin (j+1) = decide (best < up) := by
  have localStep := minimum _ (eq.getLsbD j) _ (slope_ok diag above top) side input
  have decr : lane (step v a eq cin) j =
      decrement (lane (diagonals v a) j) ((skip v a eq cin).getLsbD j) := by
    simp only [step, lane, decrement, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  dsimp only
  rw [decr, carry_bit _ _ _ _ _ bound, BitVec.getLsbD_and, skip_bit _ _ _ _ _ bound]
  refine ⟨decrement_ok diag localStep.1, ?_⟩
  simpa only [slope, rising, moving, lane, BitVec.getLsbD_and, BitVec.getLsbD_xor] using localStep.2

structure Chunk where
  x : Bytes
  v : Planes

def Valid (pre y : Bytes) (r : Chunk) : Prop :=
  0 < r.x.length ∧ r.x.length ≤ 64 ∧
  ∀ j < r.x.length, Encodes y.length (D (atColumn pre r.x (j+1)) y) (lane r.v j)

def eqMask (x : Bytes) (b : UInt8) : Word :=
  (BitVec.ofBoolListLE (x.map (· == b))).setWidth 64

private theorem match_cost (x : Bytes) (b : UInt8) (j : Nat) (hj : j < x.length)
    (bound : x.length ≤ 64) : (!(eqMask x b).getLsbD j).toNat = cost x[j] b := by
  rw [eqMask, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  by_cases eq : x[j] = b <;> simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    show j < 64 by omega, cost, eq]

private theorem column (pre x : Bytes) (j : Nat) (h : j < x.length) :
    atColumn pre x (j+1) = atColumn pre x j ++ [x[j]] := by
  unfold atColumn
  rw [List.take_succ_eq_append_getElem h, List.append_assoc]

private theorem diag_ok {pre y : Bytes} {r : Chunk} {a : Cell}
    (rep : Valid pre y r) (edge : Encodes y.length (D pre y) a) (j : Nat) (h : j < r.x.length) :
    Encodes y.length (D (atColumn pre r.x j) y) (lane (diagonals r.v a) j) := by
  cases j with
  | zero => simpa [atColumn, lane, diagonals, shiftIn, inject, Encodes] using edge
  | succ j =>
    rw [diag_bit r.v a j (Nat.lt_of_lt_of_le h rep.2.1)]
    exact rep.2.2 j (by omega)

def last (r : Chunk) : Cell := lane r.v (r.x.length - 1)

private theorem last_ok {pre y : Bytes} {r : Chunk} (rep : Valid pre y r) :
    Encodes y.length (D (pre ++ r.x) y) (last r) := by
  have pos := rep.1
  simpa [atColumn, last, Nat.sub_add_cancel pos] using rep.2.2 (r.x.length - 1) (by omega)

-- Only real columns are inspected. The next block sees the last digit of
-- the old row and the final carry, never any unused high lanes.
def nextChunk (r : Chunk) (b : UInt8) (a : Cell) (cin : Bool) : Chunk × Bool :=
  let eq := eqMask r.x b
  let out := (rising r.v a &&& skip r.v a eq cin).getLsbD (r.x.length - 1)
  (⟨r.x, step r.v a eq cin⟩, out)

private theorem chunk_ok {pre y : Bytes} {r : Chunk} {a : Cell} {cin : Bool} (b : UInt8)
    (rep : Valid pre y r) (edge : Encodes y.length (D pre y) a)
    (inBit : cin = decide (D pre (y ++ [b]) < D pre y)) :
    Valid pre (y ++ [b]) (nextChunk r b a cin).1 ∧
    (nextChunk r b a cin).2 = decide (D (pre ++ r.x) (y ++ [b]) < D (pre ++ r.x) y) := by
  let cross := fun j => carry r.v a (eqMask r.x b) cin j =
    decide (D (atColumn pre r.x j) (y ++ [b]) < D (atColumn pre r.x j) y)
  have one (j : Nat) (hj : j < r.x.length) (prev : cross j) :
      Encodes (y.length+1) (D (atColumn pre r.x (j+1)) (y ++ [b]))
        (lane (nextChunk r b a cin).1.v j) ∧ cross (j+1) := by
    have top := adjacent (atColumn pre r.x j) y r.x[j]
    have side := adjacent y (atColumn pre r.x j) b
    rw [D_symm (y ++ [b]), D_symm y] at side
    have best := D_step (atColumn pre r.x j) y r.x[j] b
    rw [← column pre r.x j hj] at top best
    have h := word_cell r.v a (eqMask r.x b) cin j y.length _ _ _ (Nat.lt_of_lt_of_le hj rep.2.1)
      (diag_ok rep edge j hj) (rep.2.2 j hj) top side prev
    dsimp only at h
    rw [match_cost r.x b j hj rep.2.1, ← best] at h
    exact h
  have all (j : Nat) (hj : j ≤ r.x.length) : cross j := by
    induction j with
    | zero => simpa [cross, atColumn, carry] using inBit
    | succ j ih => exact (one j hj (ih (by omega))).2
  refine ⟨⟨rep.1, rep.2.1, fun j hj => ?_⟩, ?_⟩
  · change j < r.x.length at hj
    rw [List.length_append, List.length_singleton]
    exact (one j hj (all j (Nat.le_of_lt hj))).1
  · have pos := rep.1
    have bound := rep.2.1
    have out := carry_bit r.v a (eqMask r.x b) cin (r.x.length - 1) (by omega)
    rw [Nat.sub_add_cancel pos] at out
    have h := all r.x.length (Nat.le_refl _)
    simpa only [cross, out, atColumn, List.take_length, nextChunk] using h

-- The initial digit at bit j is (j+1) mod 4, not j mod 4. Successive
-- full blocks repeat the same literal planes because 64 is divisible by 4.
def initial : Planes := ⟨0x5555555555555555#64, 0x6666666666666666#64⟩

theorem seed_lanes : ∀ j : Fin 64, Encodes 0 (j.val+1) (lane initial j.val) := by
  unfold Encodes
  decide

private theorem seed_ok (pre x : Bytes) (align : pre.length % 4 = 0)
    (pos : 0 < x.length) (bound : x.length ≤ 64) : Valid pre [] ⟨x, initial⟩ := by
  refine ⟨pos, bound, ?_⟩
  intro j hj
  change j < x.length at hj
  have h := seed_lanes ⟨j, by omega⟩
  simp only [Encodes, D_nil, atColumn, List.length_append, List.length_take,
    Nat.min_eq_left hj, List.length_nil] at *
  omega

inductive Row (y : Bytes) : Bytes → List Chunk → Bytes → Prop where
  | nil (pre) : Row y pre [] pre
  | cons {pre r rs x} : Valid pre y r → Row y (pre ++ r.x) rs x → Row y pre (r :: rs) x

def splitRow : Nat → Bytes → List Chunk
  | 0, _ => []
  | n+1, xs => if xs.isEmpty then [] else ⟨xs.take 64, initial⟩ :: splitRow n (xs.drop 64)

private theorem split_ok (n : Nat) (pre x : Bytes) (align : pre.length % 4 = 0)
    (fuel : x.length ≤ 64*n) : Row [] pre (splitRow n x) (pre ++ x) := by
  induction n generalizing pre x with
  | zero =>
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst x; simpa [splitRow] using Row.nil (y := []) pre
  | succ n ih =>
    rw [splitRow]
    split
    · rename_i e
      simp at e; subst x; simpa using Row.nil (y := []) pre
    · rename_i ne
      have pos := List.length_pos_iff.mpr (show x ≠ [] by simpa using ne)
      refine .cons (seed_ok pre _ align (by simp; omega) (by simp; omega)) ?_
      by_cases full : 64 ≤ x.length
      · have rest := ih (pre ++ x.take 64) (x.drop 64)
          (by rw [List.length_append, List.length_take]; omega) (by rw [List.length_drop]; omega)
        rw [List.append_assoc, List.take_append_drop] at rest
        exact rest
      · have short := Nat.le_of_not_ge full
        have done : ∀ k, splitRow k [] = [] := by intro k; cases k <;> rfl
        simpa [List.take_of_length_le short, List.drop_eq_nil_of_le short, done]
          using Row.nil (y := []) (pre ++ x)

def nextRow (b : UInt8) : List Chunk → Cell → Bool → List Chunk
  | [], _, _ => []
  | r :: rs, a, cin =>
    let next := nextChunk r b a cin
    next.1 :: nextRow b rs (last r) next.2

private theorem next_ok {pre y x : Bytes} {rs : List Chunk} {a : Cell} {cin : Bool}
    (b : UInt8) (row : Row y pre rs x) (edge : Encodes y.length (D pre y) a)
    (inBit : cin = decide (D pre (y ++ [b]) < D pre y)) :
    Row (y ++ [b]) pre (nextRow b rs a cin) x := by
  induction row generalizing a cin with
  | nil => exact .nil _
  | cons rep _ ih =>
    obtain ⟨chunk, out⟩ := chunk_ok b rep edge inBit
    exact .cons chunk (ih (last_ok rep) out)

-- Decode exactly the real columns. Starting at D[0,y] = |y|, every
-- partial sum is a distance, so subtraction in Nat cannot underflow.
def reduce (r : Chunk) (a : Cell) (score : Nat) : Nat → Nat
  | 0 => score
  | j+1 =>
    let v := slope (lane (diagonals r.v a) j) (lane r.v j)
    reduce r a score j + v.p.toNat - v.m.toNat

private theorem reduce_ok {pre y : Bytes} {r : Chunk} {a : Cell}
    (rep : Valid pre y r) (edge : Encodes y.length (D pre y) a) (j : Nat) (bound : j ≤ r.x.length) :
    reduce r a (D pre y) j = D (atColumn pre r.x j) y := by
  induction j with
  | zero => simp [atColumn, reduce]
  | succ j ih =>
    have near := adjacent (atColumn pre r.x j) y r.x[j]
    rw [← column pre r.x j bound] at near
    have delta := slope_ok (diag_ok rep edge j bound) (rep.2.2 j bound) near
    rw [reduce, ih (by omega), delta.1, Nat.add_sub_cancel]

def finish : List Chunk → Cell → Nat → Nat
  | [], _, score => score
  | r :: rs, a, score => finish rs (last r) (reduce r a score r.x.length)

private theorem finish_ok {pre y x : Bytes} {rs : List Chunk} {a : Cell}
    (row : Row y pre rs x) (edge : Encodes y.length (D pre y) a) :
    finish rs a (D pre y) = D x y := by
  induction row generalizing a with
  | nil => rfl
  | cons rep _ ih =>
    rw [finish, reduce_ok rep edge _ (Nat.le_refl _), atColumn, List.take_length]
    exact ih (last_ok rep)

def run : Bytes → List Chunk → List Chunk
  | [], rs => rs
  | b :: ys, rs => run ys (nextRow b rs zero false)

private theorem origin (y : Bytes) : Encodes y.length (D [] y) zero := by
  simp only [Encodes, nil_D, zero, Bool.toNat_false]; omega

private theorem run_ok {x y : Bytes} {rs : List Chunk} (ys : Bytes) (row : Row y [] rs x) :
    Row (y ++ ys) [] (run ys rs) x := by
  induction ys generalizing y rs with
  | nil => simpa [run] using row
  | cons b ys ih =>
    have h := next_ok (cin := false) b row (origin y) (by simp [nil_D])
    simpa [run] using ih h

def distance (x y : Bytes) : Nat :=
  let firstRow := splitRow ((x.length+63)/64) x
  finish (run y firstRow) zero y.length

theorem distance_eq (x y : Bytes) : distance x y = D x y := by
  have seed := split_ok ((x.length+63)/64) [] x rfl (by omega)
  have rows := run_ok y seed
  simp only [List.nil_append] at rows
  simpa [distance, nil_D] using finish_ok rows (origin y)

theorem optimal (x y : Bytes) : Optimal x y (distance x y) := by
  rw [distance_eq]; exact D_optimal x y

theorem all_pairs (xs : List Bytes) : pairs (shorterFirst distance) xs = pairs D xs := by
  have oriented : shorterFirst distance = D := by
    funext x y
    unfold shorterFirst
    split
    · exact (distance_eq y x).trans (D_symm y x)
    · exact distance_eq x y
  rw [oriented]

end NobleByteLev.Packed
