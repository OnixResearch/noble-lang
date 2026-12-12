import NoblePackedLevenshtein

/-!
Blocks stores H = 1 + D[i,j] - D[i,j-1] in two 64-bit planes.
Its other digit R = 1 + D[i-1,j] - D[i,j] crosses word boundaries.
Unlike Pipeline, neither digit is a residue of the distance. Both digits
are in 0..2. The carry of the word addition transmits the high bit of R.

This executable model uses the general word update for every row, exact
byte comparisons and a mathematical digit sum. It does not model the
specialized first row, profile memory, unrolling, packed summation, NSSA
translation or machine instructions.
-/
set_option autoImplicit false
namespace NobleByteLev.Blocks
open Packed (Cell Planes Chunk zero lane eqMask)

def value (h : Cell) : Nat := h.lo.toNat + 2 * h.hi.toNat

def Diff (a b : Nat) (h : Cell) : Prop := a + value h = b + 1 ∧ value h ≤ 2

structure Scan where
  r : Planes
  advance : Word
  carries : Word

-- H has low plane Z and high plane U. When U is set, a match
-- generates a carry and a mismatch propagates it. Otherwise it dies.
def scan (h : Planes) (eq : Word) (cin : Bool) : Scan :=
  let g := h.hi &&& eq
  let sum := h.hi + g + inject cin
  let e := h.lo ||| h.hi
  let k := sum ^^^ h.hi
  let v := k ||| eq
  let q := e &&& v
  ⟨⟨h.hi ^^^ q, h.hi &&& v⟩, e ^^^ q, k ^^^ g⟩

-- The new H is the incoming R plus advance, without a third bit.
def emit (s : Scan) (edge : Bool) : Planes :=
  let lo := shiftIn s.r.lo edge 0
  ⟨lo ^^^ s.advance, s.carries ||| (lo &&& s.advance)⟩

def incoming (s : Scan) (c : Cell) : Nat → Cell
  | 0 => c
  | j+1 => lane s.r j

private def digits (h c : Cell) (eq : Bool) : Cell × Cell :=
  let e := h.lo || h.hi
  let v := c.hi || eq
  let q := e && v
  let a := e ^^ q
  (⟨h.hi ^^ q, h.hi && v⟩, ⟨c.lo ^^ a, c.hi || (c.lo && a)⟩)

set_option maxHeartbeats 1600000 in
private theorem minimum (h c : Cell) (eq : Bool) (d up left : Nat)
    (above : Diff d up h) (side : Diff left d c) :
    let best := min (min (up+1) (left+1)) (d + (!eq).toNat)
    Diff best up (digits h c eq).1 ∧ Diff left best (digits h c eq).2 := by
  obtain ⟨z,u⟩ := h
  obtain ⟨l,b⟩ := c
  cases z <;> cases u <;> cases l <;> cases b <;> cases eq <;>
    simp [Diff, value, digits] at * <;> omega

theorem carry_bit (h : Planes) (eq : Word) (cin : Bool) (j : Nat) (bound : j < 64) :
    BitVec.carry (j+1) h.hi (h.hi &&& eq) cin = (scan h eq cin).r.hi.getLsbD j := by
  simp only [scan, inject, BitVec.carry_succ, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_xor, BitVec.getLsbD_add_add_bool bound]
  cases h.hi.getLsbD j <;> cases eq.getLsbD j <;>
    cases BitVec.carry j h.hi (h.hi &&& eq) cin <;> rfl

private theorem scan_lane (h : Planes) (eq : Word) (c : Cell) (j : Nat) (bound : j < 64) :
    let s := scan h eq c.hi
    (lane s.r j, lane (emit s c.lo) j) = digits (lane h j) (incoming s c j) (eq.getLsbD j) := by
  let s := scan h eq c.hi
  let side := incoming s c j
  have edge : (shiftIn s.r.lo c.lo 0).getLsbD j = side.lo ∧
      BitVec.carry j h.hi (h.hi &&& eq) c.hi = side.hi := by
    cases j with
    | zero => simp [side, incoming, shiftIn, inject]
    | succ i =>
      refine ⟨?_, carry_bit h eq c.hi i (by omega)⟩
      simp [side, incoming, lane, shiftIn, inject, bound,
        BitVec.getLsbD_eq_getElem (show i < 64 by omega)]
  dsimp only [side, s] at edge
  dsimp only
  simp only [lane, emit, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, edge.1]
  generalize hs : incoming (scan h eq c.hi) c j = a
  have carry := edge.2.trans (congrArg Packed.Digit.hi hs)
  simp only [scan, inject, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_add_add_bool bound, carry, digits]
  cases h.hi.getLsbD j <;> cases eq.getLsbD j <;> cases a.hi <;> rfl

/-- The low and high bits transmitted together refine the two shared edges. -/
theorem word_cell (h : Planes) (eq : Word) (c : Cell) (j d up left : Nat) (bound : j < 64)
    (above : Diff d up (lane h j)) (side : Diff left d (incoming (scan h eq c.hi) c j)) :
    let s := scan h eq c.hi
    let best := min (min (up+1) (left+1)) (d + (!(eq.getLsbD j)).toNat)
    Diff best up (incoming s c (j+1)) ∧ Diff left best (lane (emit s c.lo) j) := by
  have localStep := minimum _ _ (eq.getLsbD j) _ _ _ above side
  rw [← scan_lane h eq c j bound] at localStep
  exact localStep

def Valid (pre y : Bytes) (r : Chunk) : Prop :=
  0 < r.x.length ∧ r.x.length ≤ 64 ∧
  ∀ j < r.x.length, Diff (D (atColumn pre r.x j) y) (D (atColumn pre r.x (j+1)) y) (lane r.v j)

def update (r : Chunk) (b : UInt8) (c : Cell) : Chunk × Cell :=
  let s := scan r.v (eqMask r.x b) c.hi
  (⟨r.x, emit s c.lo⟩, lane s.r (r.x.length - 1))

private theorem chunk_ok {pre y : Bytes} {r : Chunk} {c : Cell} (b : UInt8)
    (rep : Valid pre y r) (edge : Diff (D pre (y ++ [b])) (D pre y) c) :
    Valid pre (y ++ [b]) (update r b c).1 ∧
    Diff (D (pre ++ r.x) (y ++ [b])) (D (pre ++ r.x) y) (update r b c).2 := by
  let cross := fun j => Diff (D (atColumn pre r.x j) (y ++ [b])) (D (atColumn pre r.x j) y)
    (incoming (scan r.v (eqMask r.x b) c.hi) c j)
  have one (j : Nat) (hj : j < r.x.length) (prev : cross j) :
      cross (j+1) ∧ Diff (D (atColumn pre r.x j) (y ++ [b]))
        (D (atColumn pre r.x (j+1)) (y ++ [b])) (lane (update r b c).1.v j) := by
    have bound := Nat.lt_of_lt_of_le hj rep.2.1
    have e : atColumn pre r.x (j+1) = atColumn pre r.x j ++ [r.x[j]] := by
      unfold atColumn
      rw [List.take_succ_eq_append_getElem hj, List.append_assoc]
    have k : (!(eqMask r.x b).getLsbD j).toNat = cost r.x[j] b := by
      rw [eqMask, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
      by_cases eq : r.x[j] = b <;> simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        bound, cost, eq]
    have h := word_cell r.v (eqMask r.x b) c j _ _ _ bound (rep.2.2 j hj) prev
    have best := D_step (atColumn pre r.x j) y r.x[j] b
    rw [← e] at best
    dsimp only at h
    rw [k, ← best] at h
    exact h
  have all (j : Nat) (hj : j ≤ r.x.length) : cross j := by
    induction j with
    | zero => simpa [cross, atColumn, incoming] using edge
    | succ j ih => exact (one j hj (ih (by omega))).1
  refine ⟨⟨rep.1, rep.2.1, fun j hj => (one j hj (all j (Nat.le_of_lt hj))).2⟩, ?_⟩
  have pos := rep.1
  have out := all (r.x.length - 1 + 1) (by omega)
  dsimp only [cross, incoming] at out
  simp only [Nat.sub_add_cancel pos, atColumn, List.take_length] at out
  exact out

inductive Row (y : Bytes) : Bytes → List Chunk → Bytes → Prop where
  | nil (pre) : Row y pre [] pre
  | cons {pre r rs x} : Valid pre y r → Row y (pre ++ r.x) rs x → Row y pre (r :: rs) x

def nextRow (b : UInt8) : List Chunk → Cell → List Chunk
  | [], _ => []
  | r :: rs, c =>
    let next := update r b c
    next.1 :: nextRow b rs next.2

private theorem next_ok {pre x y : Bytes} {rs : List Chunk} {c : Cell} (b : UInt8)
    (row : Row y pre rs x) (edge : Diff (D pre (y ++ [b])) (D pre y) c) :
    Row (y ++ [b]) pre (nextRow b rs c) x := by
  induction row generalizing c with
  | nil => exact .nil _
  | cons rep _ ih =>
    obtain ⟨chunk, out⟩ := chunk_ok b rep edge
    exact .cons chunk (ih out)

-- Initially D[0,j]=j, so every digit is two, even in the last partial word.
def initial : Planes := ⟨0, BitVec.allOnes 64⟩

def splitRow : Nat → Bytes → List Chunk
  | 0, _ => []
  | n+1, xs => if xs.isEmpty then [] else ⟨xs.take 64, initial⟩ :: splitRow n (xs.drop 64)

private theorem seed_ok (pre x : Bytes) (pos : 0 < x.length) (bound : x.length ≤ 64) :
    Valid pre [] ⟨x, initial⟩ := by
  refine ⟨pos, bound, ?_⟩
  intro j hj
  change j < x.length at hj
  simp only [D_nil, Diff, value, lane, initial, atColumn, List.length_append, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hj), Nat.min_eq_left hj, BitVec.getLsbD_allOnes, show j < 64 by omega]
  simp [Nat.add_assoc]

private theorem split_ok (n : Nat) (pre x : Bytes) (fuel : x.length ≤ 64*n) :
    Row [] pre (splitRow n x) (pre ++ x) := by
  induction n generalizing pre x with
  | zero =>
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst x; simpa [splitRow] using Row.nil (y := []) pre
  | succ n ih =>
    rw [splitRow]
    split
    · rename_i h
      simp at h; subst x; simpa using Row.nil (y := []) pre
    · rename_i h
      have nz := List.length_pos_iff.mpr (show x ≠ [] by simpa using h)
      refine .cons (seed_ok pre _ (by simp; omega) (by simp; omega)) ?_
      have rest := ih (pre ++ x.take 64) (x.drop 64) (by rw [List.length_drop]; omega)
      rw [List.append_assoc, List.take_append_drop] at rest
      exact rest

def run : Bytes → List Chunk → List Chunk
  | [], rs => rs
  | b :: ys, rs => run ys (nextRow b rs zero)

private theorem run_ok {x y : Bytes} {rs : List Chunk} (ys : Bytes) (row : Row y [] rs x) :
    Row (y ++ ys) [] (run ys rs) x := by
  induction ys generalizing y rs with
  | nil => simpa [run] using row
  | cons b ys ih =>
    have h := next_ok (c := zero) b row (by simp [nil_D, Diff, value, zero])
    simpa [run] using ih h

-- Sum only the real digits. Each digit contributes an extra unit;
-- the telescoping sum is m + D[m,n] - n.
def sumWord (v : Planes) : Nat → Nat
  | 0 => 0
  | j+1 => sumWord v j + value (lane v j)

def sumRow : List Chunk → Nat
  | [] => 0
  | r :: rs => sumWord r.v r.x.length + sumRow rs

private theorem sum_ok {pre x y : Bytes} {rs : List Chunk} (row : Row y pre rs x) :
    D pre y + sumRow rs + pre.length = D x y + x.length := by
  induction row with
  | nil => simp [sumRow]
  | @cons pre r rs x rep _ ih =>
    have partialSum (j : Nat) (hj : j ≤ r.x.length) :
        D pre y + sumWord r.v j = D (atColumn pre r.x j) y + j := by
      induction j with
      | zero => simp [sumWord, atColumn]
      | succ j inner =>
        have := (rep.2.2 j hj).1
        rw [sumWord, ← Nat.add_assoc, inner (by omega)]
        omega
    have last := partialSum r.x.length (Nat.le_refl _)
    simp only [atColumn, List.take_length] at last
    rw [List.length_append] at ih
    rw [sumRow]; omega

-- The native caller orients the pair before subtracting the shorter length.
def ordered (x y : Bytes) : Nat :=
  y.length - x.length + sumRow (run y (splitRow ((x.length+63)/64) x))

private theorem ordered_ok (x y : Bytes) (bound : x.length ≤ y.length) : ordered x y = D x y := by
  have seed := split_ok ((x.length+63)/64) [] x (by omega)
  have h := sum_ok (run_ok y seed)
  simp only [List.nil_append, nil_D, List.length_nil] at h
  unfold ordered
  omega

def distance := shorterFirst ordered

theorem distance_eq (x y : Bytes) : distance x y = D x y := by
  unfold distance shorterFirst
  split
  · exact (ordered_ok y x (by omega)).trans (D_symm y x)
  · exact ordered_ok x y (by omega)

theorem optimal (x y : Bytes) : Optimal x y (distance x y) := by
  rw [distance_eq]; exact D_optimal x y

theorem all_pairs (xs : List Bytes) : pairs distance xs = pairs D xs := by
  rw [show distance = D from funext fun x => funext (distance_eq x)]

end NobleByteLev.Blocks
