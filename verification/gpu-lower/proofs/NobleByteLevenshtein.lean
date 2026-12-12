import NobleByteEdit
import NobleMyersWord

/-!
Executable algorithm models of the two byte-levenshtein/v1 kernels.
The scalar loop carries the diagonal and the new left cell. Myers uses
64-bit P/M planes, high alignment for one block, and low-to-high carries
for any number of blocks (including the peeled two-block case). Tables
are modeled by the mask they contain, scratch by lists, and the score by
Nat. This is not a theorem about loading a table from memory, C allocation,
the parsed NSSA programs, register allocation or emitted x86 code.
-/
namespace NobleByteLev

abbrev Bytes := List UInt8

-- Column 0 is implicit; only the suffix of the old row is still live.
def sweep (b : UInt8) : Bytes → List Nat → Nat → Nat → List Nat × Nat
  | a :: xs, up :: row, d, left =>
    let best := min (min (up + 1) (left + 1)) (d + (if a == b then 0 else 1))
    let tail := sweep b xs row up best
    (best :: tail.1, tail.2)
  | _, _, _, left => ([], left)

def cells (pre y : Bytes) : Bytes → List Nat
  | [] => []
  | a :: xs => D (pre ++ [a]) y :: cells (pre ++ [a]) y xs

private theorem sweep_ok (b : UInt8) (x pre y : Bytes) :
    sweep b x (cells pre y x) (D pre y) (D pre (y ++ [b])) =
      (cells pre (y ++ [b]) x, D (pre ++ x) (y ++ [b])) := by
  induction x generalizing pre with
  | nil => simp [sweep, cells]
  | cons a xs ih =>
    have step := D_step pre y a b
    simp only [cost] at step
    simp only [cells, sweep, beq_iff_eq, ← step, ih, List.append_assoc, List.singleton_append]

private theorem seed_ok (pre x : Bytes) : cells pre [] x = List.range' (pre.length + 1) x.length := by
  induction x generalizing pre with
  | nil => rfl
  | cons a xs ih => simp [cells, D_nil, ih, List.range'_succ]

def scalarRows (x : Bytes) : Bytes → Nat → List Nat → Nat → Nat
  | [], _, _, score => score
  | b :: ys, i, row, _ =>
    let next := sweep b x row i (i+1)
    scalarRows x ys (i+1) next.1 next.2

def scalar (x y : Bytes) : Nat := scalarRows x y 0 (List.range' 1 x.length) x.length

private theorem scalarRows_ok (x y ys : Bytes) :
    scalarRows x ys y.length (cells [] y x) (D x y) = D x (y ++ ys) := by
  induction ys generalizing y with
  | nil => simp [scalarRows]
  | cons b ys ih =>
    have h := sweep_ok b x [] y
    simp only [nil_D, List.length_append, List.length_singleton, List.nil_append] at h
    rw [scalarRows, h]
    simpa using ih (y ++ [b])

theorem scalar_eq (x y : Bytes) : scalar x y = D x y := by
  simpa [scalar, seed_ok, D_nil] using scalarRows_ok x [] y

-- Bit i of the precomputed equality mask for letter b. No assumption on
-- bytes outside the alphabet: both the pattern and text contain UInt8.
structure Block where
  x : Bytes
  pad : Nat
  v : Plane

def mask (r : Block) (b : UInt8) : Word :=
  (BitVec.ofBoolListLE (r.x.map (· == b))).setWidth 64 <<< r.pad

-- Equality table, one Word per letter per block. The sparse clear visits
-- precisely the input letters, not all 256 slots. It must work even if the
-- scratch table contains arbitrary bits from the preceding pair.
abbrev Table := UInt8 → Word

def clear : Bytes → Table → Table
  | [], t => t
  | a :: xs, t => clear xs (fun b => if a == b then 0 else t b)

def populate : Bytes → Nat → Table → Table
  | [], _, t => t
  | a :: xs, p, t => populate xs (p+1) (fun b => t b ||| (if a == b then 1#64 <<< p else 0))

private theorem cleared (xs : Bytes) (b : UInt8) (t : Table) :
    clear xs t b = if b ∈ xs then 0 else t b := by
  induction xs generalizing t with
  | nil => simp [clear]
  | cons a xs ih =>
    rw [clear, ih]
    by_cases h : b ∈ xs <;> by_cases ha : a = b <;> simp [h, ha, show b = a ↔ a = b from eq_comm]

private def letters (x : Bytes) (pad : Nat) (b : UInt8) : Word :=
  (BitVec.ofBoolListLE (x.map (· == b))).setWidth 64 <<< pad

private theorem letters_cons (a b : UInt8) (xs : Bytes) (p : Nat) :
    letters (a :: xs) p b = (if a == b then 1#64 <<< p else 0) ||| letters xs (p+1) b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases lt : i < p
  · split <;> simp [letters, BitVec.getLsbD_shiftLeft, lt, show i < p+1 by omega]
  by_cases same : i = p
  · subst i
    unfold letters
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ofBoolListLE]
    split <;> simp_all
  have e : i - p = i - (p+1) + 1 := by omega
  split <;> simp [letters, BitVec.getLsbD_ofBoolListLE, hi, lt, show ¬ i < p+1 by omega, e]

private theorem populated (x : Bytes) (p : Nat) (t : Table) (b : UInt8) :
    populate x p t b = t b ||| letters x p b := by
  induction x generalizing p t with
  | nil =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [populate, letters, BitVec.getLsbD_shiftLeft]
  | cons a xs ih => rw [populate, ih, letters_cons, BitVec.or_assoc]

theorem mask_ready (r : Block) (y : Bytes) (dirty : Table) (sparse : Bool) (b : UInt8)
    (read : b ∈ r.x ++ y) :
    populate r.x r.pad (if sparse then clear y (clear r.x dirty) else fun _ => 0) b = mask r b := by
  rw [populated]
  suffices h : (if sparse then clear y (clear r.x dirty) else fun _ => 0) b = 0#64 by
    rw [h, BitVec.zero_or]; rfl
  split
  · rw [cleared, cleared]
    rcases List.mem_append.mp read with h | h <;> simp [h]
  · rfl

private theorem mask_low (r : Block) (b : UInt8) (j : Nat) (hj : j < r.pad) :
    (mask r b).getLsbD j = false := by
  rw [mask, BitVec.getLsbD_shiftLeft]; simp [hj]

private theorem mask_bit (r : Block) (b : UInt8) (i : Nat) (hi : i < r.x.length)
    (bound : r.pad + r.x.length ≤ 64) : (mask r b).getLsbD (r.pad+i) = (r.x[i] == b) := by
  rw [mask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [show r.pad+i < 64 by omega, show i < 64 by omega, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]

def atColumn (pre x : Bytes) (i : Nat) : Bytes := pre ++ x.take i

def Represents (pre y : Bytes) (r : Block) : Prop :=
  0 < r.x.length ∧ r.pad + r.x.length ≤ 64 ∧ (r.pad = 0 ∨ pre = []) ∧
  ∀ i < r.x.length, Delta (D (atColumn pre r.x i) y) (D (atColumn pre r.x (i+1)) y)
    (bits r.v (r.pad+i))

def update (r : Block) (c : Edge) (b : UInt8) : Block × Edge :=
  let eq := mask r b
  let h := horizontal r.v eq c.m
  let next := vertical r.v h eq c r.pad
  let out := if r.x.length = 64 then
      ⟨h.p.getLsbD 63, carryOut (eq &&& r.v.p) r.v.p c.m⟩
    else incoming h c r.pad r.x.length
  ({r with v := next}, out)

private theorem block_step (pre y : Bytes) (b : UInt8) (r : Block) (c : Edge)
    (rep : Represents pre y r) (inD : Delta (D pre y) (D pre (y ++ [b])) c) :
    Represents pre (y ++ [b]) (update r c b).1 ∧
    Delta (D (pre ++ r.x) y) (D (pre ++ r.x) (y ++ [b])) (update r c b).2 := by
  obtain ⟨pos, bound, pad, cols⟩ := rep
  have align : r.pad = 0 ∨ c = first := by
    rcases pad with e | e
    · exact .inl e
    · right
      rw [e, nil_D, nil_D, List.length_append, List.length_singleton] at inD
      rcases c with ⟨p,m⟩
      cases p <;> cases m <;> simp [first, Delta] at * <;> omega
  let h := horizontal r.v (mask r b) c.m
  let cross := fun i => Delta (D (atColumn pre r.x i) y)
    (D (atColumn pre r.x i) (y ++ [b])) (incoming h c r.pad i)
  have step (i : Nat) (hi : i < r.x.length) (prev : cross i) :
      cross (i+1) ∧ Delta (D (atColumn pre r.x i) (y ++ [b]))
        (D (atColumn pre r.x (i+1)) (y ++ [b])) (bits (update r c b).1.v (r.pad+i)) := by
    have localStep := word_cell r.v (mask r b) c r.pad i _ _ _ (by omega) align
      (mask_low r b) (cols i hi) prev
    have e : atColumn pre r.x (i+1) = atColumn pre r.x i ++ [r.x[i]] := by
      unfold atColumn
      rw [List.take_succ_eq_append_getElem hi, List.append_assoc]
    have k : (!(mask r b).getLsbD (r.pad+i)).toNat = cost r.x[i] b := by
      rw [mask_bit r b i hi bound]
      by_cases he : r.x[i] = b <;> simp [cost, he]
    have best := D_step (atColumn pre r.x i) y r.x[i] b
    rw [← e] at best
    dsimp only at localStep
    rw [k, ← best] at localStep
    exact localStep
  have all (i : Nat) (hi : i ≤ r.x.length) : cross i := by
    induction i with
    | zero => simpa [cross, atColumn, incoming] using inD
    | succ i ih => exact (step i hi (ih (by omega))).1
  refine ⟨⟨pos, bound, pad, fun i hi => (step i hi (all i (Nat.le_of_lt hi))).2⟩, ?_⟩
  have last := all r.x.length (Nat.le_refl _)
  simp only [cross, atColumn, List.take_length] at last
  unfold update
  dsimp only
  split
  · rename_i full
    have hp : r.pad = 0 := by omega
    rw [carryOut_eq_mh]
    rw [full, hp] at last
    exact last
  · exact last

-- Concatenated blocks represent the entire pattern, not a bounded prefix.
inductive Rows (y : Bytes) : Bytes → List Block → Bytes → Prop where
  | nil (pre) : Rows y pre [] pre
  | cons {pre r rs x} : Represents pre y r → Rows y (pre ++ r.x) rs x → Rows y pre (r :: rs) x

def advance (b : UInt8) : List Block → Edge → List Block × Edge
  | [], c => ([], c)
  | r :: rs, c =>
    let next := update r c b
    let rest := advance b rs next.2
    (next.1 :: rest.1, rest.2)

private theorem advance_ok {pre x y rs} (b : UInt8) (c : Edge) (rows : Rows y pre rs x)
    (h : Delta (D pre y) (D pre (y ++ [b])) c) :
    Rows (y ++ [b]) pre (advance b rs c).1 x ∧
    Delta (D x y) (D x (y ++ [b])) (advance b rs c).2 := by
  induction rows generalizing c with
  | nil => exact ⟨.nil _, h⟩
  | cons rep _ ih =>
    obtain ⟨rep', carry⟩ := block_step _ _ b _ c rep h
    obtain ⟨rest, last⟩ := ih _ carry
    exact ⟨.cons rep' rest, last⟩

def seed (x : Bytes) (p : Nat) : Block := ⟨x, p, ⟨BitVec.allOnes 64, 0⟩⟩

private theorem seed_rep (pre x : Bytes) (p : Nat) (pos : 0 < x.length)
    (bound : p+x.length ≤ 64) (pad : p = 0 ∨ pre = []) : Represents pre [] (seed x p) := by
  refine ⟨pos, bound, pad, ?_⟩
  intro i hi
  change i < x.length at hi
  simp only [D_nil, atColumn, List.length_append, List.length_take, seed, bits,
    BitVec.getLsbD_allOnes, Nat.min_eq_left (Nat.le_of_lt hi),
    Nat.min_eq_left hi, Delta, show p+i < 64 by omega]
  simp [Nat.add_assoc]

def splitWords : Nat → Bytes → List Block
  | 0, _ => []
  | n+1, xs => if xs.isEmpty then [] else seed (xs.take 64) 0 :: splitWords n (xs.drop 64)

private theorem split_ok (n : Nat) (pre x : Bytes) (fuel : x.length ≤ 64*n) :
    Rows [] pre (splitWords n x) (pre ++ x) := by
  induction n generalizing pre x with
  | zero =>
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst x; simpa [splitWords] using Rows.nil (y := []) pre
  | succ n ih =>
    rw [splitWords]
    split
    · rename_i h
      simp at h; subst x; simpa using Rows.nil (y := []) pre
    · rename_i h
      have nz : 0 < x.length := List.length_pos_iff.mpr (by simpa using h)
      refine .cons (seed_rep pre _ 0 (by simp; omega) (by simp; omega) (.inl rfl)) ?_
      have rest := ih (pre ++ x.take 64) (x.drop 64) (by rw [List.length_drop]; omega)
      rw [List.append_assoc, List.take_append_drop] at rest
      exact rest

def start (x : Bytes) : List Block :=
  if 0 < x.length ∧ x.length ≤ 64 then [seed x (64-x.length)]
  else splitWords ((x.length+63)/64) x

private theorem start_ok (x : Bytes) : Rows [] [] (start x) x := by
  unfold start
  split
  · rename_i h
    refine .cons (seed_rep [] x _ h.1 (by omega) (.inr rfl)) ?_
    simpa [seed] using Rows.nil (y := []) x
  · simpa using split_ok ((x.length+63)/64) [] x (by omega)

def scoreRows : Bytes → List Block → Nat → Nat
  | [], _, score => score
  | b :: ys, rs, score =>
    let next := advance b rs first
    scoreRows ys next.1 (score + next.2.p.toNat - next.2.m.toNat)

private theorem score_ok {x y rs} (ys : Bytes) (rows : Rows y [] rs x) :
    scoreRows ys rs (D x y) = D x (y ++ ys) := by
  induction ys generalizing y rs with
  | nil => simp [scoreRows]
  | cons b ys ih =>
    obtain ⟨next, delta⟩ := advance_ok b first rows (by simp [nil_D, Delta, first])
    rw [scoreRows, delta.1, Nat.add_sub_cancel, ih next, List.append_assoc, List.singleton_append]

-- The one-byte branch stops on the first hit rather than building a table.
def one (a : UInt8) (ys : Bytes) : Nat := ys.length - (ys.any (· == a)).toNat

private theorem one_ok (a b : UInt8) (ys : Bytes) : one a (b :: ys) = D [a] (b :: ys) := by
  suffices h : ∀ zs : Bytes, one a (b :: zs.reverse) = D [a] (b :: zs.reverse) by
    simpa using h ys.reverse
  intro zs
  induction zs with
  | nil =>
    have s := D_step [] [] a b
    simp only [List.reverse_nil, one, List.nil_append, D_nil, nil_D] at s ⊢
    rw [s]
    by_cases e : a = b
    · simp [cost, e]
    · simp [cost, e, beq_eq_false_iff_ne.mpr (Ne.symm e)]
  | cons c zs ih =>
    rw [List.reverse_cons, ← List.cons_append]
    have s := D_step [] (b :: zs.reverse) a c
    simp only [List.nil_append, nil_D, List.length_append, List.length_singleton, ← ih] at s
    rw [s]
    unfold one
    rw [List.any_append, List.length_append]
    by_cases e : a = c
    · subst c
      cases (b :: zs.reverse).any (· == a) <;> simp [cost] <;> omega
    · cases (b :: zs.reverse).any (· == a) <;>
        simp [cost, e, beq_eq_false_iff_ne.mpr (Ne.symm e)] <;> omega

def myers (x y : Bytes) : Nat :=
  match x, y with
  | [], _ => y.length
  | [a], _ :: _ => one a y
  | _, _ => scoreRows y (start x) x.length

theorem myers_eq (x y : Bytes) : myers x y = D x y := by
  have general : scoreRows y (start x) x.length = D x y := by
    simpa [D_nil] using score_ok y (start_ok x)
  unfold myers
  split
  · exact (nil_D _).symm
  · exact one_ok _ _ _
  · exact general

theorem myers_optimal (x y : Bytes) : Optimal x y (myers x y) := myers_eq x y ▸ D_optimal x y

theorem scalar_optimal (x y : Bytes) : Optimal x y (scalar x y) := scalar_eq x y ▸ D_optimal x y

-- Same orientation and output order as noble_lev_pair / noble_distances.
-- The tail is by position, not by value: repeated inputs remain distinct.
def shorterFirst (f : Bytes → Bytes → Nat) (x y : Bytes) : Nat :=
  if x.length > y.length then f y x else f x y

def pairs (f : Bytes → Bytes → Nat) : List Bytes → List Nat
  | [] => []
  | x :: xs => xs.map (f x) ++ pairs f xs

theorem all_pairs (xs : List Bytes) :
    pairs (shorterFirst myers) xs = pairs D xs ∧ pairs (shorterFirst scalar) xs = pairs D xs := by
  have oriented (f : Bytes → Bytes → Nat) (ok : ∀ x y, f x y = D x y) : shorterFirst f = D := by
    funext x y
    unfold shorterFirst
    split
    · exact (ok y x).trans (D_symm y x)
    · exact ok x y
  rw [oriented myers myers_eq, oriented scalar scalar_eq]
  exact ⟨rfl, rfl⟩

theorem pair_count (f : Bytes → Bytes → Nat) (xs : List Bytes) :
    (pairs f xs).length = xs.length * (xs.length - 1) / 2 := by
  have twice : 2 * (pairs f xs).length = xs.length * (xs.length - 1) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [pairs, List.length_append, List.length_map, List.length_cons,
        Nat.mul_add, ih, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_sub, Nat.mul_one]
      have := Nat.le_mul_self xs.length
      omega
  omega

theorem bounded_cell (x y : Bytes) (m : x.length ≤ 1073741823) (n : y.length ≤ 1073741823) :
    D x y + 1 < 2^32 := by
  have := D_bound x y
  omega

theorem scratch_budget (m : Nat) :
    4*m ≤ 2048 + 40*m ∧ 2064*((m+63)/64) ≤ 2048 + 40*m := by omega

end NobleByteLev
