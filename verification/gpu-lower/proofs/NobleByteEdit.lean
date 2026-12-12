/-
  NobleByteEdit.lean — independent unit-cost byte Levenshtein semantics for
  `byte-levenshtein/v1` (tools/noble-spec-dossier/dossiers/levenshtein.v1.json).

  Scope. This is the mathematical reference only: forward byte words, unit
  edit costs, the inductive alignment relation, and its genuine minimum. It
  makes no claim about the scalar or Myers NSSA kernels, input spans, scratch
  memory, register allocation, or emitted x86; those are modeled and refined
  separately. Only `List UInt8`, `Nat`, and the Init prelude are used (no
  imports, no Mathlib). `D` is computed by head recursion on the two reversed
  words (`drev`); `scan` is the nested structural recursion that builds the
  row for the next last byte of the first word.

  `Align x y c` is an independent inductive alignment relation. A diagonal
  column is a match (equal bytes, cost 0) or a substitution (different bytes,
  cost 1); a deletion or insertion costs 1. `Optimal x y d` means that `d` is
  attained by an alignment and that every alignment of `x` with `y` costs at
  least `d`.

  Verification footprint: no user-declared axioms, no `sorry`/`admit`, no
  `unsafe`, no `native_decide`, and no `bv_decide`. Because this file uses
  only Init, `#print axioms` reports at most `[propext, Quot.sound]` for the
  exported theorems (in particular, no `Classical.choice` and no `sorryAx`).
  The exported reference API is `D_nil`, `nil_D`, `D_step`, `D_optimal`,
  `D_symm`, and `D_bound`.
-/
set_option autoImplicit false

namespace NobleByteLev

/-- Unit substitution cost: equal bytes are free, different bytes cost one. -/
def cost (a b : UInt8) : Nat := if a = b then 0 else 1

theorem cost_symm (a b : UInt8) : cost a b = cost b a := by
  by_cases h : a = b
  · subst h
    rfl
  · have h' : ¬ b = a := fun hba => h hba.symm
    simp only [cost, h, h']

theorem cost_le_one (a b : UInt8) : cost a b ≤ 1 := by
  unfold cost
  split <;> simp

/-- One row of the dynamic program: given the previous row `prev`, append the
byte `a` to the first word and scan the whole second word from left to right.
The result at `y` is the distance between the two prefixes with `a` appended
to the first one. Recursion is structural in the second word. -/
def scan (prev : List UInt8 → Nat) (a : UInt8) : List UInt8 → Nat
  | [] => prev [] + 1
  | b :: y =>
      min (min (scan prev a y + 1) (prev (b :: y) + 1)) (prev y + cost a b)

/-- Reference distance on reversed words. The first argument is the reversed
first word and the second argument the reversed second word. Recursion is
structural in the first reversed word; `scan` supplies the nested structural
recursion over the second reversed word. -/
def drev : List UInt8 → List UInt8 → Nat
  | [], y => y.length
  | a :: x, y => scan (drev x) a y

/-- Forward-list mathematical reference distance. -/
def D (x y : List UInt8) : Nat := drev x.reverse y.reverse

/-- Independent inductive unit-cost edit alignment relation. The constructors
append one alignment column at the end of the two words. `diag` is an equal
pair (cost 0) or a substitution (cost 1); `del` and `ins` remove/insert one
byte at unit cost. -/
inductive Align : List UInt8 → List UInt8 → Nat → Prop
  | nil : Align [] [] 0
  | diag (x y : List UInt8) (a b : UInt8) (c : Nat) :
      Align x y c → Align (x ++ [a]) (y ++ [b]) (c + cost a b)
  | del (x y : List UInt8) (a : UInt8) (c : Nat) :
      Align x y c → Align (x ++ [a]) y (c + 1)
  | ins (x y : List UInt8) (b : UInt8) (c : Nat) :
      Align x y c → Align x (y ++ [b]) (c + 1)

/-- `d` is attained by an alignment and is a lower bound on every alignment
cost. Equivalently, `d` is the minimum edit cost. -/
def Optimal (x y : List UInt8) (d : Nat) : Prop :=
  Align x y d ∧ ∀ c, Align x y c → d ≤ c

theorem drev_nil (y : List UInt8) : drev [] y = y.length := rfl

theorem drev_cons (a : UInt8) (x y : List UInt8) :
    drev (a :: x) y = scan (drev x) a y := rfl

theorem scan_nil (prev : List UInt8 → Nat) (a : UInt8) :
    scan prev a [] = prev [] + 1 := rfl

theorem scan_cons (prev : List UInt8 → Nat) (a b : UInt8) (y : List UInt8) :
    scan prev a (b :: y) =
      min (min (scan prev a y + 1) (prev (b :: y) + 1)) (prev y + cost a b) := rfl

theorem drev_cons_cons (a b : UInt8) (x y : List UInt8) :
    drev (a :: x) (b :: y) =
      min (min (drev (a :: x) y + 1) (drev x (b :: y) + 1)) (drev x y + cost a b) := by
  rw [drev_cons, scan_cons, ← drev_cons]

theorem drev_nil_right (x : List UInt8) : drev x [] = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
      rw [drev_cons, scan_nil, ih]
      rfl

theorem D_nil (x : List UInt8) : D x [] = x.length := by
  simp [D, drev_nil_right, List.length_reverse]

theorem nil_D (y : List UInt8) : D [] y = y.length := by
  simp [D, drev_nil, List.length_reverse]

theorem D_step (x y : List UInt8) (a b : UInt8) :
    D (x ++ [a]) (y ++ [b]) =
      min (min (D (x ++ [a]) y + 1) (D x (y ++ [b]) + 1)) (D x y + cost a b) := by
  unfold D
  rw [List.reverse_append, List.reverse_append]
  simp only [List.reverse_singleton, List.nil_append, List.cons_append]
  rw [drev_cons_cons]

theorem align_append {x y x' y' : List UInt8} {c c' : Nat}
    (h : Align x y c) (h' : Align x' y' c') :
    Align (x ++ x') (y ++ y') (c + c') := by
  induction h' with
  | nil => simpa using h
  | diag u v a b d _h =>
      rename_i ih
      have hd := Align.diag (x ++ u) (y ++ v) a b (c + d) ih
      simpa [List.append_assoc, Nat.add_assoc] using hd
  | del u v a d _h =>
      rename_i ih
      have hd := Align.del (x ++ u) (y ++ v) a (c + d) ih
      simpa [List.append_assoc, Nat.add_assoc] using hd
  | ins u v b d _h =>
      rename_i ih
      have hd := Align.ins (x ++ u) (y ++ v) b (c + d) ih
      simpa [List.append_assoc, Nat.add_assoc] using hd

theorem align_min {u v : List UInt8} {a b : Nat}
    (ha : Align u v a) (hb : Align u v b) : Align u v (min a b) := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left h]
    exact ha
  · rw [Nat.min_eq_right h]
    exact hb

theorem drev_cons_le (a : UInt8) (x y : List UInt8) :
    drev (a :: x) y ≤ drev x y + 1 := by
  cases y with
  | nil =>
      rw [drev_nil_right, drev_nil_right]
      exact Nat.le_refl _
  | cons b y =>
      rw [drev_cons_cons]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)

theorem drev_ins_le (x : List UInt8) (b : UInt8) (y : List UInt8) :
    drev x (b :: y) ≤ drev x y + 1 := by
  cases x with
  | nil =>
      rw [drev_nil, drev_nil]
      exact Nat.le_refl _
  | cons a x =>
      rw [drev_cons_cons]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)

theorem drev_diag_le (a b : UInt8) (x y : List UInt8) :
    drev (a :: x) (b :: y) ≤ drev x y + cost a b := by
  rw [drev_cons_cons]
  exact Nat.min_le_right _ _

theorem align_del_singleton (a : UInt8) : Align [a] [] 1 := by
  have h := Align.del [] [] a 0 Align.nil
  simpa using h

theorem align_ins_singleton (b : UInt8) : Align [] [b] 1 := by
  have h := Align.ins [] [] b 0 Align.nil
  simpa using h

theorem align_diag_singleton (a b : UInt8) : Align [a] [b] (cost a b) := by
  have h := Align.diag [] [] a b 0 Align.nil
  simpa using h

theorem align_nil_left (y : List UInt8) : Align [] y y.length := by
  induction y with
  | nil => exact Align.nil
  | cons b y ih =>
      have h := align_append (align_ins_singleton b) ih
      rw [Nat.add_comm 1 y.length] at h
      simpa using h

theorem align_nil_right (x : List UInt8) : Align x [] x.length := by
  induction x with
  | nil => exact Align.nil
  | cons a x ih =>
      have h := align_append (align_del_singleton a) ih
      rw [Nat.add_comm 1 x.length] at h
      simpa using h

theorem drev_align : ∀ (rx ry : List UInt8), Align rx.reverse ry.reverse (drev rx ry)
  | [], ry => by
      rw [drev_nil]
      simpa [List.length_reverse] using align_nil_left ry.reverse
  | a :: rx, ry => by
      rw [drev_cons]
      rw [List.reverse_cons]
      induction ry with
      | nil =>
          rw [scan_nil]
          have h := align_append (drev_align rx []) (align_del_singleton a)
          simpa using h
      | cons b ry ih =>
          rw [scan_cons]
          rw [List.reverse_cons]
          have h1 : Align (rx.reverse ++ [a]) (ry.reverse ++ [b])
              (scan (drev rx) a ry + 1) := by
            have h := align_append ih (align_ins_singleton b)
            simpa using h
          have h2 : Align (rx.reverse ++ [a]) (ry.reverse ++ [b])
              (drev rx (b :: ry) + 1) := by
            have h := align_append (drev_align rx (b :: ry)) (align_del_singleton a)
            simpa [List.reverse_cons] using h
          have h3 : Align (rx.reverse ++ [a]) (ry.reverse ++ [b])
              (drev rx ry + cost a b) := by
            have h := align_append (drev_align rx ry) (align_diag_singleton a b)
            simpa using h
          exact align_min (align_min h1 h2) h3

theorem align_attained (x y : List UInt8) : Align x y (D x y) := by
  unfold D
  have h := drev_align x.reverse y.reverse
  simpa [List.reverse_reverse] using h

theorem align_lower {x y : List UInt8} {c : Nat} (h : Align x y c) : D x y ≤ c := by
  induction h with
  | nil => simp [D, drev_nil]
  | diag u v a b d _h =>
      rename_i ih
      have hD : D (u ++ [a]) (v ++ [b]) ≤ D u v + cost a b := by
        unfold D
        rw [List.reverse_append, List.reverse_append]
        simp only [List.reverse_singleton, List.nil_append, List.cons_append]
        exact drev_diag_le a b u.reverse v.reverse
      exact Nat.le_trans hD (Nat.add_le_add_right ih (cost a b))
  | del u v a d _h =>
      rename_i ih
      have hD : D (u ++ [a]) v ≤ D u v + 1 := by
        unfold D
        rw [List.reverse_append]
        simp only [List.reverse_singleton, List.nil_append, List.cons_append]
        exact drev_cons_le a u.reverse v.reverse
      exact Nat.le_trans hD (Nat.add_le_add_right ih 1)
  | ins u v b d _h =>
      rename_i ih
      have hD : D u (v ++ [b]) ≤ D u v + 1 := by
        unfold D
        rw [List.reverse_append]
        simp only [List.reverse_singleton, List.nil_append, List.cons_append]
        exact drev_ins_le u.reverse b v.reverse
      exact Nat.le_trans hD (Nat.add_le_add_right ih 1)

theorem D_optimal (x y : List UInt8) : Optimal x y (D x y) :=
  ⟨align_attained x y, fun _ hc => align_lower hc⟩

theorem drev_symm (x y : List UInt8) : drev x y = drev y x := by
  induction x generalizing y with
  | nil =>
      rw [drev_nil, drev_nil_right]
  | cons a x ih =>
      induction y with
      | nil =>
          rw [drev_nil_right, drev_nil]
      | cons b y ihy =>
          rw [drev_cons_cons, drev_cons_cons]
          rw [ih (b :: y), ih y, ihy, cost_symm a b]
          rw [Nat.min_comm (drev y (a :: x) + 1) (drev (b :: y) x + 1)]

theorem D_symm (x y : List UInt8) : D x y = D y x := by
  unfold D
  exact drev_symm x.reverse y.reverse

theorem align_le_max : ∀ (x y : List UInt8),
    ∃ c, Align x y c ∧ c ≤ max x.length y.length
  | [], y =>
      ⟨y.length, align_nil_left y, Nat.le_max_right _ _⟩
  | a :: x, [] =>
      ⟨(a :: x).length, align_nil_right (a :: x), Nat.le_max_left _ _⟩
  | a :: x, b :: y => by
      obtain ⟨c, hc, hb⟩ := align_le_max x y
      refine ⟨cost a b + c, ?_, ?_⟩
      · have h := align_append (align_diag_singleton a b) hc
        simpa using h
      · have h1 : cost a b + c ≤ 1 + max x.length y.length :=
          Nat.add_le_add (cost_le_one a b) hb
        have h2 : 1 + max x.length y.length = max (a :: x).length (b :: y).length := by
          rw [← Nat.add_max_add_left (a := 1) (b := x.length) (c := y.length)]
          simp only [List.length_cons]
          rw [Nat.add_comm 1 x.length, Nat.add_comm 1 y.length]
        rw [h2] at h1
        exact h1

theorem D_bound (x y : List UInt8) : D x y ≤ max x.length y.length := by
  obtain ⟨c, hc, hb⟩ := align_le_max x y
  exact Nat.le_trans (align_lower hc) hb

end NobleByteLev
