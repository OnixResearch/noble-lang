/-!
# GPU-HW-28a: Mechanized Soundness of Noble's Affine `dup: Copy` Discipline & LLVM `noalias`

This standalone Lean 4.35 proof formalizes Noble's affine type discipline
(`tools/noble-gpu-lower/src/affine_check.rs`) over a typed stack machine with
linear `Buffer` handles and copyable scalar/ADT values.

Main results (zero `sorry`, standard axioms only):
1. `step_preserves_safe`: every well-typed single step preserves buffer
   provenance disjointness (`StackDisjoint`) and allocator freshness.
2. `exec_preserves_safe`: multi-step execution of any well-typed Noble program
   preserves `StackDisjoint` at every step.
3. `bufPairKernel_noalias_sound`: whenever a well-typed program dispatches a
   two-buffer kernel (emitting LLVM `ptr noalias %a, ptr noalias %b`), the two
   live buffer root allocations are provably distinct (`id₁ ≠ id₂`).
4. `dup_on_buffer_untypable` & `dup_buffer_breaks_disjoint`: negative control
   showing `dup` on `Ty.buffer` is statically rejected and would violate
   `noalias` if permitted.
-/

namespace NobleAffineNoAlias

/-- Noble value types. Only `buffer` is affine/linear (non-`Copy`). -/
inductive Ty where
  | i64
  | f64
  | sum
  | buffer
  deriving DecidableEq, Repr

/-- `Copy` predicate matching `tools/noble-gpu-lower/src/affine_check.rs`. -/
def Ty.isCopy : Ty → Bool
  | .i64    => true
  | .f64    => true
  | .sum    => true
  | .buffer => false

/-- Runtime values. Every `buf` carries its unique allocation root provenance ID. -/
inductive Val where
  | scalar (t : Ty) (h : t.isCopy = true)
  | buf (rootId : Nat)

/-- Dynamic type of a runtime value. -/
def Val.ty : Val → Ty
  | .scalar t _ => t
  | .buf _      => .buffer

/-- Extract all live buffer provenance root IDs from a runtime stack. -/
def bufIds : List Val → List Nat
  | []                 => []
  | (.scalar _ _) :: s => bufIds s
  | (.buf id)     :: s => id :: bufIds s

/-- Helper: `List.Nodup` without external Mathlib imports. -/
inductive Nodup : List α → Prop where
  | nil : Nodup []
  | cons {a : α} {l : List α} : a ∉ l → Nodup l → Nodup (a :: l)

/-- Core aliasing invariant: all live buffer handles on the stack have distinct provenance roots. -/
def StackDisjoint (s : List Val) : Prop :=
  Nodup (bufIds s)

/-- Allocator freshness invariant: every live buffer provenance ID is strictly below `nextId`. -/
def FreshBound (nextId : Nat) (s : List Val) : Prop :=
  ∀ id, id ∈ bufIds s → id < nextId

/-- Well-typed runtime stack against a static type stack. -/
def StackTyped (ts : List Ty) (s : List Val) : Prop :=
  s.map Val.ty = ts

/-- Noble operations modeled for affine checking & LLVM `noalias` lowering. -/
inductive Op where
  | pushScalar (t : Ty) (h : t.isCopy = true)
  | allocBuf
  | dup
  | swap
  | drop
  | arith2
  | bufMutInPlace
  | bufFree
  | bufPairKernel

/-- Static typing relation `OpTyped op tsIn tsOut` matching `affine_check.rs`. -/
inductive OpTyped : Op → List Ty → List Ty → Prop where
  | pushScalar {t : Ty} {h : t.isCopy = true} {ts : List Ty} :
      OpTyped (.pushScalar t h) ts (t :: ts)
  | allocBuf {ts : List Ty} :
      OpTyped .allocBuf ts (.buffer :: ts)
  | dup {t : Ty} {ts : List Ty} (hCopy : t.isCopy = true) :
      OpTyped .dup (t :: ts) (t :: t :: ts)
  | swap {t1 t2 : Ty} {ts : List Ty} :
      OpTyped .swap (t1 :: t2 :: ts) (t2 :: t1 :: ts)
  | drop {t : Ty} {ts : List Ty} :
      OpTyped .drop (t :: ts) ts
  | arith2 {t : Ty} {ts : List Ty} (hCopy : t.isCopy = true) :
      OpTyped .arith2 (t :: t :: ts) (t :: ts)
  | bufMutInPlace {ts : List Ty} :
      OpTyped .bufMutInPlace (.buffer :: ts) (.buffer :: ts)
  | bufFree {ts : List Ty} :
      OpTyped .bufFree (.buffer :: ts) ts
  | bufPairKernel {ts : List Ty} :
      OpTyped .bufPairKernel (.buffer :: .buffer :: ts) (.buffer :: .buffer :: ts)

/-- Machine state: runtime value stack + monotonic allocation provenance counter. -/
structure State where
  stack  : List Val
  nextId : Nat

/-- Dynamic small-step operational semantics. -/
inductive Step : Op → State → State → Prop where
  | pushScalar {t : Ty} {h : t.isCopy = true} {s : List Val} {n : Nat} :
      Step (.pushScalar t h) ⟨s, n⟩ ⟨.scalar t h :: s, n⟩
  | allocBuf {s : List Val} {n : Nat} :
      Step .allocBuf ⟨s, n⟩ ⟨.buf n :: s, n + 1⟩
  | dup {v : Val} {s : List Val} {n : Nat} :
      Step .dup ⟨v :: s, n⟩ ⟨v :: v :: s, n⟩
  | swap {v1 v2 : Val} {s : List Val} {n : Nat} :
      Step .swap ⟨v1 :: v2 :: s, n⟩ ⟨v2 :: v1 :: s, n⟩
  | drop {v : Val} {s : List Val} {n : Nat} :
      Step .drop ⟨v :: s, n⟩ ⟨s, n⟩
  | arith2 {t : Ty} {h1 h2 : t.isCopy = true} {s : List Val} {n : Nat} :
      Step .arith2 ⟨.scalar t h1 :: .scalar t h2 :: s, n⟩ ⟨.scalar t h1 :: s, n⟩
  | bufMutInPlace {id : Nat} {s : List Val} {n : Nat} :
      Step .bufMutInPlace ⟨.buf id :: s, n⟩ ⟨.buf id :: s, n⟩
  | bufFree {id : Nat} {s : List Val} {n : Nat} :
      Step .bufFree ⟨.buf id :: s, n⟩ ⟨s, n⟩
  | bufPairKernel {id1 id2 : Nat} {s : List Val} {n : Nat} :
      Step .bufPairKernel ⟨.buf id1 :: .buf id2 :: s, n⟩ ⟨.buf id1 :: .buf id2 :: s, n⟩

/-- Combined runtime safety invariant: well-typed, pairwise-disjoint buffers, fresh allocator. -/
structure SafeState (ts : List Ty) (st : State) : Prop where
  typed    : StackTyped ts st.stack
  disjoint : StackDisjoint st.stack
  fresh    : FreshBound st.nextId st.stack

private theorem nodup_tail {a : α} {l : List α} (h : Nodup (a :: l)) : Nodup l := by
  cases h with
  | cons _ htail => exact htail

private theorem nodup_swap_head {a b : α} {l : List α} (h : Nodup (a :: b :: l)) :
    Nodup (b :: a :: l) := by
  cases h with
  | cons ha hbl =>
    cases hbl with
    | cons hb hl =>
      refine Nodup.cons ?_ (Nodup.cons ?_ hl)
      · intro hmem
        cases hmem with
        | head => exact ha (List.Mem.head l)
        | tail _ hbm => exact hb hbm
      · intro ham
        exact ha (List.Mem.tail b ham)

private theorem not_mem_of_fresh {n : Nat} {s : List Val} (hf : FreshBound n s) :
    n ∉ bufIds s := by
  intro hmem
  exact Nat.lt_irrefl n (hf n hmem)

private theorem fresh_mono {n : Nat} {s : List Val} (hf : FreshBound n s) :
    FreshBound (n + 1) s := by
  intro id hmem
  exact Nat.lt_trans (hf id hmem) (Nat.lt_succ_self n)

private theorem buf_ty_is_buffer {v : Val} (h : v.ty.isCopy = true) :
    ∀ id, v ≠ .buf id := by
  cases v with
  | scalar t ht =>
    intro id hEq
    cases hEq
  | buf id =>
    simp [Val.ty, Ty.isCopy] at h

/-- Theorem 1: Every well-typed single step preserves `SafeState` (`StackDisjoint` + `FreshBound`). -/
theorem step_preserves_safe
    {op : Op} {tsIn tsOut : List Ty} {st1 st2 : State}
    (hTy : OpTyped op tsIn tsOut)
    (hStep : Step op st1 st2)
    (hSafe : SafeState tsIn st1) :
    SafeState tsOut st2 := by
  rcases hSafe with ⟨hTyped, hDisj, hFresh⟩
  cases hStep with
  | pushScalar =>
    cases hTy with
    | pushScalar =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [StackTyped, Val.ty] using hTyped
      · simpa [StackDisjoint, bufIds] using hDisj
      · simpa [FreshBound, bufIds] using hFresh
  | allocBuf =>
    cases hTy with
    | allocBuf =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [StackTyped, Val.ty] using hTyped
      · exact Nodup.cons (not_mem_of_fresh hFresh) hDisj
      · intro id hmem
        cases hmem with
        | head => exact Nat.lt_succ_self _
        | tail _ htail => exact fresh_mono hFresh id htail
  | @dup v s n =>
    cases hTy with
    | @dup t ts hCopy =>
      simp [StackTyped] at hTyped
      rcases hTyped with ⟨hvTy, hsTy⟩
      cases v with
      | scalar tv htv =>
        simp [Val.ty] at hvTy
        subst hvTy
        refine ⟨?_, ?_, ?_⟩
        · simp [StackTyped, Val.ty, hsTy]
        · simpa [StackDisjoint, bufIds] using hDisj
        · simpa [FreshBound, bufIds] using hFresh
      | buf id =>
        simp [Val.ty] at hvTy
        subst hvTy
        simp [Ty.isCopy] at hCopy
  | @swap v1 v2 s n =>
    cases hTy with
    | swap =>
      simp [StackTyped] at hTyped
      rcases hTyped with ⟨h1, h2, hs⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [StackTyped, h1, h2, hs]
      · cases v1 <;> cases v2
        · simpa [StackDisjoint, bufIds] using hDisj
        · simpa [StackDisjoint, bufIds] using hDisj
        · simpa [StackDisjoint, bufIds] using hDisj
        · exact nodup_swap_head hDisj
      · intro id hmem
        cases v1 <;> cases v2
        · exact hFresh id hmem
        · exact hFresh id hmem
        · exact hFresh id hmem
        · simp [bufIds] at hmem
          rcases hmem with rfl | rfl | htail
          · exact hFresh _ (List.Mem.tail _ (List.Mem.head _))
          · exact hFresh _ (List.Mem.head _)
          · exact hFresh _ (List.Mem.tail _ (List.Mem.tail _ htail))
  | @drop v s n =>
    cases hTy with
    | drop =>
      simp [StackTyped] at hTyped
      rcases hTyped with ⟨_, hs⟩
      refine ⟨hs, ?_, ?_⟩
      · cases v with
        | scalar _ _ => simpa [StackDisjoint, bufIds] using hDisj
        | buf _      => exact nodup_tail hDisj
      · intro id hmem
        cases v with
        | scalar _ _ => exact hFresh id hmem
        | buf _      => exact hFresh id (List.Mem.tail _ hmem)
  | arith2 =>
    cases hTy with
    | arith2 =>
      simp [StackTyped, Val.ty] at hTyped
      rcases hTyped with ⟨h1, hs⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [StackTyped, Val.ty, h1, hs]
      · simpa [StackDisjoint, bufIds] using hDisj
      · simpa [FreshBound, bufIds] using hFresh
  | bufMutInPlace =>
    cases hTy with
    | bufMutInPlace =>
      exact ⟨hTyped, hDisj, hFresh⟩
  | bufFree =>
    cases hTy with
    | bufFree =>
      simp [StackTyped, Val.ty] at hTyped
      refine ⟨hTyped, nodup_tail hDisj, ?_⟩
      intro id hmem
      exact hFresh id (List.Mem.tail _ hmem)
  | bufPairKernel =>
    cases hTy with
    | bufPairKernel =>
      exact ⟨hTyped, hDisj, hFresh⟩

/-- Well-typed program sequence relation. -/
inductive ProgTyped : List Op → List Ty → List Ty → Prop where
  | nil {ts : List Ty} :
      ProgTyped [] ts ts
  | cons {op : Op} {ops : List Op} {ts1 ts2 ts3 : List Ty} :
      OpTyped op ts1 ts2 → ProgTyped ops ts2 ts3 → ProgTyped (op :: ops) ts1 ts3

/-- Multi-step operational execution. -/
inductive Exec : List Op → State → State → Prop where
  | nil {st : State} :
      Exec [] st st
  | cons {op : Op} {ops : List Op} {st1 st2 st3 : State} :
      Step op st1 st2 → Exec ops st2 st3 → Exec (op :: ops) st1 st3

/-- Theorem 2: Multi-step execution of any well-typed Noble program preserves `StackDisjoint`. -/
theorem exec_preserves_safe
    {ops : List Op} {tsIn tsOut : List Ty} {st1 st2 : State}
    (hProg : ProgTyped ops tsIn tsOut)
    (hExec : Exec ops st1 st2)
    (hSafe : SafeState tsIn st1) :
    SafeState tsOut st2 := by
  induction hExec generalizing tsIn with
  | nil =>
    cases hProg
    exact hSafe
  | cons hStep _ ih =>
    cases hProg with
    | cons hOp hRest =>
      exact ih hRest (step_preserves_safe hOp hStep hSafe)

/-- Theorem 3 (LLVM `noalias` Soundness): At any well-typed `bufPairKernel` dispatch,
    the two live buffer handles on top of the stack are provably distinct (`id₁ ≠ id₂`). -/
theorem bufPairKernel_noalias_sound
    {id1 id2 : Nat} {s : List Val} {n : Nat} {ts : List Ty}
    (hSafe : SafeState (.buffer :: .buffer :: ts) ⟨.buf id1 :: .buf id2 :: s, n⟩) :
    id1 ≠ id2 := by
  have hDisj : Nodup (id1 :: id2 :: bufIds s) := hSafe.disjoint
  cases hDisj with
  | cons hNotIn _ =>
    intro hEq
    subst hEq
    exact hNotIn (List.Mem.head _)

/-- Theorem 4a (Negative Control): `dup` on a linear `Ty.buffer` is statically rejected. -/
theorem dup_on_buffer_untypable (ts : List Ty) (tsOut : List Ty) :
    ¬ OpTyped .dup (.buffer :: ts) tsOut := by
  intro h
  cases h with
  | dup hCopy =>
    simp [Ty.isCopy] at hCopy

/-- Theorem 4b (Negative Control): Duplicating a buffer handle directly violates `StackDisjoint`. -/
theorem dup_buffer_breaks_disjoint (id : Nat) (s : List Val) :
    ¬ StackDisjoint (.buf id :: .buf id :: s) := by
  intro h
  cases h with
  | cons hNotIn _ =>
    exact hNotIn (List.Mem.head _)

#print axioms step_preserves_safe
#print axioms exec_preserves_safe
#print axioms bufPairKernel_noalias_sound
#print axioms dup_on_buffer_untypable
#print axioms dup_buffer_breaks_disjoint

end NobleAffineNoAlias
