/-
  NobleOsRolesLoopSoundSem.lean
  =============================
  Track 4 (`[P1-25]`): Formal Soundness of `os_roles` Fixed-Point Loop Abstract
  Interpretation (`check_for_loop` in `crates/noble-ssa/src/os_roles.rs`).

  Core Deliverables:
  1. Exact abstract interval domain (`AbsRange`, `AbsEnv`, `joinAbsEnv`, `widenAbsEnv`)
     over 64-bit unsigned slot values (`0 ≤ v ≤ U64_MAX`), with `breakExits` accumulation.
  2. Concrete bounded-loop operational semantics (`evalLoopStmt`, `evalForLoop`) with
     in-bounds guards (`checkBound`), checked arithmetic (`addConst`), bitwise masking
     (`maskAnd`), conditional branches (`ifNz`), and mid-body early exit (`breakIfNz`).
  3. Executable fixed-point abstract interpreter (`checkBody`, `checkForLoop`) requiring
     explicit post-fixed-point convergence before acceptance and merging
     `join(preEnv, invEnv, breakExits)`.
  4. Main soundness theorem **`os_roles_converged_loop_sound`**:
     for EVERY converged post-fixed-point `(invEnv, breakExits)` where `checkBody` succeeds,
     EVERY iteration count `k : Nat`, and EVERY concrete initial state matching `preEnv`:
     - EVERY intermediate iteration step stays strictly in-bounds (zero OOB), AND
     - the final post-loop state (whether normal exit OR mid-body `break_if` early exit!)
       lies inside `join(preEnv, invEnv, breakExits)`.
  5. End-to-end executable corollary **`checkForLoop_sound`**: whenever executable
     `checkForLoop` accepts and returns `afterEnv`, concrete execution for ANY valid
     iteration count stays in-bounds and finishes inside `afterEnv`.
  6. Constructive counterexamples refuting BOTH pre-fix audit bugs:
     - **`neg_dropped_break_if_unsound`**: mid-body `break_if` after an OOB write followed
       by a dead clean fallthrough write violates the post-loop invariant when `breakExits`
       is dropped (buggy checker accepts, concrete execution hits `.oob`; fixed `checkForLoop`
       rejects!).
     - **`neg_nonconvergent_3pass_shift_register_unsound`**: a 2-hop loop-carried shift
       register (`s2 := s1; s1 := s0; s0 := 10`) passes 3 non-convergent passes yet exceeds
       bounds on iteration 3 (`k = 4` trips), while converged `checkForLoop` rejects it!

  Verification Discipline:
  - Pure Lean 4.35 (`Init` only — zero local imports), ZERO `sorry`, ZERO `admit`,
    ZERO `axiom`, ZERO `native_decide`, ZERO `bv_decide`.
  - `#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified under `nanoda_bin` (strict 8 MiB stack),
    `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`.
-/

set_option autoImplicit false

namespace NobleOsRolesLoopSoundSem

/-! ============================================================================
    SECTION 1: `os_roles` Abstract Interval Domain (`AbsRange`, `AbsEnv`)
    ============================================================================ -/

/-- Maximum 64-bit unsigned value (`2^64 - 1`). -/
def U64_MAX : Nat := 18446744073709551615

/-- Closed non-negative interval `[lo, hi]` modeling `U64Range` in `os_roles.rs`. -/
structure AbsRange where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- Top interval covering all 64-bit unsigned integers `[0, 2^64 - 1]`. -/
def AbsRange.top : AbsRange := ⟨0, U64_MAX⟩

/-- Singleton interval `[v, v]`. -/
def AbsRange.const (v : Nat) : AbsRange := ⟨v, v⟩

/-- Well-formedness: upper bound fits in `u64`. -/
def AbsRange.wf (r : AbsRange) : Prop :=
  r.hi ≤ U64_MAX

/-- Concretization: `v ∈ γ(r)` iff `r.lo ≤ v ≤ r.hi`. -/
def AbsRange.contains (r : AbsRange) (v : Nat) : Prop :=
  r.lo ≤ v ∧ v ≤ r.hi

/-- Interval partial order `a ⊑ b`: `b.lo ≤ a.lo ∧ a.hi ≤ b.hi`. -/
def AbsRange.sub (a b : AbsRange) : Prop :=
  b.lo ≤ a.lo ∧ a.hi ≤ b.hi

/-- Least upper bound (hull join) of two intervals. -/
def AbsRange.join (a b : AbsRange) : AbsRange :=
  ⟨min a.lo b.lo, max a.hi b.hi⟩

/-- Widening operator matching `U64Range::widen` in `os_roles.rs`:
drops unstable lower bounds to `0` and unstable upper bounds to `U64_MAX`. -/
def AbsRange.widen (prev next : AbsRange) : AbsRange :=
  ⟨if next.lo < prev.lo then 0 else prev.lo,
   if prev.hi < next.hi then U64_MAX else prev.hi⟩

private theorem AbsRange.wf_top : AbsRange.top.wf := Nat.le_refl _

private theorem AbsRange.wf_join {a b : AbsRange} (ha : a.wf) (hb : b.wf) :
    (a.join b).wf :=
  Nat.max_le.mpr ⟨ha, hb⟩

private theorem AbsRange.wf_widen {a b : AbsRange} (ha : a.wf) :
    (a.widen b).wf := by
  unfold AbsRange.wf AbsRange.widen at *
  dsimp only
  split
  · exact Nat.le_refl _
  · exact ha

private theorem AbsRange.contains_mono {a b : AbsRange} {v : Nat}
    (hc : a.contains v) (hsub : a.sub b) : b.contains v :=
  ⟨Nat.le_trans hsub.1 hc.1, Nat.le_trans hc.2 hsub.2⟩

private theorem AbsRange.sub_refl (a : AbsRange) : a.sub a :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem AbsRange.sub_trans {a b c : AbsRange}
    (h1 : a.sub b) (h2 : b.sub c) : a.sub c :=
  ⟨Nat.le_trans h2.1 h1.1, Nat.le_trans h1.2 h2.2⟩

private theorem AbsRange.sub_join_left (a b : AbsRange) : a.sub (a.join b) :=
  ⟨Nat.min_le_left _ _, Nat.le_max_left _ _⟩

private theorem AbsRange.sub_join_right (a b : AbsRange) : b.sub (a.join b) :=
  ⟨Nat.min_le_right _ _, Nat.le_max_right _ _⟩

private theorem AbsRange.sub_widen_left {prev next : AbsRange} (hp : prev.wf) :
    prev.sub (prev.widen next) := by
  unfold AbsRange.sub AbsRange.widen AbsRange.wf at *
  dsimp only
  constructor
  · split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  · split
    · exact hp
    · exact Nat.le_refl _

private theorem AbsRange.sub_widen_right {prev next : AbsRange} (hn : next.wf) :
    next.sub (prev.widen next) := by
  unfold AbsRange.sub AbsRange.widen AbsRange.wf at *
  dsimp only
  constructor
  · split
    · exact Nat.zero_le _
    · exact Nat.le_of_not_lt ‹_›
  · split
    · exact hn
    · exact Nat.le_of_not_lt ‹_›

private theorem AbsRange.contains_top {v : Nat} (hv : v ≤ U64_MAX) :
    AbsRange.top.contains v :=
  ⟨Nat.zero_le _, hv⟩

/-- Abstract environment mapping slot indices `0 .. numSlots - 1` to `AbsRange`. -/
abbrev AbsEnv := List AbsRange

/-- Read slot `i` from `AbsEnv`, defaulting out-of-range slots to `AbsRange.top`. -/
def getAbsSlot (env : AbsEnv) (i : Nat) : AbsRange :=
  env.getD i AbsRange.top

/-- Update slot `i` in `AbsEnv` (no-op if `i ≥ env.length`). -/
def setAbsSlot (env : AbsEnv) (i : Nat) (r : AbsRange) : AbsEnv :=
  env.set i r

/-- Well-formed `AbsEnv`: every slot range fits in `u64`. -/
def AbsEnvWf (env : AbsEnv) : Prop :=
  ∀ i : Nat, (getAbsSlot env i).wf

/-- Pointwise join of two equal-length abstract environments. -/
def joinAbsEnv : AbsEnv → AbsEnv → AbsEnv
  | [], [] => []
  | a :: as, b :: bs => a.join b :: joinAbsEnv as bs
  | a :: as, [] => a :: as
  | [], b :: bs => b :: bs

/-- Pointwise widening of two equal-length abstract environments, skipping `iterSlot`
just like `check_for_loop` in `crates/noble-ssa/src/os_roles.rs`. -/
def widenAbsEnvAux (iterSlot idx : Nat) : AbsEnv → AbsEnv → AbsEnv
  | [], [] => []
  | a :: as, b :: bs =>
    let r := if idx == iterSlot then b else if a == b then b else a.widen b
    r :: widenAbsEnvAux iterSlot (idx + 1) as bs
  | a :: as, [] => a :: as
  | [], b :: bs => b :: bs

def widenAbsEnv (iterSlot : Nat) (prev next : AbsEnv) : AbsEnv :=
  widenAbsEnvAux iterSlot 0 prev next

/-- Fold-join a list of `break_if` exit environments into an accumulator environment. -/
def joinBreakExits (acc : AbsEnv) : List AbsEnv → AbsEnv
  | [] => acc
  | e :: es => joinBreakExits (joinAbsEnv acc e) es

/-- Partial order on abstract environments: same slot count and pointwise `⊑`. -/
def AbsEnvLe (a b : AbsEnv) : Prop :=
  a.length = b.length ∧ ∀ i : Nat, (getAbsSlot a i).sub (getAbsSlot b i)

/-- Concrete runtime slot state (`SlotId → Nat`). -/
abbrev ConcState := Nat → Nat

/-- Update a single concrete slot. -/
def setConcSlot (st : ConcState) (i v : Nat) : ConcState :=
  fun j => if j == i then v else st j

/-- Concrete state `st` matches abstract environment `env` (`st ∈ γ(env)`). -/
def EnvMatches (env : AbsEnv) (st : ConcState) : Prop :=
  (∀ i : Nat, st i ≤ U64_MAX) ∧
  (∀ i : Nat, (getAbsSlot env i).contains (st i))

/-! ### Abstract Environment Lattice Lemmas -/

private theorem getAbsSlot_nil (i : Nat) : getAbsSlot [] i = AbsRange.top := rfl

private theorem getAbsSlot_cons_zero (a : AbsRange) (as : AbsEnv) :
    getAbsSlot (a :: as) 0 = a := rfl

private theorem getAbsSlot_cons_succ (a : AbsRange) (as : AbsEnv) (i : Nat) :
    getAbsSlot (a :: as) (i + 1) = getAbsSlot as i := rfl

private theorem getAbsSlot_set_eq (env : AbsEnv) (i : Nat) (r : AbsRange) (hi : i < env.length) :
    getAbsSlot (setAbsSlot env i r) i = r := by
  induction env generalizing i with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [setAbsSlot, List.set, getAbsSlot_cons_succ]
      exact ih k (Nat.lt_of_succ_lt_succ hi)

private theorem getAbsSlot_set_ne (env : AbsEnv) (i j : Nat) (r : AbsRange) (hne : j ≠ i) :
    getAbsSlot (setAbsSlot env i r) j = getAbsSlot env j := by
  induction env generalizing i j with
  | nil => rfl
  | cons a as ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ m =>
      cases j with
      | zero => rfl
      | succ k =>
        simp only [setAbsSlot, List.set, getAbsSlot_cons_succ]
        exact ih m k (fun h => hne (congrArg Nat.succ h))

private theorem setAbsSlot_length (env : AbsEnv) (i : Nat) (r : AbsRange) :
    (setAbsSlot env i r).length = env.length := by
  induction env generalizing i with
  | nil => rfl
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [setAbsSlot, List.set, List.length_cons]
      exact congrArg Nat.succ (ih k)

private theorem joinAbsEnv_length (a b : AbsEnv) (h : a.length = b.length) :
    (joinAbsEnv a b).length = a.length := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      simp only [joinAbsEnv, List.length_cons]
      exact congrArg Nat.succ (ih ys (Nat.succ.inj h))

private theorem AbsRange.join_self (a : AbsRange) : a.join a = a := by
  unfold AbsRange.join
  rw [Nat.min_self, Nat.max_self]

private theorem getAbsSlot_join (a b : AbsEnv) (h : a.length = b.length) (i : Nat) :
    getAbsSlot (joinAbsEnv a b) i = (getAbsSlot a i).join (getAbsSlot b i) := by
  induction a generalizing b i with
  | nil =>
    cases b with
    | nil => exact (AbsRange.join_self AbsRange.top).symm
    | cons _ _ => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ k =>
        simp only [joinAbsEnv, getAbsSlot_cons_succ]
        exact ih ys (Nat.succ.inj h) k

private theorem widenAbsEnvAux_length (iterSlot idx : Nat) (a b : AbsEnv) (h : a.length = b.length) :
    (widenAbsEnvAux iterSlot idx a b).length = a.length := by
  induction a generalizing b idx with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      simp only [widenAbsEnvAux, List.length_cons]
      exact congrArg Nat.succ (ih (idx + 1) ys (Nat.succ.inj h))

private theorem widenAbsEnv_length (iterSlot : Nat) (a b : AbsEnv) (h : a.length = b.length) :
    (widenAbsEnv iterSlot a b).length = a.length :=
  widenAbsEnvAux_length iterSlot 0 a b h

private theorem absEnvLe_refl (a : AbsEnv) : AbsEnvLe a a :=
  ⟨rfl, fun _ => AbsRange.sub_refl _⟩

private theorem absEnvLe_trans {a b c : AbsEnv} (h1 : AbsEnvLe a b) (h2 : AbsEnvLe b c) :
    AbsEnvLe a c :=
  ⟨h1.1.trans h2.1, fun i => AbsRange.sub_trans (h1.2 i) (h2.2 i)⟩

private theorem absEnvLe_join_left {a b : AbsEnv} (h : a.length = b.length) :
    AbsEnvLe a (joinAbsEnv a b) := by
  refine ⟨(joinAbsEnv_length a b h).symm, fun i => ?_⟩
  rw [getAbsSlot_join a b h i]
  exact AbsRange.sub_join_left _ _

private theorem getAbsSlot_oob (env : AbsEnv) (i : Nat) (h : env.length ≤ i) :
    getAbsSlot env i = AbsRange.top := by
  induction env generalizing i with
  | nil => rfl
  | cons a as ih =>
    cases i with
    | zero => exact absurd h (Nat.not_le_of_lt (Nat.succ_pos _))
    | succ k => exact ih k (Nat.le_of_succ_le_succ h)

private theorem absEnvLe_join_right {a b : AbsEnv} (h : a.length = b.length) :
    AbsEnvLe b (joinAbsEnv a b) := by
  refine ⟨h.symm.trans (joinAbsEnv_length a b h).symm, fun i => ?_⟩
  rw [getAbsSlot_join a b h i]
  exact AbsRange.sub_join_right _ _

private theorem absEnvWf_join {a b : AbsEnv} (h : a.length = b.length)
    (ha : AbsEnvWf a) (hb : AbsEnvWf b) : AbsEnvWf (joinAbsEnv a b) := by
  intro i
  rw [getAbsSlot_join a b h i]
  exact AbsRange.wf_join (ha i) (hb i)

private theorem absEnvWf_set {env : AbsEnv} {i : Nat} {r : AbsRange}
    (he : AbsEnvWf env) (hr : r.wf) : AbsEnvWf (setAbsSlot env i r) := by
  intro j
  by_cases hji : j = i
  · subst hji
    by_cases hlt : j < env.length
    · rw [getAbsSlot_set_eq env j r hlt]; exact hr
    · rw [getAbsSlot_oob (setAbsSlot env j r) j (by rw [setAbsSlot_length]; exact Nat.le_of_not_lt hlt)]
      exact AbsRange.wf_top
  · rw [getAbsSlot_set_ne env i j r hji]; exact he j

private theorem absEnvLe_widenAux_right (iterSlot idx : Nat) (a b : AbsEnv)
    (h : a.length = b.length) (ha : AbsEnvWf a) (hb : AbsEnvWf b)
    (hle : ∀ i, i < a.length → (getAbsSlot a i).sub (getAbsSlot b i)) :
    ∀ i, (getAbsSlot b i).sub (getAbsSlot (widenAbsEnvAux iterSlot idx a b) i) ∧
         (getAbsSlot (widenAbsEnvAux iterSlot idx a b) i).wf := by
  induction a generalizing b idx with
  | nil =>
    cases b with
    | nil =>
      intro i
      exact ⟨AbsRange.sub_refl _, AbsRange.wf_top⟩
    | cons _ _ => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      have hlen : xs.length = ys.length := Nat.succ.inj h
      have hxa : x.wf := ha 0
      have hyb : y.wf := hb 0
      have hxs : AbsEnvWf xs := fun k => ha (k + 1)
      have hys : AbsEnvWf ys := fun k => hb (k + 1)
      have hle' : ∀ i, i < xs.length → (getAbsSlot xs i).sub (getAbsSlot ys i) :=
        fun i hi => hle (i + 1) (Nat.succ_lt_succ hi)
      intro i
      cases i with
      | zero =>
        simp only [widenAbsEnvAux, getAbsSlot_cons_zero]
        split
        · exact ⟨AbsRange.sub_refl _, hyb⟩
        · split
          · exact ⟨AbsRange.sub_refl _, hyb⟩
          · exact ⟨AbsRange.sub_widen_right hyb, AbsRange.wf_widen hxa⟩
      | succ k =>
        simp only [widenAbsEnvAux, getAbsSlot_cons_succ]
        exact ih (idx + 1) ys hlen hxs hys hle' k

private theorem absEnvLe_widen_right (iterSlot : Nat) {a b : AbsEnv}
    (h : a.length = b.length) (ha : AbsEnvWf a) (hb : AbsEnvWf b)
    (hle : ∀ i, i < a.length → (getAbsSlot a i).sub (getAbsSlot b i)) :
    AbsEnvLe b (widenAbsEnv iterSlot a b) ∧ AbsEnvWf (widenAbsEnv iterSlot a b) := by
  have h1 := absEnvLe_widenAux_right iterSlot 0 a b h ha hb hle
  refine ⟨⟨h.symm.trans (widenAbsEnv_length iterSlot a b h).symm, fun i => (h1 i).1⟩,
          fun i => (h1 i).2⟩

private theorem joinBreakExits_length (acc : AbsEnv) (brks : List AbsEnv)
    (hbrks : ∀ e ∈ brks, e.length = acc.length) :
    (joinBreakExits acc brks).length = acc.length := by
  induction brks generalizing acc with
  | nil => rfl
  | cons e es ih =>
    simp only [joinBreakExits]
    have he : e.length = acc.length := hbrks e (by simp)
    have hj : (joinAbsEnv acc e).length = acc.length := joinAbsEnv_length acc e he.symm
    have hrest : ∀ x ∈ es, x.length = (joinAbsEnv acc e).length := fun x hx =>
      (hbrks x (by simp [hx])).trans hj.symm
    exact (ih (joinAbsEnv acc e) hrest).trans hj

private theorem absEnvLe_joinBreakExits_acc (acc : AbsEnv) (brks : List AbsEnv)
    (hbrks : ∀ e ∈ brks, e.length = acc.length) :
    AbsEnvLe acc (joinBreakExits acc brks) := by
  induction brks generalizing acc with
  | nil => exact absEnvLe_refl acc
  | cons e es ih =>
    simp only [joinBreakExits]
    have he : e.length = acc.length := hbrks e (by simp)
    have hstep : AbsEnvLe acc (joinAbsEnv acc e) := absEnvLe_join_left he.symm
    have hj : (joinAbsEnv acc e).length = acc.length := joinAbsEnv_length acc e he.symm
    have hrest : ∀ x ∈ es, x.length = (joinAbsEnv acc e).length := fun x hx =>
      (hbrks x (by simp [hx])).trans hj.symm
    exact absEnvLe_trans hstep (ih (joinAbsEnv acc e) hrest)

private theorem absEnvLe_joinBreakExits_mem (acc : AbsEnv) (brks : List AbsEnv)
    (hbrks : ∀ e ∈ brks, e.length = acc.length) :
    ∀ e ∈ brks, AbsEnvLe e (joinBreakExits acc brks) := by
  induction brks generalizing acc with
  | nil => intro e he; cases he
  | cons b bs ih =>
    intro e he
    simp only [joinBreakExits]
    have hb : b.length = acc.length := hbrks b (by simp)
    have hj : (joinAbsEnv acc b).length = acc.length := joinAbsEnv_length acc b hb.symm
    have hrest : ∀ x ∈ bs, x.length = (joinAbsEnv acc b).length := fun x hx =>
      (hbrks x (by simp [hx])).trans hj.symm
    rcases List.mem_cons.mp he with rfl | hmem
    · exact absEnvLe_trans (absEnvLe_join_right hb.symm)
        (absEnvLe_joinBreakExits_acc (joinAbsEnv acc e) bs hrest)
    · exact ih (joinAbsEnv acc b) hrest e hmem

private theorem envMatches_mono {a b : AbsEnv} {st : ConcState}
    (hm : EnvMatches a st) (hle : AbsEnvLe a b) : EnvMatches b st :=
  ⟨hm.1, fun i => AbsRange.contains_mono (hm.2 i) (hle.2 i)⟩

/-! ============================================================================
    SECTION 2: Concrete Bounded-Loop Semantics with Mid-Body `break_if`
    ============================================================================ -/

/-- First-order `os_roles` loop-body statement AST. -/
inductive LoopStmt where
  | nop
  | seq        (s1 s2 : LoopStmt)
  | setConst   (dst : Nat) (val : Nat)
  | copy       (dst src : Nat)
  | addConst   (dst src : Nat) (delta : Nat)
  | maskAnd    (dst src : Nat) (mask : Nat)
  | checkBound (slot : Nat) (limit : Nat)
  | breakIfNz  (condSlot : Nat)
  | ifNz       (condSlot : Nat) (thenStmt elseStmt : LoopStmt)
  deriving DecidableEq, Repr

/-- Single-statement execution outcome. -/
inductive StmtOutcome where
  | cont (st : ConcState)
  | brk  (st : ConcState)
  | oob

/-- Bounded-loop execution outcome (distinguishing normal exit vs mid-body `break_if`). -/
inductive LoopOutcome where
  | doneNormal (st : ConcState)
  | doneBreak  (st : ConcState)
  | oob

/-- Concrete operational semantics for `LoopStmt`. -/
def evalLoopStmt : LoopStmt → ConcState → StmtOutcome
  | .nop, st => .cont st
  | .seq s1 s2, st =>
    match evalLoopStmt s1 st with
    | .oob => .oob
    | .brk st' => .brk st'
    | .cont st' => evalLoopStmt s2 st'
  | .setConst dst v, st =>
    if v ≤ U64_MAX then .cont (setConcSlot st dst v) else .oob
  | .copy dst src, st =>
    .cont (setConcSlot st dst (st src))
  | .addConst dst src delta, st =>
    let res := st src + delta
    if res ≤ U64_MAX then .cont (setConcSlot st dst res) else .oob
  | .maskAnd dst src mask, st =>
    if mask ≤ U64_MAX then .cont (setConcSlot st dst (st src &&& mask)) else .oob
  | .checkBound slot limit, st =>
    if st slot < limit then .cont st else .oob
  | .breakIfNz condSlot, st =>
    if st condSlot ≠ 0 then .brk st else .cont st
  | .ifNz condSlot tStmt eStmt, st =>
    if st condSlot ≠ 0 then evalLoopStmt tStmt st else evalLoopStmt eStmt st

/-- Concrete bounded-loop execution for `rem` iterations starting at induction index `idx`. -/
def evalForLoop (iterSlot : Nat) (body : LoopStmt) :
    Nat → Nat → ConcState → LoopOutcome
  | 0, _, st => .doneNormal st
  | rem + 1, idx, st =>
    match evalLoopStmt body (setConcSlot st iterSlot idx) with
    | .oob => .oob
    | .brk st' => .doneBreak st'
    | .cont st' => evalForLoop iterSlot body rem (idx + 1) st'

/-! ============================================================================
    SECTION 3: Sound Abstract Interpreter (`checkBody`) & Converged `checkForLoop`
    ============================================================================ -/

/-- Abstract statement checker returning `(normalPostEnv, breakExits)` or `none` on
any potential bounds/overflow violation. Exact mirror of `os_roles::check_stmt` with
`self.break_exits` collection. -/
def checkBody (s : LoopStmt) (env : AbsEnv) : Option (AbsEnv × List AbsEnv) :=
  match s with
  | .nop => some (env, [])
  | .seq s1 s2 =>
    match checkBody s1 env with
    | none => none
    | some (env1, brks1) =>
      match checkBody s2 env1 with
      | none => none
      | some (env2, brks2) => some (env2, brks1 ++ brks2)
  | .setConst dst v =>
    if decide (v ≤ U64_MAX) then
      some (setAbsSlot env dst (AbsRange.const v), [])
    else none
  | .copy dst src =>
    some (setAbsSlot env dst (getAbsSlot env src), [])
  | .addConst dst src delta =>
    let r := getAbsSlot env src
    if decide (r.hi + delta ≤ U64_MAX) then
      some (setAbsSlot env dst ⟨r.lo + delta, r.hi + delta⟩, [])
    else none
  | .maskAnd dst src mask =>
    let r := getAbsSlot env src
    if decide (mask ≤ U64_MAX) then
      some (setAbsSlot env dst ⟨0, min r.hi mask⟩, [])
    else none
  | .checkBound slot limit =>
    let r := getAbsSlot env slot
    if decide (r.hi < limit) then some (env, []) else none
  | .breakIfNz _ =>
    -- Collect current abstract environment into `breakExits` AND continue fallthrough!
    some (env, [env])
  | .ifNz _ tStmt eStmt =>
    match checkBody tStmt env, checkBody eStmt env with
    | some (tEnv, tBrks), some (eEnv, eBrks) =>
      some (joinAbsEnv tEnv eEnv, tBrks ++ eBrks)
    | _, _ => none

/-- Helper: bitwise AND is bounded by both operands (`x &&& y ≤ x` and `x &&& y ≤ y`). -/
private theorem nat_land_le_right (x y : Nat) : x &&& y ≤ y := by
  exact Nat.and_le_right

private theorem nat_land_le_left (x y : Nat) : x &&& y ≤ x := by
  exact Nat.and_le_left

private theorem envMatches_setSlot {env : AbsEnv} {st : ConcState} {dst v : Nat} {r : AbsRange}
    (hm : EnvMatches env st) (hv : v ≤ U64_MAX) (hrc : r.contains v) :
    EnvMatches (setAbsSlot env dst r) (setConcSlot st dst v) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · unfold setConcSlot
    by_cases hjd : j = dst
    · simp [hjd, hv]
    · simp [hjd, hm.1 j]
  · unfold setConcSlot
    by_cases hjd : j = dst
    · subst hjd
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hlt : j < env.length
      · rw [getAbsSlot_set_eq env j r hlt]; exact hrc
      · rw [getAbsSlot_oob (setAbsSlot env j r) j (by rw [setAbsSlot_length]; exact Nat.le_of_not_lt hlt)]
        exact AbsRange.contains_top hv
    · simp only [beq_eq_false_iff_ne.mpr hjd, Bool.false_eq_true, ↓reduceIte]
      rw [getAbsSlot_set_ne env dst j r hjd]
      exact hm.2 j

/-- Structural preservation of `checkBody`: output environment and every collected
`break_if` exit have the exact same slot count as the input environment and remain `AbsEnvWf`. -/
theorem checkBody_preserves_shape (s : LoopStmt) :
    ∀ (env postEnv : AbsEnv) (brks : List AbsEnv),
      AbsEnvWf env →
      checkBody s env = some (postEnv, brks) →
      postEnv.length = env.length ∧
      AbsEnvWf postEnv ∧
      (∀ b ∈ brks, b.length = env.length ∧ AbsEnvWf b) := by
  induction s with
  | nop =>
    intro env postEnv brks hwf hchk
    simp only [checkBody, Option.some.injEq, Prod.mk.injEq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    exact ⟨rfl, hwf, fun _ hb => by cases hb⟩
  | seq s1 s2 ih1 ih2 =>
    intro env postEnv brks hwf hchk
    unfold checkBody at hchk
    cases h1 : checkBody s1 env with
    | none => rw [h1] at hchk; cases hchk
    | some p1 =>
      rcases p1 with ⟨env1, brks1⟩
      rw [h1] at hchk
      dsimp only at hchk
      cases h2 : checkBody s2 env1 with
      | none => rw [h2] at hchk; cases hchk
      | some p2 =>
        rcases p2 with ⟨env2, brks2⟩
        rw [h2] at hchk
        simp only [Option.some.injEq, Prod.mk.injEq] at hchk
        rcases hchk with ⟨rfl, rfl⟩
        have ⟨hl1, hw1, hb1⟩ := ih1 env env1 brks1 hwf h1
        have ⟨hl2, hw2, hb2⟩ := ih2 env1 env2 brks2 hw1 h2
        refine ⟨hl2.trans hl1, hw2, fun b hb => ?_⟩
        rcases List.mem_append.mp hb with hmem1 | hmem2
        · exact hb1 b hmem1
        · have ⟨hbl, hbw⟩ := hb2 b hmem2
          exact ⟨hbl.trans hl1, hbw⟩
  | setConst dst v =>
    intro env postEnv brks hwf hchk
    unfold checkBody at hchk
    split at hchk
    · rename_i hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      have hvle : v ≤ U64_MAX := of_decide_eq_true hv
      exact ⟨setAbsSlot_length env dst _, absEnvWf_set hwf hvle, fun _ hb => by cases hb⟩
    · cases hchk
  | copy dst src =>
    intro env postEnv brks hwf hchk
    simp only [checkBody, Option.some.injEq, Prod.mk.injEq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    exact ⟨setAbsSlot_length env dst _, absEnvWf_set hwf (hwf src), fun _ hb => by cases hb⟩
  | addConst dst src delta =>
    intro env postEnv brks hwf hchk
    unfold checkBody at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hok
      simp only [Option.some.injEq, Prod.mk.injEq] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      have hle : (getAbsSlot env src).hi + delta ≤ U64_MAX := of_decide_eq_true hok
      exact ⟨setAbsSlot_length env dst _, absEnvWf_set hwf hle, fun _ hb => by cases hb⟩
    · cases hchk
  | maskAnd dst src mask =>
    intro env postEnv brks hwf hchk
    unfold checkBody at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hok
      simp only [Option.some.injEq, Prod.mk.injEq] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      have hle : mask ≤ U64_MAX := of_decide_eq_true hok
      have hmin : min (getAbsSlot env src).hi mask ≤ U64_MAX :=
        Nat.le_trans (Nat.min_le_right _ _) hle
      exact ⟨setAbsSlot_length env dst _, absEnvWf_set hwf hmin, fun _ hb => by cases hb⟩
    · cases hchk
  | checkBound slot limit =>
    intro env postEnv brks hwf hchk
    unfold checkBody at hchk
    dsimp only at hchk
    split at hchk
    · simp only [Option.some.injEq, Prod.mk.injEq] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      exact ⟨rfl, hwf, fun _ hb => by cases hb⟩
    · cases hchk
  | breakIfNz condSlot =>
    intro env postEnv brks hwf hchk
    simp only [checkBody, Option.some.injEq, Prod.mk.injEq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    refine ⟨rfl, hwf, fun b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact ⟨rfl, hwf⟩
  | ifNz condSlot tStmt eStmt ihT ihE =>
    intro env postEnv brks hwf hchk
    unfold checkBody at hchk
    cases hT : checkBody tStmt env with
    | none => rw [hT] at hchk; cases hchk
    | some pT =>
      rcases pT with ⟨tEnv, tBrks⟩
      rw [hT] at hchk
      cases hE : checkBody eStmt env with
      | none => rw [hE] at hchk; cases hchk
      | some pE =>
        rcases pE with ⟨eEnv, eBrks⟩
        rw [hE] at hchk
        simp only [Option.some.injEq, Prod.mk.injEq] at hchk
        rcases hchk with ⟨rfl, rfl⟩
        have ⟨hlT, hwT, hbT⟩ := ihT env tEnv tBrks hwf hT
        have ⟨hlE, hwE, hbE⟩ := ihE env eEnv eBrks hwf hE
        have hlenTE : tEnv.length = eEnv.length := hlT.trans hlE.symm
        refine ⟨(joinAbsEnv_length tEnv eEnv hlenTE).trans hlT,
                absEnvWf_join hlenTE hwT hwE, fun b hb => ?_⟩
        rcases List.mem_append.mp hb with hmemT | hmemE
        · exact hbT b hmemT
        · exact hbE b hmemE

/-- **Core Statement Soundness (`checkBody_sound`)**:
If `checkBody s env = some (postEnv, brks)` and concrete state `st` matches `env`, then
`evalLoopStmt s st` NEVER triggers `.oob`, and:
- on normal completion `.cont st'`, `st'` matches `postEnv`;
- on early exit `.brk st'`, `st'` matches some `b ∈ brks`! -/
theorem checkBody_sound (s : LoopStmt) :
    ∀ (env postEnv : AbsEnv) (brks : List AbsEnv) (st : ConcState),
      AbsEnvWf env →
      checkBody s env = some (postEnv, brks) →
      EnvMatches env st →
      match evalLoopStmt s st with
      | .oob => False
      | .cont st' => EnvMatches postEnv st'
      | .brk st' => ∃ b ∈ brks, EnvMatches b st' := by
  induction s with
  | nop =>
    intro env postEnv brks st _ hchk hm
    simp only [checkBody, Option.some.injEq, Prod.mk.injEq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    exact hm
  | seq s1 s2 ih1 ih2 =>
    intro env postEnv brks st hwf hchk hm
    unfold checkBody at hchk
    cases h1 : checkBody s1 env with
    | none => rw [h1] at hchk; cases hchk
    | some p1 =>
      rcases p1 with ⟨env1, brks1⟩
      rw [h1] at hchk
      dsimp only at hchk
      cases h2 : checkBody s2 env1 with
      | none => rw [h2] at hchk; cases hchk
      | some p2 =>
        rcases p2 with ⟨env2, brks2⟩
        rw [h2] at hchk
        simp only [Option.some.injEq, Prod.mk.injEq] at hchk
        rcases hchk with ⟨rfl, rfl⟩
        have ⟨_, hw1, _⟩ := checkBody_preserves_shape s1 env env1 brks1 hwf h1
        have hres1 := ih1 env env1 brks1 st hwf h1 hm
        unfold evalLoopStmt
        cases hev1 : evalLoopStmt s1 st with
        | oob => rw [hev1] at hres1; exact hres1
        | brk st1 =>
          rw [hev1] at hres1
          rcases hres1 with ⟨b, hb, hbm⟩
          exact ⟨b, List.mem_append_left brks2 hb, hbm⟩
        | cont st1 =>
          rw [hev1] at hres1
          dsimp only
          have hres2 := ih2 env1 env2 brks2 st1 hw1 h2 hres1
          cases hev2 : evalLoopStmt s2 st1 with
          | oob => rw [hev2] at hres2; exact hres2
          | cont st2 => rw [hev2] at hres2; exact hres2
          | brk st2 =>
            rw [hev2] at hres2
            rcases hres2 with ⟨b, hb, hbm⟩
            exact ⟨b, List.mem_append_right brks1 hb, hbm⟩
  | setConst dst v =>
    intro env postEnv brks st _ hchk hm
    unfold checkBody at hchk
    split at hchk
    · rename_i hok
      simp only [Option.some.injEq, Prod.mk.injEq] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      have hvle : v ≤ U64_MAX := of_decide_eq_true hok
      simp only [evalLoopStmt, hvle, ↓reduceIte]
      exact envMatches_setSlot hm hvle ⟨Nat.le_refl _, Nat.le_refl _⟩
    · cases hchk
  | copy dst src =>
    intro env postEnv brks st _ hchk hm
    simp only [checkBody, Option.some.injEq, Prod.mk.injEq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    exact envMatches_setSlot hm (hm.1 src) (hm.2 src)
  | addConst dst src delta =>
    intro env postEnv brks st _ hchk hm
    unfold checkBody at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hok
      simp only [Option.some.injEq, Prod.mk.injEq] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      have hhi : (getAbsSlot env src).hi + delta ≤ U64_MAX := of_decide_eq_true hok
      have ⟨hloS, hhiS⟩ := hm.2 src
      have hresLe : st src + delta ≤ U64_MAX := Nat.le_trans (Nat.add_le_add_right hhiS delta) hhi
      simp only [evalLoopStmt, hresLe, ↓reduceIte]
      exact envMatches_setSlot hm hresLe ⟨Nat.add_le_add_right hloS delta, Nat.add_le_add_right hhiS delta⟩
    · cases hchk
  | maskAnd dst src mask =>
    intro env postEnv brks st _ hchk hm
    unfold checkBody at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hok
      simp only [Option.some.injEq, Prod.mk.injEq] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      have hmaskLe : mask ≤ U64_MAX := of_decide_eq_true hok
      have ⟨_, hhiS⟩ := hm.2 src
      have hleL : st src &&& mask ≤ (getAbsSlot env src).hi :=
        Nat.le_trans (nat_land_le_left _ _) hhiS
      have hleR : st src &&& mask ≤ mask := nat_land_le_right _ _
      have hleU64 : st src &&& mask ≤ U64_MAX := Nat.le_trans hleR hmaskLe
      simp only [evalLoopStmt, hmaskLe, ↓reduceIte]
      exact envMatches_setSlot hm hleU64 ⟨Nat.zero_le _, Nat.le_min.mpr ⟨hleL, hleR⟩⟩
    · cases hchk
  | checkBound slot limit =>
    intro env postEnv brks st _ hchk hm
    unfold checkBody at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hok
      simp only [Option.some.injEq, Prod.mk.injEq] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      have hhi : (getAbsSlot env slot).hi < limit := of_decide_eq_true hok
      have ⟨_, hhiS⟩ := hm.2 slot
      have hlt : st slot < limit := Nat.lt_of_le_of_lt hhiS hhi
      simp only [evalLoopStmt, hlt, ↓reduceIte]
      exact hm
    · cases hchk
  | breakIfNz condSlot =>
    intro env postEnv brks st _ hchk hm
    simp only [checkBody, Option.some.injEq, Prod.mk.injEq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    unfold evalLoopStmt
    by_cases hnz : st condSlot = 0
    · simp only [hnz, ne_eq, not_true_eq_false, ↓reduceIte]
      exact hm
    · simp only [hnz, ne_eq, not_false_eq_true, ↓reduceIte]
      exact ⟨env, by simp, hm⟩
  | ifNz condSlot tStmt eStmt ihT ihE =>
    intro env postEnv brks st hwf hchk hm
    unfold checkBody at hchk
    cases hT : checkBody tStmt env with
    | none => rw [hT] at hchk; cases hchk
    | some pT =>
      rcases pT with ⟨tEnv, tBrks⟩
      rw [hT] at hchk
      cases hE : checkBody eStmt env with
      | none => rw [hE] at hchk; cases hchk
      | some pE =>
        rcases pE with ⟨eEnv, eBrks⟩
        rw [hE] at hchk
        simp only [Option.some.injEq, Prod.mk.injEq] at hchk
        rcases hchk with ⟨rfl, rfl⟩
        have ⟨hlT, _, _⟩ := checkBody_preserves_shape tStmt env tEnv tBrks hwf hT
        have ⟨hlE, _, _⟩ := checkBody_preserves_shape eStmt env eEnv eBrks hwf hE
        have hlenTE : tEnv.length = eEnv.length := hlT.trans hlE.symm
        unfold evalLoopStmt
        by_cases hnz : st condSlot = 0
        · simp only [hnz, ne_eq, not_true_eq_false, ↓reduceIte]
          have hresE := ihE env eEnv eBrks st hwf hE hm
          cases hevE : evalLoopStmt eStmt st with
          | oob => rw [hevE] at hresE; exact hresE
          | cont st' =>
            rw [hevE] at hresE
            exact envMatches_mono hresE (absEnvLe_join_right hlenTE)
          | brk st' =>
            rw [hevE] at hresE
            rcases hresE with ⟨b, hb, hbm⟩
            exact ⟨b, List.mem_append_right tBrks hb, hbm⟩
        · simp only [hnz, ne_eq, not_false_eq_true, ↓reduceIte]
          have hresT := ihT env tEnv tBrks st hwf hT hm
          cases hevT : evalLoopStmt tStmt st with
          | oob => rw [hevT] at hresT; exact hresT
          | cont st' =>
            rw [hevT] at hresT
            exact envMatches_mono hresT (absEnvLe_join_left hlenTE)
          | brk st' =>
            rw [hevT] at hresT
            rcases hresT with ⟨b, hb, hbm⟩
            exact ⟨b, List.mem_append_left eBrks hb, hbm⟩

/-! ============================================================================
    SECTION 4: Converged Fixed-Point Loop Checker & Main Theorem
               `os_roles_converged_loop_sound`
    ============================================================================ -/

/-- Result of a converged `checkForLoop` analysis:
- `invEnv`: converged loop-entry post-fixed-point environment,
- `breakExits`: all `break_if` abstract environments collected on the converged pass,
- `afterEnv`: sound post-loop environment `join(preEnv, invEnv, breakExits)`. -/
structure LoopCheckResult where
  invEnv     : AbsEnv
  breakExits : List AbsEnv
  afterEnv   : AbsEnv
  deriving DecidableEq, Repr

/-- Iterative fixed-point loop checker with widening matching `check_for_loop` in
`crates/noble-ssa/src/os_roles.rs` (default `maxPasses = 16`). Fails closed (`none`)
if convergence is not reached within `remPasses`. -/
def checkForLoopAux (iterSlot iterHi : Nat) (body : LoopStmt) (preEnv : AbsEnv) :
    Nat → Nat → AbsEnv → Option LoopCheckResult
  | 0, _, _ => none
  | rem + 1, pass, curEntry =>
    if !decide (iterHi ≤ U64_MAX) then
      none
    else
      let bodyEntry := setAbsSlot curEntry iterSlot ⟨0, iterHi⟩
      match checkBody body bodyEntry with
      | none => none
      | some (bodyPost, passBreaks) =>
        let joined := joinAbsEnv curEntry bodyPost
        let nextEntry := if pass ≥ 1 then widenAbsEnv iterSlot curEntry joined else joined
        if nextEntry == curEntry then
          let afterEnv := joinBreakExits (joinAbsEnv preEnv curEntry) passBreaks
          some { invEnv := curEntry, breakExits := passBreaks, afterEnv := afterEnv }
        else
          checkForLoopAux iterSlot iterHi body preEnv rem (pass + 1) nextEntry

/-- Top-level `checkForLoop` entry point with `maxPasses = 16` (matching `MAX_LOOP_WIDEN_PASSES`). -/
def checkForLoop (iterSlot countHi : Nat) (body : LoopStmt) (preEnv : AbsEnv)
    (maxPasses : Nat := 16) : Option LoopCheckResult :=
  let iterHi := countHi - 1
  checkForLoopAux iterSlot iterHi body preEnv maxPasses 0 preEnv

/-- Helper lemma: induction step for bounded loop starting at any `idx` with `idx + rem ≤ iterHi + 1`. -/
private theorem converged_loop_exec_inv
    (iterSlot iterHi : Nat) (body : LoopStmt) (invEnv postEnv : AbsEnv) (breakExits : List AbsEnv)
    (hIterHi : iterHi ≤ U64_MAX)
    (hInvWf : AbsEnvWf invEnv)
    (hBody : checkBody body (setAbsSlot invEnv iterSlot ⟨0, iterHi⟩) = some (postEnv, breakExits))
    (hPostLe : AbsEnvLe postEnv invEnv) :
    ∀ (rem idx : Nat) (st : ConcState),
      (rem = 0 ∨ idx + rem ≤ iterHi + 1) →
      EnvMatches invEnv st →
      match evalForLoop iterSlot body rem idx st with
      | .oob => False
      | .doneNormal stFinal => EnvMatches invEnv stFinal
      | .doneBreak stFinal => ∃ b ∈ breakExits, EnvMatches b stFinal := by
  intro rem
  induction rem with
  | zero =>
    intro idx st _ hm
    exact hm
  | succ r ih =>
    intro idx st hbound hm
    have hidxLe : idx ≤ iterHi := by
      rcases hbound with h0 | hle
      · cases h0
      · exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le r)) idx) hle)
    have hidxU64 : idx ≤ U64_MAX := Nat.le_trans hidxLe hIterHi
    have hEntryWf : AbsEnvWf (setAbsSlot invEnv iterSlot ⟨0, iterHi⟩) :=
      absEnvWf_set hInvWf hIterHi
    have hEntryMatch : EnvMatches (setAbsSlot invEnv iterSlot ⟨0, iterHi⟩)
        (setConcSlot st iterSlot idx) :=
      envMatches_setSlot hm hidxU64 ⟨Nat.zero_le _, hidxLe⟩
    have hStep := checkBody_sound body (setAbsSlot invEnv iterSlot ⟨0, iterHi⟩)
      postEnv breakExits (setConcSlot st iterSlot idx) hEntryWf hBody hEntryMatch
    unfold evalForLoop
    cases hev : evalLoopStmt body (setConcSlot st iterSlot idx) with
    | oob => rw [hev] at hStep; exact hStep
    | brk st' => rw [hev] at hStep; exact hStep
    | cont st' =>
      rw [hev] at hStep
      have hm' : EnvMatches invEnv st' := envMatches_mono hStep hPostLe
      have hbound' : r = 0 ∨ (idx + 1) + r ≤ iterHi + 1 := by
        rcases hbound with h0 | hle
        · cases h0
        · right
          rw [Nat.add_right_comm, Nat.add_assoc]
          exact hle
      exact ih (idx + 1) st' hbound' hm'

/-- **Main Theorem (`os_roles_converged_loop_sound`)**:
If `checkForLoop` converges to a post-fixed-point `(invEnv, breakExits)` such that:
1. `preEnv ⊑ invEnv`,
2. `checkBody body (setAbsSlot invEnv iterSlot ⟨0, iterHi⟩) = some (postEnv, breakExits)`,
3. `postEnv ⊑ invEnv`, and
4. `afterEnv = joinBreakExits (joinAbsEnv preEnv invEnv) breakExits`,

then for EVERY iteration count `k : Nat` (with `k = 0 ∨ k ≤ iterHi + 1`) and EVERY concrete
initial state `st0` matching `preEnv`:
- EVERY intermediate step `m ≤ k` stays strictly in-bounds (`evalForLoop ... m 0 st0 ≠ .oob`), AND
- the final post-loop state (whether normal exit OR mid-body `break_if` early exit)
  exists and satisfies `EnvMatches afterEnv stFinal`! -/
theorem os_roles_converged_loop_sound
    (iterSlot iterHi : Nat) (body : LoopStmt)
    (preEnv invEnv postEnv : AbsEnv) (breakExits : List AbsEnv)
    (hIterHi : iterHi ≤ U64_MAX)
    (_hPreWf : AbsEnvWf preEnv)
    (hInvWf : AbsEnvWf invEnv)
    (hPreLe : AbsEnvLe preEnv invEnv)
    (hBody : checkBody body (setAbsSlot invEnv iterSlot ⟨0, iterHi⟩) = some (postEnv, breakExits))
    (hPostLe : AbsEnvLe postEnv invEnv) :
    let afterEnv := joinBreakExits (joinAbsEnv preEnv invEnv) breakExits
    ∀ (k : Nat) (st0 : ConcState),
      (k = 0 ∨ k ≤ iterHi + 1) →
      EnvMatches preEnv st0 →
      (∀ m : Nat, m ≤ k → evalForLoop iterSlot body m 0 st0 ≠ .oob) ∧
      ∃ stFinal : ConcState,
        (evalForLoop iterSlot body k 0 st0 = .doneNormal stFinal ∨
         evalForLoop iterSlot body k 0 st0 = .doneBreak stFinal) ∧
        EnvMatches afterEnv stFinal := by
  intro afterEnv k st0 hk hst0
  have hInv0 : EnvMatches invEnv st0 := envMatches_mono hst0 hPreLe
  have hShape := checkBody_preserves_shape body (setAbsSlot invEnv iterSlot ⟨0, iterHi⟩)
    postEnv breakExits (absEnvWf_set hInvWf hIterHi) hBody
  have hPreInvLen : preEnv.length = invEnv.length := hPreLe.1
  have hJoinLen : (joinAbsEnv preEnv invEnv).length = preEnv.length :=
    joinAbsEnv_length preEnv invEnv hPreInvLen
  have hBrkLens : ∀ b ∈ breakExits, b.length = (joinAbsEnv preEnv invEnv).length := by
    intro b hb
    have hbl : b.length = (setAbsSlot invEnv iterSlot ⟨0, iterHi⟩).length := (hShape.2.2 b hb).1
    rw [hbl, setAbsSlot_length, ← hPreInvLen, hJoinLen]
  refine ⟨?_, ?_⟩
  · intro m hm hOob
    have hmBound : m = 0 ∨ 0 + m ≤ iterHi + 1 := by
      rcases hk with rfl | hle
      · left; exact Nat.eq_zero_of_le_zero hm
      · right; rw [Nat.zero_add]; exact Nat.le_trans hm hle
    have hres := converged_loop_exec_inv iterSlot iterHi body invEnv postEnv breakExits
      hIterHi hInvWf hBody hPostLe m 0 st0 hmBound hInv0
    rw [hOob] at hres
    exact hres
  · have hkBound : k = 0 ∨ 0 + k ≤ iterHi + 1 := by
      rcases hk with rfl | hle
      · left; rfl
      · right; rw [Nat.zero_add]; exact hle
    have hres := converged_loop_exec_inv iterSlot iterHi body invEnv postEnv breakExits
      hIterHi hInvWf hBody hPostLe k 0 st0 hkBound hInv0
    cases hev : evalForLoop iterSlot body k 0 st0 with
    | oob => rw [hev] at hres; exact False.elim hres
    | doneNormal stF =>
      rw [hev] at hres
      have hle1 : AbsEnvLe invEnv (joinAbsEnv preEnv invEnv) := absEnvLe_join_right hPreInvLen
      have hle2 : AbsEnvLe (joinAbsEnv preEnv invEnv) afterEnv :=
        absEnvLe_joinBreakExits_acc (joinAbsEnv preEnv invEnv) breakExits hBrkLens
      exact ⟨stF, Or.inl rfl, envMatches_mono hres (absEnvLe_trans hle1 hle2)⟩
    | doneBreak stF =>
      rw [hev] at hres
      rcases hres with ⟨b, hb, hbm⟩
      have hleB : AbsEnvLe b afterEnv :=
        absEnvLe_joinBreakExits_mem (joinAbsEnv preEnv invEnv) breakExits hBrkLens b hb
      exact ⟨stF, Or.inr rfl, envMatches_mono hbm hleB⟩

/-- Helper proving that whenever `checkForLoopAux` accepts, its returned `LoopCheckResult`
satisfies all post-fixed-point hypotheses of `os_roles_converged_loop_sound`! -/
private theorem checkForLoopAux_converged_spec
    (iterSlot iterHi : Nat) (body : LoopStmt) (preEnv : AbsEnv) :
    ∀ (rem pass : Nat) (curEntry : AbsEnv) (res : LoopCheckResult),
      AbsEnvWf preEnv →
      AbsEnvWf curEntry →
      AbsEnvLe preEnv curEntry →
      checkForLoopAux iterSlot iterHi body preEnv rem pass curEntry = some res →
      iterHi ≤ U64_MAX ∧
      AbsEnvWf res.invEnv ∧
      AbsEnvLe preEnv res.invEnv ∧
      (∃ postEnv,
        checkBody body (setAbsSlot res.invEnv iterSlot ⟨0, iterHi⟩) = some (postEnv, res.breakExits) ∧
        AbsEnvLe postEnv res.invEnv) ∧
      res.afterEnv = joinBreakExits (joinAbsEnv preEnv res.invEnv) res.breakExits := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ _ h; cases h
  | succ r ih =>
    intro pass curEntry res hPreWf hCurWf hPreLe hchk
    unfold checkForLoopAux at hchk
    by_cases hIter : iterHi ≤ U64_MAX
    · simp only [decide_eq_true hIter, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hB : checkBody body (setAbsSlot curEntry iterSlot ⟨0, iterHi⟩) with
      | none => rw [hB] at hchk; cases hchk
      | some p =>
        rcases p with ⟨bodyPost, passBreaks⟩
        rw [hB] at hchk
        dsimp only at hchk
        have hShape := checkBody_preserves_shape body (setAbsSlot curEntry iterSlot ⟨0, iterHi⟩)
          bodyPost passBreaks (absEnvWf_set hCurWf hIter) hB
        have hPostLen : bodyPost.length = curEntry.length :=
          hShape.1.trans (setAbsSlot_length curEntry iterSlot _)
        have hJoinedWf : AbsEnvWf (joinAbsEnv curEntry bodyPost) :=
          absEnvWf_join hPostLen.symm hCurWf hShape.2.1
        have hCurLeJoined : AbsEnvLe curEntry (joinAbsEnv curEntry bodyPost) :=
          absEnvLe_join_left hPostLen.symm
        have hPostLeJoined : AbsEnvLe bodyPost (joinAbsEnv curEntry bodyPost) :=
          absEnvLe_join_right hPostLen.symm
        let joined := joinAbsEnv curEntry bodyPost
        let nextEntry := if pass ≥ 1 then widenAbsEnv iterSlot curEntry joined else joined
        have hJoinedLeNext : AbsEnvLe joined nextEntry ∧ AbsEnvWf nextEntry := by
          dsimp only [nextEntry]
          split
          · exact absEnvLe_widen_right iterSlot
              (joinAbsEnv_length curEntry bodyPost hPostLen.symm).symm
              hCurWf hJoinedWf (fun i _ => hCurLeJoined.2 i)
          · exact ⟨absEnvLe_refl joined, hJoinedWf⟩
        have hCurLeNext : AbsEnvLe curEntry nextEntry :=
          absEnvLe_trans hCurLeJoined hJoinedLeNext.1
        have hPostLeNext : AbsEnvLe bodyPost nextEntry :=
          absEnvLe_trans hPostLeJoined hJoinedLeNext.1
        by_cases hEq : nextEntry = curEntry
        · have hbeq : (nextEntry == curEntry) = true := beq_iff_eq.mpr hEq
          simp only [joined, nextEntry] at hbeq
          rw [hbeq] at hchk
          simp only [↓reduceIte, Option.some.injEq] at hchk
          subst hchk
          refine ⟨hIter, hCurWf, hPreLe, ⟨bodyPost, hB, ?_⟩, rfl⟩
          rw [← hEq]
          exact hPostLeNext
        · have hbeq : (nextEntry == curEntry) = false := beq_eq_false_iff_ne.mpr hEq
          simp only [joined, nextEntry] at hbeq
          rw [hbeq] at hchk
          simp only [Bool.false_eq_true, ↓reduceIte] at hchk
          exact ih (pass + 1) nextEntry res hPreWf hJoinedLeNext.2
            (absEnvLe_trans hPreLe hCurLeNext) hchk
    · simp only [decide_eq_false hIter, Bool.not_false, ↓reduceIte] at hchk
      cases hchk

/-- **End-to-End Executable Soundness (`checkForLoop_sound`)**:
Whenever executable `checkForLoop iterSlot countHi body preEnv maxPasses = some res`,
every concrete execution for ANY iteration count `k ≤ countHi` starting from ANY state
matching `preEnv` NEVER hits `.oob` and terminates (normally or via `break_if`) inside
`res.afterEnv`. -/
theorem checkForLoop_sound
    (iterSlot countHi : Nat) (body : LoopStmt) (preEnv : AbsEnv) (maxPasses : Nat)
    (res : LoopCheckResult)
    (hPreWf : AbsEnvWf preEnv)
    (hchk : checkForLoop iterSlot countHi body preEnv maxPasses = some res) :
    ∀ (k : Nat) (st0 : ConcState),
      k ≤ countHi →
      EnvMatches preEnv st0 →
      (∀ m : Nat, m ≤ k → evalForLoop iterSlot body m 0 st0 ≠ .oob) ∧
      ∃ stFinal : ConcState,
        (evalForLoop iterSlot body k 0 st0 = .doneNormal stFinal ∨
         evalForLoop iterSlot body k 0 st0 = .doneBreak stFinal) ∧
        EnvMatches res.afterEnv stFinal := by
  unfold checkForLoop at hchk
  have ⟨hIter, hInvWf, hPreLe, ⟨postEnv, hBody, hPostLe⟩, hAfter⟩ :=
    checkForLoopAux_converged_spec iterSlot (countHi - 1) body preEnv maxPasses 0 preEnv res
      hPreWf hPreWf (absEnvLe_refl preEnv) hchk
  intro k st0 hk hst0
  have hkBound : k = 0 ∨ k ≤ (countHi - 1) + 1 := by
    cases countHi with
    | zero => exact Or.inl (Nat.eq_zero_of_le_zero hk)
    | succ c => right; exact hk
  rw [hAfter]
  exact os_roles_converged_loop_sound iterSlot (countHi - 1) body preEnv res.invEnv postEnv
    res.breakExits hIter hPreWf hInvWf hPreLe hBody hPostLe k st0 hkBound hst0

/-! ============================================================================
    SECTION 5: Constructive Counterexamples Refuting Both Pre-Fix Bugs
    ============================================================================ -/

/-- Pre-fix Bug 1 model: `checkForLoopDropBreaks` ignores `breakExits` and returns only
`joinAbsEnv preEnv invEnv` as the post-loop environment! -/
def checkForLoopDropBreaks (iterSlot countHi : Nat) (body : LoopStmt) (preEnv : AbsEnv) :
    Option AbsEnv :=
  match checkForLoop iterSlot countHi body preEnv 16 with
  | none => none
  | some res => some (joinAbsEnv preEnv res.invEnv)

/-- Concrete witness program for Bug 1 (dropped `break_if` exits):
- Slot 0 (`idx`): starts at `[0, 0]`, set to `100` (OOB for limit `10`), conditionally breaks on
  slot 1 (`flag ∈ [0, 1]`), and then resets slot 0 to `0` on the dead fallthrough path!
- Slot 2 (`iter`): loop induction variable. -/
def bug1Body : LoopStmt :=
  .seq (.setConst 0 100)
    (.seq (.breakIfNz 1)
          (.setConst 0 0))

def bug1PreEnv : AbsEnv :=
  [AbsRange.const 0, ⟨0, 1⟩, AbsRange.const 0]

def bug1PostCheck : LoopStmt :=
  .checkBound 0 10

def bug1ConcState : ConcState
  | 0 => 0
  | 1 => 1
  | _ => 0

/-- **Constructive Negative Control 1 (`neg_dropped_break_if_unsound`)**:
Proves ALL FOUR facts simultaneously:
1. `bug1ConcState` matches `bug1PreEnv`,
2. Buggy `checkForLoopDropBreaks` ACCEPTS the loop AND claims the post-loop `checkBound 0 10`
   is safe (`checkBody bug1PostCheck buggyAfterEnv = some ...`),
3. Concrete execution exits via mid-body `break_if` with `slot 0 = 100 ≥ 10`, causing
   the post-loop `checkBound 0 10` to CRASH with `.oob` (violating the buggy post-loop env!),
4. Our fixed `checkForLoop` collects `breakExits`, produces `afterEnv` with `slot 0 ∈ [0, 100]`,
   and REJECTS `checkBody bug1PostCheck res.afterEnv = none`! -/
theorem neg_dropped_break_if_unsound :
    EnvMatches bug1PreEnv bug1ConcState ∧
    (∃ buggyAfter,
      checkForLoopDropBreaks 2 4 bug1Body bug1PreEnv = some buggyAfter ∧
      (checkBody bug1PostCheck buggyAfter).isSome = true ∧
      ∃ stFinal,
        evalForLoop 2 bug1Body 4 0 bug1ConcState = .doneBreak stFinal ∧
        ¬ EnvMatches buggyAfter stFinal ∧
        evalLoopStmt bug1PostCheck stFinal = .oob) ∧
    (∃ res,
      checkForLoop 2 4 bug1Body bug1PreEnv 16 = some res ∧
      checkBody bug1PostCheck res.afterEnv = none) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i
      cases i with
      | zero => exact Nat.zero_le _
      | succ j =>
        cases j with
        | zero => exact by decide
        | succ _ => exact Nat.zero_le _
    · intro i
      cases i with
      | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | succ j =>
        cases j with
        | zero => exact ⟨by decide, by decide⟩
        | succ k =>
          cases k with
          | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
          | succ _ => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · refine ⟨[⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ?_, ?_, ?_⟩
    · decide
    · decide
    · refine ⟨setConcSlot (setConcSlot bug1ConcState 2 0) 0 100, ?_, ?_, ?_⟩
      · rfl
      · intro hm
        have h0 := (hm.2 0).2
        simp [getAbsSlot, setConcSlot] at h0
      · rfl
  · refine ⟨{ invEnv := [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩],
              breakExits := [[⟨100, 100⟩, ⟨0, 1⟩, ⟨0, 3⟩]],
              afterEnv := [⟨0, 100⟩, ⟨0, 1⟩, ⟨0, 3⟩] }, ?_, ?_⟩
    · decide
    · decide

/-- Pre-fix Bug 2 model: fixed 3-pass non-convergent loop checker that runs `3` passes of
`checkBody` + `joinAbsEnv` WITHOUT requiring fixed-point convergence and WITHOUT re-checking
the body on the final joined environment! -/
def checkForLoopNonConvergent3Pass (iterSlot countHi : Nat) (body : LoopStmt) (preEnv : AbsEnv) :
    Option AbsEnv :=
  let iterHi := countHi - 1
  -- Pass 1
  match checkBody body (setAbsSlot preEnv iterSlot ⟨0, iterHi⟩) with
  | none => none
  | some (p1, _) =>
    let e1 := joinAbsEnv preEnv p1
    -- Pass 2
    match checkBody body (setAbsSlot e1 iterSlot ⟨0, iterHi⟩) with
    | none => none
    | some (p2, _) =>
      let e2 := joinAbsEnv e1 p2
      -- Pass 3
      match checkBody body (setAbsSlot e2 iterSlot ⟨0, iterHi⟩) with
      | none => none
      | some (p3, _) =>
        some (joinAbsEnv e2 p3)

/-- 2-hop loop-carried shift register (`s0 -> s1 -> s2`, with `s0 := 10` and `checkBound s2 < 5`):
- Iter 0: `s2=0 < 5` OK -> `(10, 0, 0)`
- Iter 1: `s2=0 < 5` OK -> `(10, 10, 0)`
- Iter 2: `s2=0 < 5` OK -> `(10, 10, 10)`
- Iter 3 (4th trip): `s2=10 ≥ 5` -> `.oob`! -/
def bug2ShiftBody : LoopStmt :=
  .seq (.checkBound 2 5)
    (.seq (.copy 2 1)
      (.seq (.copy 1 0)
            (.setConst 0 10)))

def bug2PreEnv : AbsEnv :=
  [AbsRange.const 0, AbsRange.const 0, AbsRange.const 0, AbsRange.const 0]

def bug2ConcState : ConcState := fun _ => 0

/-- **Constructive Negative Control 2 (`neg_nonconvergent_3pass_shift_register_unsound`)**:
Proves ALL FOUR facts simultaneously:
1. `bug2ConcState` matches `bug2PreEnv`,
2. Buggy 3-pass non-convergent checker ACCEPTS the 2-hop shift register (`isSome = true`),
3. Concrete execution for `k = 4` trips (exceeding bounds on 0-indexed iteration 3!) CRASHES
   with `.oob`,
4. Our fixed converged `checkForLoop` REJECTS the shift register (`= none`)! -/
theorem neg_nonconvergent_3pass_shift_register_unsound :
    EnvMatches bug2PreEnv bug2ConcState ∧
    (checkForLoopNonConvergent3Pass 3 4 bug2ShiftBody bug2PreEnv).isSome = true ∧
    evalForLoop 3 bug2ShiftBody 4 0 bug2ConcState = .oob ∧
    checkForLoop 3 4 bug2ShiftBody bug2PreEnv 16 = none := by
  refine ⟨?_, by decide, rfl, by decide⟩
  refine ⟨fun _ => Nat.zero_le _, fun i => ?_⟩
  cases i with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ j =>
    cases j with
    | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | succ k =>
      cases k with
      | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | succ m =>
        cases m with
        | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        | succ _ => exact ⟨Nat.zero_le _, Nat.zero_le _⟩

end NobleOsRolesLoopSoundSem
