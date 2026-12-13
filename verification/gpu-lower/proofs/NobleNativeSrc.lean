import NobleNativeRefineWalk

/-!
Kernel-independent tools for source-level proofs about `evalG`: statement
lists run one statement at a time (`run_src`), `pair` flattening, loop
rules over an iteration invariant (with or without breaks), slots a body
never writes, and the 0/1 flags comparisons produce. A kernel's source proof
adds only its own invariants and the facts its call contract gives about
memory.
-/
set_option autoImplicit false
namespace NobleNative.Refine
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleNative
open NobleBoundedBreakSem (SWBreakStmt LoopCtrl)
open X86_64CallLinkSem (readLoadWidth LoadWidth evalScalarBinOp)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth MemRegionClass)

/-! ### Statement lists, one statement at a time -/

section
variable {A : NobleNative.Call} {rest : List SWBreakStmt} {env : SEnv} {w : World} {g : Gh}

theorem el_nop : evalListG A (.nop :: rest) env w g = evalListG A rest env w g := rfl

theorem el_set (d : Nat) (v : W) :
    evalListG A (.setConst d v :: rest) env w g =
      evalListG A rest (X86_64CallLinkSem.updateSlot env d v) w g := rfl

theorem el_copy (d s : Nat) :
    evalListG A (.copy d s :: rest) env w g =
      evalListG A rest (X86_64CallLinkSem.updateSlot env d (env s)) w g := rfl

theorem el_bin (op : X86_64CallLinkSem.ScalarBinOp) (d x y : Nat) :
    evalListG A (.binOp op d x y :: rest) env w g =
      evalListG A rest (X86_64CallLinkSem.updateSlot env d (evalScalarBinOp op (env x) (env y))) w g :=
  rfl

theorem el_load (rc : MemRegionClass) (lw : LoadWidth) (d b i : Nat) :
    evalListG A (.load rc lw d b i :: rest) env w g =
      evalListG A rest (X86_64CallLinkSem.updateSlot env d (readLoadWidth w.mem (env b + env i) lw)) w
        (g.load A rc (env b + env i) lw.byteWidth) := rfl

theorem el_store (rc : MemRegionClass) (sw : StoreWidth) (b i v : Nat) :
    evalListG A (.store rc sw b i v :: rest) env w g =
      evalListG A rest env {mem := writeStoreWidth w.mem (env b + env i) sw (env v)}
        (g.store A rc (env b + env i) sw.byteWidth) := rfl

theorem el_if (c : Nat) (t e : SWBreakStmt) :
    evalListG A (.ifNz c t e :: rest) env w g =
      if env c != 0#64 then evalListG A (t :: rest) env w g else evalListG A (e :: rest) env w g := by
  by_cases h : (env c != 0#64) = true
  · simp only [h, ↓reduceIte]
    exact evalListG_congr rest (by simp only [evalG, h, ↓reduceIte])
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact evalListG_congr rest (by simp only [evalG, h, Bool.false_eq_true, ↓reduceIte])

theorem el_brk (c : Nat) :
    evalListG A (.breakIf c :: rest) env w g =
      if env c != 0#64 then (env, w, .brk, g) else evalListG A rest env w g := by
  by_cases h : (env c != 0#64) = true
  · simp only [h, ↓reduceIte]
    exact evalListG_cons_brk (by simp only [evalG, h, ↓reduceIte])
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact evalListG_cons_cont (by simp only [evalG, h, Bool.false_eq_true, ↓reduceIte])

/-- The result of a loop from its first iteration. -/
abbrev loopRes (A : NobleNative.Call) (cnt it : Nat) (body : SWBreakStmt) (env : SEnv) (w : World) (g : Gh) :
    SEnv × World × Gh :=
  iterG (stepG (evalG A body) it) 0 (env cnt).toNat (X86_64CallLinkSem.updateSlot env it 0#64) w g

theorem el_loop (cnt it : Nat) (body : SWBreakStmt) :
    evalListG A (.forLoop cnt it body :: rest) env w g =
      evalListG A rest (loopRes A cnt it body env w g).1 (loopRes A cnt it body env w g).2.1
        (loopRes A cnt it body env w g).2.2 := rfl

theorem el_nil : evalListG A [] env w g = (env, w, .cont, g) := rfl

end

/-- A statement as the list of its `pair` leaves. -/
def flatS : SWBreakStmt → List SWBreakStmt
  | .pair x y => flatS x ++ flatS y
  | .nop => [.nop]
  | .setConst d v => [.setConst d v]
  | .copy d s => [.copy d s]
  | .binOp op d x y => [.binOp op d x y]
  | .load rc lw d b i => [.load rc lw d b i]
  | .loadBE rc lw d b i => [.loadBE rc lw d b i]
  | .store rc sw b i v => [.store rc sw b i v]
  | .storeBE rc sw b i v => [.storeBE rc sw b i v]
  | .call d c h args => [.call d c h args]
  | .callSW d c h args => [.callSW d c h args]
  | .ifNz c t e => [.ifNz c t e]
  | .forLoop c i b => [.forLoop c i b]
  | .breakIf c => [.breakIf c]

theorem evalListG_append_congr {A : NobleNative.Call} {r1 r2 : List SWBreakStmt}
    (h : ∀ env w g, evalListG A r1 env w g = evalListG A r2 env w g) :
    ∀ (l : List SWBreakStmt) env w g, evalListG A (l ++ r1) env w g = evalListG A (l ++ r2) env w g
  | [], env, w, g => h env w g
  | s :: l, env, w, g => by
    simp only [List.cons_append, evalListG]
    split
    · rfl
    · exact evalListG_append_congr h l _ _ _

theorem evalListG_flat {A : NobleNative.Call} : ∀ (s : SWBreakStmt) (rest : List SWBreakStmt) env w g,
    evalListG A (s :: rest) env w g = evalListG A (flatS s ++ rest) env w g
  | .pair x y, rest, env, w, g => by
    rw [evalListG_pair, evalListG_flat x (y :: rest), flatS, List.append_assoc]
    exact evalListG_append_congr (fun e w' g' => evalListG_flat y rest e w' g') _ _ _ _
  | .nop, _, _, _, _ | .setConst _ _, _, _, _, _ | .copy _ _, _, _, _, _ | .binOp _ _ _ _, _, _, _, _
  | .load _ _ _ _ _, _, _, _, _ | .loadBE _ _ _ _ _, _, _, _, _ | .store _ _ _ _ _, _, _, _, _
  | .storeBE _ _ _ _ _, _, _, _, _ | .call _ _ _ _, _, _, _, _ | .callSW _ _ _ _, _, _, _, _
  | .ifNz _ _ _, _, _, _, _ | .forLoop _ _ _, _, _, _, _ | .breakIf _, _, _, _, _ => rfl

/-- A `pair` at the head of a statement list becomes its leaves in order. Flattening the
whole tree in one rewrite keeps the proof shallow: `nanoda_bin` overflows its stack on proofs
that unfold nested pairs one level per rewrite between definitional steps. -/
theorem el_pair {A : NobleNative.Call} (x y : SWBreakStmt) (rest : List SWBreakStmt) {env : SEnv} {w : World}
    {g : Gh} :
    evalListG A (.pair x y :: rest) env w g = evalListG A (flatS x ++ flatS y ++ rest) env w g := by
  rw [evalListG_flat, flatS]

/-! ### Loops -/

/-- A loop whose body never breaks: an invariant over the iteration count. -/
theorem iter_inv {step : BitVec 64 → SEnv → World → Gh → SEnv × World × LoopCtrl × Gh} {N : Nat}
    (Inv : Nat → SEnv → World → Gh → Prop)
    (hstep : ∀ k env w g, k < N → Inv k env w g →
      (step (BitVec.ofNat 64 k) env w g).2.2.1 = .cont ∧
        Inv (k+1) (step (BitVec.ofNat 64 k) env w g).1 (step (BitVec.ofNat 64 k) env w g).2.1
          (step (BitVec.ofNat 64 k) env w g).2.2.2) :
    ∀ (r k : Nat) (env : SEnv) (w : World) (g : Gh), N - k = r → k ≤ N → Inv k env w g →
      Inv N (iterG step k r env w g).1 (iterG step k r env w g).2.1 (iterG step k r env w g).2.2
  | 0, k, env, w, g, hr, hk, h => by
    have : k = N := by omega
    subst this
    exact h
  | r+1, k, env, w, g, hr, hk, h => by
    obtain ⟨hc, h1⟩ := hstep k env w g (by omega) h
    simp only [iterG]
    rcases hs : step (BitVec.ofNat 64 k) env w g with ⟨e1, w1, c1, g1⟩
    rw [hs] at hc h1
    simp only at hc
    subst hc
    exact iter_inv Inv hstep r (k+1) e1 w1 g1 (by omega) (by omega) h1

/-- A loop whose body may break: an invariant, and what holds after a break. -/
theorem iter_brk {step : BitVec 64 → SEnv → World → Gh → SEnv × World × LoopCtrl × Gh} {N : Nat}
    (Inv : Nat → SEnv → World → Gh → Prop) (Out : SEnv → World → Gh → Prop)
    (hstep : ∀ k env w g, k < N → Inv k env w g →
      ((step (BitVec.ofNat 64 k) env w g).2.2.1 = .cont ∧
        Inv (k+1) (step (BitVec.ofNat 64 k) env w g).1 (step (BitVec.ofNat 64 k) env w g).2.1
          (step (BitVec.ofNat 64 k) env w g).2.2.2) ∨
      ((step (BitVec.ofNat 64 k) env w g).2.2.1 = .brk ∧
        Out (step (BitVec.ofNat 64 k) env w g).1 (step (BitVec.ofNat 64 k) env w g).2.1
          (step (BitVec.ofNat 64 k) env w g).2.2.2))
    (hdone : ∀ env w g, Inv N env w g → Out env w g) :
    ∀ (r k : Nat) (env : SEnv) (w : World) (g : Gh), N - k = r → k ≤ N → Inv k env w g →
      Out (iterG step k r env w g).1 (iterG step k r env w g).2.1 (iterG step k r env w g).2.2
  | 0, k, env, w, g, hr, hk, h => by
    have : k = N := by omega
    subst this
    exact hdone env w g h
  | r+1, k, env, w, g, hr, hk, h => by
    simp only [iterG]
    rcases hs : step (BitVec.ofNat 64 k) env w g with ⟨e1, w1, c1, g1⟩
    have hst := hstep k env w g (by omega) h
    rw [hs] at hst
    simp only at hst
    cases c1 with
    | brk =>
      rcases hst with ⟨hc, _⟩ | ⟨_, ho⟩
      · cases hc
      · exact ho
    | cont =>
      rcases hst with ⟨_, h1⟩ | ⟨hc, _⟩
      · exact iter_brk Inv Out hstep hdone r (k+1) e1 w1 g1 (by omega) (by omega) h1
      · cases hc

theorem upd_apply (env : SEnv) (k : Nat) (v : W) (j : Nat) :
    X86_64CallLinkSem.updateSlot env k v j = if j == k then v else env j := rfl

/-- Statement-list evaluation, one statement at a time. -/
syntax "run_src" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| run_src $[$loc]?) => `(tactic| simp only [el_pair, flatS, List.cons_append,
      List.nil_append, List.append_nil, el_nop, el_set, el_copy, el_bin, el_load, el_store, el_if, el_brk,
      el_nil] $[$loc]?)

theorem el_then {A : NobleNative.Call} {s : SWBreakStmt} {rest : List SWBreakStmt} {env : SEnv} {mw : World}
    {g : Gh} (Out : SEnv → World → Gh → Prop) (P : SEnv × World × LoopCtrl × Gh → Prop)
    (hs : (evalG A s env mw g).2.2.1 = .cont ∧
      Out (evalG A s env mw g).1 (evalG A s env mw g).2.1 (evalG A s env mw g).2.2.2)
    (hP : ∀ e' w' g', Out e' w' g' → P (evalListG A rest e' w' g')) :
    P (evalListG A (s :: rest) env mw g) := by
  have e : evalListG A (s :: rest) env mw g = evalListG A rest (evalG A s env mw g).1
      (evalG A s env mw g).2.1 (evalG A s env mw g).2.2.2 := by
    simp only [evalListG, hs.1]
  rw [e]
  exact hP _ _ _ hs.2

/-! ### Loops from their first iteration -/

theorem loop_inv {A : NobleNative.Call} {cnt it : Nat} {body : SWBreakStmt} {env : SEnv} {mw : World}
    {g : Gh} (Inv : Nat → SEnv → World → Gh → Prop) {N : Nat} (hN : (env cnt).toNat = N)
    (hstep : ∀ k e m g0, k < N → Inv k e m g0 →
      (stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).2.2.1 = .cont ∧
        Inv (k+1) (stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).1
          (stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).2.1
          (stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).2.2.2)
    (h0 : Inv 0 (X86_64CallLinkSem.updateSlot env it 0#64) mw g) :
    Inv N (loopRes A cnt it body env mw g).1 (loopRes A cnt it body env mw g).2.1
      (loopRes A cnt it body env mw g).2.2 := by
  have := iter_inv (step := stepG (evalG A body) it) (N := N) Inv hstep (N - 0) 0 _ mw g rfl
    (Nat.zero_le _) h0
  unfold loopRes
  rw [hN]
  exact this

theorem loop_brk {A : NobleNative.Call} {cnt it : Nat} {body : SWBreakStmt} {env : SEnv} {mw : World}
    {g : Gh} (Inv : Nat → SEnv → World → Gh → Prop) (Out : SEnv → World → Gh → Prop) {N : Nat}
    (hN : (env cnt).toNat = N)
    (hstep : ∀ k e m g0, k < N → Inv k e m g0 →
      ((stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).2.2.1 = .cont ∧
        Inv (k+1) (stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).1
          (stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).2.1
          (stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).2.2.2) ∨
      ((stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).2.2.1 = .brk ∧
        Out (stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).1
          (stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).2.1
          (stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).2.2.2))
    (hdone : ∀ e m g0, Inv N e m g0 → Out e m g0)
    (h0 : Inv 0 (X86_64CallLinkSem.updateSlot env it 0#64) mw g) :
    Out (loopRes A cnt it body env mw g).1 (loopRes A cnt it body env mw g).2.1
      (loopRes A cnt it body env mw g).2.2 := by
  have := iter_brk (step := stepG (evalG A body) it) (N := N) Inv Out hstep hdone (N - 0) 0 _ mw g
    rfl (Nat.zero_le _) h0
  unfold loopRes
  rw [hN]
  exact this

/-- One loop step after a body that runs to its end. -/
theorem stepG_cont {ev : SEnv → World → Gh → SEnv × World × LoopCtrl × Gh} {it : Nat} {i : W}
    {env : SEnv} {mw : World} {g : Gh} {e1 : SEnv} {w1 : World} {g1 : Gh}
    (h : ev env mw g = (e1, w1, .cont, g1)) :
    stepG ev it i env mw g = (X86_64CallLinkSem.updateSlot e1 it (i + 1#64), w1, .cont, g1) := by
  simp only [stepG, h]

/-- Slots a body never writes keep their values. -/
theorem keeps {A : NobleNative.Call} {body : SWBreakStmt} (ks : List Nat)
    (h : ks.all (fun k => NobleBoundedBreakSem.swBreakSlotNotWritten k body) = true) (env : SEnv)
    (mw : World) (g : Gh) : ∀ k ∈ ks, (evalG A body env mw g).1 k = env k := by
  intro k hk
  exact body_keeps (List.all_eq_true.mp h k hk) env mw g

/-- Slots a body never writes keep their values through a loop step. -/
theorem keeps_upd {A : NobleNative.Call} {body : SWBreakStmt} (ks : List Nat)
    (h : ks.all (fun k => NobleBoundedBreakSem.swBreakSlotNotWritten k body) = true) {it : Nat}
    (hit : it ∉ ks) (v : W) (env : SEnv) (mw : World) (g : Gh) :
    ∀ k ∈ ks, X86_64CallLinkSem.updateSlot (evalG A body env mw g).1 it v k = env k := by
  intro k hk
  have hne : (k == it) = false := beq_eq_false_iff_ne.mpr fun e => hit (e ▸ hk)
  rw [upd_apply, hne]
  exact keeps ks h env mw g k hk

theorem stepG_cont_eq {ev : SEnv → World → Gh → SEnv × World × LoopCtrl × Gh} {it : Nat} {i : W}
    {env : SEnv} {mw : World} {g : Gh} (h : (ev env mw g).2.2.1 = .cont) :
    stepG ev it i env mw g = (X86_64CallLinkSem.updateSlot (ev env mw g).1 it (i + 1#64), (ev env mw g).2.1,
      .cont, (ev env mw g).2.2.2) := by
  rcases he : ev env mw g with ⟨e1, w1, c1, g1⟩
  rw [he] at h
  simp only at h
  subst h
  simp only [stepG, he]

/-- A loop in a statement list, by an invariant over its iteration count. -/
theorem el_loop_inv {A : NobleNative.Call} {cnt it : Nat} {body : SWBreakStmt} {rest : List SWBreakStmt}
    {env : SEnv} {mw : World} {g : Gh} (Inv : Nat → SEnv → World → Gh → Prop) {N : Nat}
    (hN : (env cnt).toNat = N)
    (hstep : ∀ k e m g0, k < N → Inv k e m g0 →
      (stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).2.2.1 = .cont ∧
        Inv (k+1) (stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).1
          (stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).2.1
          (stepG (evalG A body) it (BitVec.ofNat 64 k) e m g0).2.2.2)
    (h0 : Inv 0 (X86_64CallLinkSem.updateSlot env it 0#64) mw g)
    (P : SEnv × World × LoopCtrl × Gh → Prop)
    (hP : ∀ e m g0, Inv N e m g0 → P (evalListG A rest e m g0)) :
    P (evalListG A (.forLoop cnt it body :: rest) env mw g) := by
  rw [el_loop]
  exact hP _ _ _ (loop_inv Inv hN hstep h0)

/-- A loop in a statement list, by what holds when it ends or breaks. -/
theorem el_loop_out {A : NobleNative.Call} {cnt it : Nat} {body : SWBreakStmt} {rest : List SWBreakStmt}
    {env : SEnv} {mw : World} {g : Gh} (Out : SEnv → World → Gh → Prop)
    (hl : Out (loopRes A cnt it body env mw g).1 (loopRes A cnt it body env mw g).2.1
      (loopRes A cnt it body env mw g).2.2)
    (P : SEnv × World × LoopCtrl × Gh → Prop)
    (hP : ∀ e m g0, Out e m g0 → P (evalListG A rest e m g0)) :
    P (evalListG A (.forLoop cnt it body :: rest) env mw g) := by
  rw [el_loop]
  exact hP _ _ _ hl

/-! ### Bodies that may break -/

/-- `Q` holds of a statement's resulting slots and ghost, whether it breaks or not. -/
def Ends (Q : SEnv → Gh → Prop) (r : SEnv × World × LoopCtrl × Gh) : Prop := Q r.1 r.2.2.2

/-- Both arms of a branch the statement list took. -/
theorem ends_ite (P : SEnv × World × LoopCtrl × Gh → Prop) {c : Bool}
    {x y : SEnv × World × LoopCtrl × Gh} (hx : c = true → P x) (hy : c = false → P y) :
    P (if c = true then x else y) := by
  cases c
  · exact hy rfl
  · exact hx rfl

/-- A loop step from what its body keeps: the step breaks, or continues with the counter advanced. -/
theorem step_of_body {ev : SEnv → World → Gh → SEnv × World × LoopCtrl × Gh} {it : Nat} {i : W}
    {env : SEnv} {mw : World} {g : Gh} (Q : SEnv → Gh → Prop)
    (hQ : ∀ e g0 v, Q e g0 → Q (X86_64CallLinkSem.updateSlot e it v) g0)
    (h : Ends Q (ev env mw g)) :
    ((stepG ev it i env mw g).2.2.1 = .cont ∧
        Q (stepG ev it i env mw g).1 (stepG ev it i env mw g).2.2.2 ∧
        (stepG ev it i env mw g).1 it = i + 1#64) ∨
      ((stepG ev it i env mw g).2.2.1 = .brk ∧
        Q (stepG ev it i env mw g).1 (stepG ev it i env mw g).2.2.2) := by
  rcases hb : ev env mw g with ⟨e1, w1, c1, g1⟩
  rw [Ends, hb] at h
  cases c1
  · left
    simp only [stepG, hb]
    exact ⟨trivial, hQ _ _ _ h, by simp only [upd_apply, beq_self_eq_true, ↓reduceIte]⟩
  · right
    simp only [stepG, hb]
    exact ⟨trivial, h⟩

/-! ### Comparison flags -/

theorem one_ne : ((1#64 : W) != 0#64) = true := rfl
theorem zero_ne : ((0#64 : W) != 0#64) = false := rfl

theorem flag_ne (c : Bool) : (((if c = true then 1#64 else 0#64) : W) != 0#64) = c := by
  cases c <;> rfl

theorem flag_or (a b : Bool) :
    ((if a = true then 1#64 else 0#64) ||| (if b = true then 1#64 else 0#64) : W) =
      if (a || b) = true then 1#64 else 0#64 := by
  cases a <;> cases b <;> rfl

theorem flag_and (a b : Bool) :
    ((if a = true then 1#64 else 0#64) &&& (if b = true then 1#64 else 0#64) : W) =
      if (a && b) = true then 1#64 else 0#64 := by
  cases a <;> cases b <;> rfl

theorem ult_w {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) : BitVec.ult (w a) (w b) = decide (a < b) := by
  simp only [BitVec.ult, w_toNat _ ha, w_toNat _ hb]

end NobleNative.Refine
