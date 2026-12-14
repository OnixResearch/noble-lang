import NobleNativeRefine

/-!
Soundness of `NobleNativeRefine.validate`, proved once for every image.
-/
set_option autoImplicit false
namespace NobleNative.Refine
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleNative NobleNative.Sym
open X86_64CallLinkSem (ScalarBinOp evalScalarBinOp)

/-! ### Comparisons -/

/-- `setcc` then `movzx`: the condition as 0 or 1. -/
def cmpVal (cc : CondCode) (a b : W) : W := BitVec.ofNat 64 (evalCond cc (flagsOfSub a b)).toNat

theorem setcc_low (x : W) (b : Bool) :
    ((x &&& 0xffffffffffffff00#64) ||| BitVec.ofNat 64 b.toNat) &&& 255#64 = BitVec.ofNat 64 b.toNat := by
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc]
  cases b <;> simp

theorem low8_setsub_eval (c : Ctx) (cc : CondCode) (x y d : E) :
    (E.low8 (.setsub cc x y d)).eval c = cmpVal cc (x.eval c) (y.eval c) :=
  setcc_low _ _

theorem low8_settest_eval (c : Ctx) (cc : CondCode) (x d : E) :
    (E.low8 (.settest cc x d)).eval c = BitVec.ofNat 64 (evalCond cc (flagsOfTest (x.eval c))).toNat :=
  setcc_low _ _

private theorem msb_iff (x : W) : x.msb = decide (2 ^ 63 ≤ x.toNat) := BitVec.msb_eq_decide x

/-- `evalCond .slt` on `cmp a, b` is signed less-than. -/
theorem slt_flags (a b : W) : evalCond .slt (flagsOfSub a b) = BitVec.slt a b := by
  unfold evalCond flagsOfSub BitVec.slt
  simp only [BitVec.toInt_eq_toNat_cond, msb_iff]
  have ha := a.isLt; have hb := b.isLt
  have hsub : (a - b).toNat = (2 ^ 64 + a.toNat - b.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; omega
  by_cases h1 : 2 ^ 63 ≤ a.toNat <;> by_cases h2 : 2 ^ 63 ≤ b.toNat
  · have hltA : ¬ (2 * a.toNat < 2 ^ 64) := by omega
    have hltB : ¬ (2 * b.toNat < 2 ^ 64) := by omega
    simp only [h1, h2, decide_true, bne_self_eq_false, Bool.false_and, Bool.bne_false,
      hsub, hltA, hltB, ↓reduceIte]
    by_cases hlt : a.toNat < b.toNat
    · have hm : (2 ^ 64 + a.toNat - b.toNat) % 2 ^ 64 = 2 ^ 64 + a.toNat - b.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have hge : 2 ^ 63 ≤ 2 ^ 64 + a.toNat - b.toNat := by omega
      simp [hge, hlt]
    · have hm : (2 ^ 64 + a.toNat - b.toNat) % 2 ^ 64 = a.toNat - b.toNat := by
        have : 2 ^ 64 + a.toNat - b.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm]
      have hge : ¬ (2 ^ 63 ≤ a.toNat - b.toNat) := by omega
      simp [hge]; omega
  · have hltA : ¬ (2 * a.toNat < 2 ^ 64) := by omega
    have hltB : 2 * b.toNat < 2 ^ 64 := by omega
    have hint : decide ((a.toNat : Int) - ((2 ^ 64 : Nat) : Int) < (b.toNat : Int)) = true :=
      decide_eq_true (by omega)
    simp only [h1, h2, decide_true, decide_false, hltA, hltB, ↓reduceIte, hint]
    cases decide (2 ^ 63 ≤ (a - b).toNat) <;> rfl
  · have hltA : 2 * a.toNat < 2 ^ 64 := by omega
    have hltB : ¬ (2 * b.toNat < 2 ^ 64) := by omega
    have hint : decide ((a.toNat : Int) < (b.toNat : Int) - ((2 ^ 64 : Nat) : Int)) = false :=
      decide_eq_false (by omega)
    simp only [h1, h2, decide_true, decide_false, hltA, hltB, ↓reduceIte, hint]
    cases decide (2 ^ 63 ≤ (a - b).toNat) <;> rfl
  · have hltA : 2 * a.toNat < 2 ^ 64 := by omega
    have hltB : 2 * b.toNat < 2 ^ 64 := by omega
    simp only [h1, h2, decide_false, bne_self_eq_false, Bool.false_and, Bool.bne_false,
      hsub, hltA, hltB, ↓reduceIte]
    by_cases hlt : a.toNat < b.toNat
    · have hm : (2 ^ 64 + a.toNat - b.toNat) % 2 ^ 64 = 2 ^ 64 + a.toNat - b.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have hge : 2 ^ 63 ≤ 2 ^ 64 + a.toNat - b.toNat := by omega
      simp [hge, hlt]
    · have hm : (2 ^ 64 + a.toNat - b.toNat) % 2 ^ 64 = a.toNat - b.toNat := by
        have : 2 ^ 64 + a.toNat - b.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm]
      have hge : ¬ (2 ^ 63 ≤ a.toNat - b.toNat) := by omega
      simp [hge]; omega

theorem eq_flags (a b : W) : evalCond .eq (flagsOfSub a b) = (a == b) := rfl

theorem ult_flags (a b : W) : evalCond .ult (flagsOfSub a b) = BitVec.ult a b := by
  simp [evalCond, flagsOfSub, BitVec.ult]

theorem ule_flags (a b : W) : evalCond .ule (flagsOfSub a b) = BitVec.ule a b := by
  simp only [evalCond, flagsOfSub, BitVec.ule]
  rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, decide_eq_true_eq,
    ← BitVec.toNat_inj]
  omega

theorem sle_flags (a b : W) : evalCond .sle (flagsOfSub a b) = BitVec.sle a b := by
  have hs := slt_flags a b
  simp only [evalCond] at hs ⊢
  rw [hs]
  simp only [flagsOfSub, BitVec.sle, BitVec.slt]
  rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, decide_eq_true_eq,
    ← BitVec.toInt_inj]
  omega

/-- Every condition and its negation. -/
theorem negCC_eval (cc : CondCode) (f : X86Flags) : evalCond (negCC cc) f = !evalCond cc f := by
  cases cc <;> simp only [negCC, evalCond] <;> cases f.zf <;> cases f.cf <;> cases f.sf <;>
    cases f.of_ <;> rfl

/-- `>` and `≥` are `<` and `≤` with the operands swapped. -/
theorem ugt_swap (a b : W) : evalCond .ugt (flagsOfSub a b) = evalCond .ult (flagsOfSub b a) := by
  simp only [evalCond, flagsOfSub]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not,
    beq_eq_false_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj]
  omega

theorem uge_swap (a b : W) : evalCond .uge (flagsOfSub a b) = evalCond .ule (flagsOfSub b a) := by
  rw [ule_flags]
  simp only [evalCond, flagsOfSub, BitVec.ule]
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem sgt_swap (a b : W) : evalCond .sgt (flagsOfSub a b) = evalCond .slt (flagsOfSub b a) := by
  have h1 : evalCond .sgt (flagsOfSub a b) = !evalCond .sle (flagsOfSub a b) := by
    have := negCC_eval .sle (flagsOfSub a b); simpa [negCC] using this
  rw [h1, sle_flags, slt_flags]
  simp only [BitVec.sle, BitVec.slt]
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem sge_swap (a b : W) : evalCond .sge (flagsOfSub a b) = evalCond .sle (flagsOfSub b a) := by
  have h1 : evalCond .sge (flagsOfSub a b) = !evalCond .slt (flagsOfSub a b) := by
    have := negCC_eval .slt (flagsOfSub a b); simpa [negCC] using this
  rw [h1, slt_flags, sle_flags]
  simp only [BitVec.sle, BitVec.slt]
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem eq_swap (a b : W) : evalCond .eq (flagsOfSub a b) = evalCond .eq (flagsOfSub b a) := by
  simp only [evalCond, flagsOfSub]
  exact Bool.beq_comm

theorem ne_swap (a b : W) : evalCond .ne (flagsOfSub a b) = evalCond .ne (flagsOfSub b a) := by
  simp only [evalCond, flagsOfSub]
  rw [Bool.beq_comm]

/-! ### The normal form keeps values -/

theorem ordered_cases (x y : E) : ordered x y = (x, y) ∨ ordered x y = (y, x) := by
  unfold ordered; split <;> simp

theorem ordered_alu (c : Ctx) {op : AluOp} (hc : commAlu op = true) (x y : E) :
    evalAluOp op ((ordered x y).1.eval c) ((ordered x y).2.eval c) = evalAluOp op (x.eval c) (y.eval c) := by
  rcases ordered_cases x y with e | e <;> rw [e]
  cases op
  · exact BitVec.add_comm _ _
  · cases hc
  · exact BitVec.and_comm _ _
  · exact BitVec.or_comm _ _
  · exact BitVec.xor_comm _ _

/-- The value of a list of summands. -/
def sumE (c : Ctx) : List E → W
  | [] => 0
  | e :: es => e.eval c + sumE c es

theorem sumE_append (c : Ctx) : ∀ (a b : List E), sumE c (a ++ b) = sumE c a + sumE c b
  | [], b => by simp [sumE]
  | e :: es, b => by
    simp only [List.cons_append, sumE, sumE_append c es b]
    ac_rfl

theorem summands_eval (c : Ctx) : ∀ e : E, sumE c (summands e).1 + (summands e).2 = e.eval c
  | .alu op x y => by
    cases op
    · simp only [summands, sumE_append, E.eval, evalAluOp, ← summands_eval c x, ← summands_eval c y]
      ac_rfl
    all_goals simp [summands, sumE]
  | .lit v => by simp [summands, sumE, E.eval]
  | .reg _ | .slot _ | .val _ | .mul _ _ | .shift _ _ _ | .shiftv _ _ _ | .setsub _ _ _ _
  | .settest _ _ _ | .low8 _ | .zext32 _ => by simp [summands, sumE]

theorem sumE_insert (c : Ctx) (e : E) : ∀ l : List E, sumE c (insertKey e l) = e.eval c + sumE c l
  | [] => rfl
  | f :: fs => by
    simp only [insertKey]
    split
    · simp only [sumE, sumE_insert c e fs]
      ac_rfl
    · rfl

theorem sumE_sort (c : Ctx) : ∀ l : List E, sumE c (sortKeys l) = sumE c l
  | [] => rfl
  | e :: es => by
    have ih := sumE_sort c es
    simp only [sortKeys, List.foldr_cons] at ih ⊢
    rw [sumE_insert, ih]
    rfl

theorem foldl_add_eval (c : Ctx) : ∀ (ts : List E) (t : E),
    (ts.foldl (fun acc u => E.alu .add acc u) t).eval c = t.eval c + sumE c ts
  | [], t => by simp [sumE]
  | u :: us, t => by
    simp only [List.foldl_cons]
    rw [foldl_add_eval c us]
    simp only [E.eval, evalAluOp, sumE]
    ac_rfl

theorem sumOf_eval (c : Ctx) : ∀ (l : List E) (k : W), (sumOf l k).eval c = sumE c l + k
  | [], k => by simp [sumOf, sumE, E.eval]
  | t :: ts, k => by
    simp only [sumOf]
    split
    · rename_i h0
      rw [beq_iff_eq] at h0; subst h0
      rw [foldl_add_eval]; simp [sumE]
    · simp only [E.eval, evalAluOp, foldl_add_eval, sumE]

theorem mkAlu_eval (c : Ctx) (op : AluOp) (x y : E) :
    (mkAlu op x y).eval c = evalAluOp op (x.eval c) (y.eval c) := by
  unfold mkAlu
  split
  · rw [sumOf_eval, sumE_sort, sumE_append, ← summands_eval c x, ← summands_eval c y]
    simp only [evalAluOp]
    ac_rfl
  · split
    · rename_i hc; exact ordered_alu c hc x y
    · rfl

theorem mkMul_eval (c : Ctx) (x y : E) : (mkMul x y).eval c = x.eval c * y.eval c := by
  unfold mkMul
  rcases ordered_cases x y with e | e <;> rw [e]
  · rfl
  · exact BitVec.mul_comm _ _

theorem mkShiftv_eval (c : Ctx) (op : ShiftOp) (x y : E) :
    (mkShiftv op x y).eval c = evalShiftOp op (x.eval c) (y.eval c).toNat := by
  unfold mkShiftv
  split
  · cases op <;> simp [E.eval, evalShiftOp]
  · rfl

theorem mkCmp_eval (c : Ctx) (cc : CondCode) (x y : E) :
    (mkCmp cc x y).eval c = cmpVal cc (x.eval c) (y.eval c) := by
  unfold mkCmp
  split
  · rw [low8_setsub_eval, cmpVal, cmpVal, ugt_swap]
  · rw [low8_setsub_eval, cmpVal, cmpVal, uge_swap]
  · rw [low8_setsub_eval, cmpVal, cmpVal, sgt_swap]
  · rw [low8_setsub_eval, cmpVal, cmpVal, sge_swap]
  · rcases ordered_cases x y with e | e <;> rw [e] <;> simp only [low8_setsub_eval, cmpVal]
    rw [eq_swap]
  · rcases ordered_cases x y with e | e <;> rw [e] <;> simp only [low8_setsub_eval, cmpVal]
    rw [ne_swap]
  · exact low8_setsub_eval _ _ _ _ _

theorem mkLow8_eval (c : Ctx) (x : E) : (mkLow8 x).eval c = (E.low8 x).eval c := by
  unfold mkLow8
  split
  · rw [mkCmp_eval, low8_setsub_eval]
  · rw [mkCmp_eval, low8_settest_eval, cmpVal]; rfl
  · rw [mkCmp_eval, low8_settest_eval, cmpVal]; rfl
  · rfl

theorem norm_eval (c : Ctx) : ∀ e : E, (norm e).eval c = e.eval c
  | .alu op x y => by rw [norm, mkAlu_eval, norm_eval c x, norm_eval c y]; rfl
  | .mul x y => by rw [norm, mkMul_eval, norm_eval c x, norm_eval c y]; rfl
  | .shift op x n => by
    show evalShiftOp op ((norm x).eval c) (n % 64) = evalShiftOp op (x.eval c) n
    rw [norm_eval c x]; cases op <;> simp [evalShiftOp]
  | .shiftv op x y => by rw [norm, mkShiftv_eval, norm_eval c x, norm_eval c y]; rfl
  | .setsub cc x y d => by
    show (E.setsub cc (norm x) (norm y) (norm d)).eval c = _
    simp only [E.eval, norm_eval c x, norm_eval c y, norm_eval c d]
  | .settest cc x d => by
    show (E.settest cc (norm x) (norm d)).eval c = _
    simp only [E.eval, norm_eval c x, norm_eval c d]
  | .low8 x => by
    rw [norm, mkLow8_eval]; simp only [E.eval, norm_eval c x]
  | .zext32 x => by
    show (E.zext32 (norm x)).eval c = _
    simp only [E.eval, norm_eval c x]
  | .reg _ => rfl
  | .slot _ => rfl
  | .val _ => rfl
  | .lit _ => rfl

theorem norm_eq_eval {c : Ctx} {x y : E} (h : norm x = norm y) : x.eval c = y.eval c := by
  rw [← norm_eval c x, h, norm_eval]

/-! ### Source operations -/

theorem srcOp_eval (c : Ctx) (op : ScalarBinOp) (x y : E) :
    (srcOp op x y).eval c = evalScalarBinOp op (x.eval c) (y.eval c) := by
  cases op
  case add | sub | band | bor | bxor | mul | shl | shr => rfl
  all_goals
    rw [srcOp, low8_setsub_eval, cmpVal]
    simp only [evalScalarBinOp, ult_flags, ule_flags, slt_flags, sle_flags, eq_flags]
  all_goals first
    | (cases (BitVec.ult (x.eval c) (y.eval c)) <;> rfl)
    | (cases (BitVec.ule (x.eval c) (y.eval c)) <;> rfl)
    | (cases (BitVec.slt (x.eval c) (y.eval c)) <;> rfl)
    | (cases (BitVec.sle (x.eval c) (y.eval c)) <;> rfl)
    | (by_cases h : x.eval c = y.eval c
       · simp [h, evalCond, flagsOfSub, bne]
       · simp [beq_false_of_ne h, evalCond, flagsOfSub, bne])

/-! ### Branch conditions -/

def nzB (v : W) : Bool := v != 0

theorem cmpVal_nz (cc : CondCode) (a b : W) : nzB (cmpVal cc a b) = evalCond cc (flagsOfSub a b) := by
  unfold nzB cmpVal; cases evalCond cc (flagsOfSub a b) <;> decide

theorem decides_sound {cc : CondCode} {f : F} {e : E} {t : Bool} (h : decides cc f e = some t) (c : Ctx) :
    evalCond cc (f.eval c) = (nzB (e.eval c) == t) := by
  unfold decides at h
  cases f with
  | sub x y =>
    simp only at h
    split at h
    · rename_i h1; cases h
      have hv := norm_eq_eval (c := c) (beq_iff_eq.mp h1)
      rw [low8_setsub_eval] at hv
      show evalCond cc (flagsOfSub (x.eval c) (y.eval c)) = _
      rw [← hv, cmpVal_nz]; simp
    · split at h
      · rename_i _ h2; cases h
        have hv := norm_eq_eval (c := c) (beq_iff_eq.mp h2)
        rw [low8_setsub_eval] at hv
        show evalCond cc (flagsOfSub (x.eval c) (y.eval c)) = _
        rw [← hv, cmpVal_nz, negCC_eval]; simp
      · split at h
        · rename_i _ _ h3
          rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h3
          have hy : y.eval c = 0 := by rw [← norm_eval c y, h3.1]; rfl
          have hx : x.eval c = e.eval c := by rw [← norm_eval c x, h3.2, norm_eval]
          simp only [F.eval, hy, ← hx, nzB]
          split at h
          · rename_i hc; rw [beq_iff_eq] at hc; subst hc; cases h
            by_cases hz : x.eval c = 0 <;> simp [evalCond, flagsOfSub, hz, bne]
          · split at h
            · rename_i _ hc; rw [beq_iff_eq] at hc; subst hc; cases h
              by_cases hz : x.eval c = 0 <;> simp [evalCond, flagsOfSub, hz, bne]
            · cases h
        · cases h
  | test x =>
    simp only at h
    split at h
    · rename_i h1
      have hx : x.eval c = e.eval c := by rw [← norm_eval c x, beq_iff_eq.mp h1, norm_eval]
      simp only [F.eval, ← hx, nzB]
      split at h
      · rename_i hc; rw [beq_iff_eq] at hc; subst hc; cases h
        by_cases hz : x.eval c = 0 <;> simp [evalCond, flagsOfTest, hz, bne]
      · split at h
        · rename_i _ hc; rw [beq_iff_eq] at hc; subst hc; cases h
          by_cases hz : x.eval c = 0 <;> simp [evalCond, flagsOfTest, hz, bne]
        · cases h
    · cases h

theorem oblOK_sound {o : Obl} {e : E} {nz : Bool} (h : oblOK o (e, nz) = true) (c : Ctx)
    (hf : nzB (e.eval c) = nz) : o.Holds c := by
  cases o with
  | cond cc f b =>
    simp only [oblOK] at h
    split at h
    · rename_i t ht
      show evalCond cc (f.eval c) = b
      rw [decides_sound ht c, hf]
      rw [beq_iff_eq] at h; subst h
      cases nz <;> cases t <;> rfl
    · cases h

/-! ### Source semantics with access checks

`evalG` is `evalSWBreakStmt []` (no callees) that also tracks the heap bytes
written so far (by heap offset) and whether every heap access fit the call's
regions: a load of bytes the caller initialized or the run wrote, inside one
region; a store inside one writable region. `evalG_agree` shows the slot and
memory results are those of `evalSWBreakStmt`. -/

open NobleBoundedBreakSem (SWBreakStmt LoopCtrl evalSWBreakStmt evalSWBreakForIterCore)
open X86_64CallLinkSem (readLoadWidth LoadWidth)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth MemRegionClass)

structure Gh where
  init : Nat → Bool
  ok : Bool

/-- The heap offset of the `n` bytes at `addr` (0 when no region holds them). -/
def heapOff (a : Call) (addr : W) (n : Nat) : Nat :=
  match locate a.regions 0 addr.toNat n with
  | some (o, _) => o
  | none => 0

def loadFits (a : Call) (init : Nat → Bool) (addr : W) (n : Nat) : Bool :=
  match locate a.regions 0 addr.toNat n with
  | some (o, _) => (List.range n).all fun k => init (o + k) || (a.heap0[o + k]?.join).isSome
  | none => false

def storeFits (a : Call) (addr : W) (n : Nat) : Bool :=
  match locate a.regions 0 addr.toNat n with
  | some (_, wr) => wr
  | none => false

def Gh.load (a : Call) (g : Gh) (rc : MemRegionClass) (addr : W) (n : Nat) : Gh :=
  {g with ok := g.ok && rc == .ram && loadFits a g.init addr n}

def Gh.store (a : Call) (g : Gh) (rc : MemRegionClass) (addr : W) (n : Nat) : Gh :=
  { init := fun i => g.init i || (heapOff a addr n ≤ i && i < heapOff a addr n + n)
    ok := g.ok && rc == .ram && storeFits a addr n }

def Gh.fail (g : Gh) : Gh := {g with ok := false}

def iterG (step : BitVec 64 → X86_64CallLinkSem.SlotEnv → World → Gh → X86_64CallLinkSem.SlotEnv × World × LoopCtrl × Gh) :
    Nat → Nat → X86_64CallLinkSem.SlotEnv → World → Gh → X86_64CallLinkSem.SlotEnv × World × Gh
  | _, 0, env, w, g => (env, w, g)
  | base, k + 1, env, w, g =>
    let (env1, w1, ctrl, g1) := step (BitVec.ofNat 64 base) env w g
    match ctrl with
    | .brk => (env1, w1, g1)
    | .cont => iterG step (base + 1) k env1 w1 g1

/-- The loop step of `evalG`: the body, then the counter on normal completion. -/
def stepG (ev : X86_64CallLinkSem.SlotEnv → World → Gh → X86_64CallLinkSem.SlotEnv × World × LoopCtrl × Gh)
    (it : Nat) (i : BitVec 64) (e : X86_64CallLinkSem.SlotEnv) (w0 : World) (g0 : Gh) : X86_64CallLinkSem.SlotEnv × World × LoopCtrl × Gh :=
  let (e1, w1, ctrl, g1) := ev e w0 g0
  match ctrl with
  | .brk => (e1, w1, LoopCtrl.brk, g1)
  | .cont => (X86_64CallLinkSem.updateSlot e1 it (i + 1#64), w1, LoopCtrl.cont, g1)

def evalG (a : Call) :
    SWBreakStmt → X86_64CallLinkSem.SlotEnv → World → Gh → X86_64CallLinkSem.SlotEnv × World × LoopCtrl × Gh
  | .nop, env, w, g => (env, w, .cont, g)
  | .setConst dst imm, env, w, g => (X86_64CallLinkSem.updateSlot env dst imm, w, .cont, g)
  | .copy dst src, env, w, g => (X86_64CallLinkSem.updateSlot env dst (env src), w, .cont, g)
  | .binOp op dst lhs rhs, env, w, g =>
    (X86_64CallLinkSem.updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs)), w, .cont, g)
  | .load rc lw dst base idx, env, w, g =>
    (X86_64CallLinkSem.updateSlot env dst (readLoadWidth w.mem (env base + env idx) lw), w, .cont,
      g.load a rc (env base + env idx) lw.byteWidth)
  | .loadBE _ lw dst base idx, env, w, g =>
    (X86_64CallLinkSem.updateSlot env dst (X86_64StoreWorldSem.readLoadWidthBE w.mem (env base + env idx) lw), w, .cont,
      g.fail)
  | .store rc sw base idx val, env, w, g =>
    (env, { mem := writeStoreWidth w.mem (env base + env idx) sw (env val) }, .cont,
      g.store a rc (env base + env idx) sw.byteWidth)
  | .storeBE _ sw base idx val, env, w, g =>
    (env, { mem := X86_64StoreWorldSem.writeStoreWidthBE w.mem (env base + env idx) sw (env val) },
      .cont, g.fail)
  | .call _ _ _ _, env, w, g | .callSW _ _ _ _, env, w, g => (env, w, .cont, g.fail)
  | .ifNz cond t e, env, w, g =>
    if env cond != 0#64 then evalG a t env w g else evalG a e env w g
  | .forLoop countSlot iterSlot body, env, w, g =>
    let res := iterG (stepG (evalG a body) iterSlot) 0 (env countSlot).toNat
      (X86_64CallLinkSem.updateSlot env iterSlot 0#64) w g
    (res.1, res.2.1, .cont, res.2.2)
  | .breakIf condSlot, env, w, g =>
    if env condSlot != 0#64 then (env, w, .brk, g) else (env, w, .cont, g)
  | .pair s1 s2, env, w, g =>
    let (env1, w1, ctrl1, g1) := evalG a s1 env w g
    match ctrl1 with
    | .brk => (env1, w1, .brk, g1)
    | .cont => evalG a s2 env1 w1 g1

/-- The slot, memory and control results of `evalG` are those of the source semantics. -/
theorem evalG_agree (a : Call) :
    ∀ (s : SWBreakStmt) (env : X86_64CallLinkSem.SlotEnv) (w : World) (g : Gh),
      evalSWBreakStmt [] s env w =
        ((evalG a s env w g).1, (evalG a s env w g).2.1, (evalG a s env w g).2.2.1)
  | .nop, _, _, _ => rfl
  | .setConst _ _, _, _, _ => rfl
  | .copy _ _, _, _, _ => rfl
  | .binOp _ _ _ _, _, _, _ => rfl
  | .load _ _ _ _ _, _, _, _ => rfl
  | .loadBE _ _ _ _ _, _, _, _ => rfl
  | .store _ _ _ _ _, _, _, _ => rfl
  | .storeBE _ _ _ _ _, _, _, _ => rfl
  | .call _ _ _ _, _, _, _ => rfl
  | .callSW _ _ _ _, _, _, _ => rfl
  | .ifNz c t e, env, w, g => by
    simp only [evalSWBreakStmt, evalG]
    split
    · exact evalG_agree a t env w g
    · exact evalG_agree a e env w g
  | .forLoop cnt it body, env, w, g => by
    have hit : ∀ (base k : Nat) (e : X86_64CallLinkSem.SlotEnv) (w0 : World) (g0 : Gh),
        evalSWBreakForIterCore (fun i e w0 =>
            let r := evalSWBreakStmt [] body e w0
            match r.2.2 with
            | .brk => (r.1, r.2.1, LoopCtrl.brk)
            | .cont => (X86_64CallLinkSem.updateSlot r.1 it (i + 1#64), r.2.1, LoopCtrl.cont)) base k e w0 =
          ((iterG (stepG (evalG a body) it) base k e w0 g0).1,
           (iterG (stepG (evalG a body) it) base k e w0 g0).2.1) := by
      intro base k
      induction k generalizing base with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro e w0 g0
        simp only [evalSWBreakForIterCore, iterG, stepG]
        rw [evalG_agree a body e w0 g0]
        cases (evalG a body e w0 g0).2.2.1
        · exact ih (base + 1) _ _ _
        · rfl
    simp only [evalSWBreakStmt, evalG]
    have h2 := hit 0 (env cnt).toNat (X86_64CallLinkSem.updateSlot env it 0#64) w g
    exact congrArg (fun p => (p.1, p.2, LoopCtrl.cont)) h2
  | .breakIf _, env, w, g => by
    simp only [evalSWBreakStmt, evalG]; split <;> rfl
  | .pair s1 s2, env, w, g => by
    simp only [evalSWBreakStmt, evalG]
    rw [evalG_agree a s1 env w g]
    cases (evalG a s1 env w g).2.2.1
    · exact evalG_agree a s2 _ _ _
    · rfl

/-! ### Computable source-level sync-segment measure

`evalSegs` / `sourceMeasure` counts the exact number of validator sync-segment
transitions executed by `evalSWBreakStmt []`, completely independent of any
native layout `L` or call-region contract `a`. Any two lowerings of the same
source program share the exact same `sourceMeasure`. -/

/-- Exact sync-segment transitions inside a `forLoop`'s iterations (including the
normal-exit sync when `k = 0`, or the terminating `breakIf` sync on early break). -/
def iterSegs
    (bodyEval : X86_64CallLinkSem.SlotEnv → World → X86_64CallLinkSem.SlotEnv × World × LoopCtrl)
    (bodySegs : X86_64CallLinkSem.SlotEnv → World → Nat)
    (it : Nat) : Nat → Nat → X86_64CallLinkSem.SlotEnv → World → Nat
  | _, 0, _, _ => 1
  | base, k + 1, env, w =>
    let r := bodyEval env w
    let b := bodySegs env w + 1
    match r.2.2 with
    | .brk => b
    | .cont => b + iterSegs bodyEval bodySegs it (base + 1) k
        (X86_64CallLinkSem.updateSlot r.1 it (BitVec.ofNat 64 base + 1#64)) r.2.1

/-- Sync-segment transitions strictly inside a source statement (excluding the one
terminating sync of its enclosing block/body). -/
def evalSegs : SWBreakStmt → X86_64CallLinkSem.SlotEnv → World → Nat
  | .nop, _, _ => 0
  | .setConst _ _, _, _ => 0
  | .copy _ _, _, _ => 0
  | .binOp _ _ _ _, _, _ => 0
  | .load _ _ _ _ _, _, _ => 0
  | .loadBE _ _ _ _ _, _, _ => 0
  | .store _ _ _ _ _, _, _ => 0
  | .storeBE _ _ _ _ _, _, _ => 0
  | .call _ _ _ _, _, _ => 0
  | .callSW _ _ _ _, _, _ => 0
  | .breakIf _, _, _ => 0
  | .ifNz cond t e, env, w =>
    if env cond != 0#64 then evalSegs t env w else evalSegs e env w
  | .forLoop countSlot iterSlot body, env, w =>
    1 + iterSegs (evalSWBreakStmt [] body) (evalSegs body) iterSlot 0 (env countSlot).toNat
      (X86_64CallLinkSem.updateSlot env iterSlot 0#64) w
  | .pair s1 s2, env, w =>
    let r1 := evalSWBreakStmt [] s1 env w
    match r1.2.2 with
    | .brk => evalSegs s1 env w
    | .cont => evalSegs s1 env w + evalSegs s2 r1.1 r1.2.1

/-- Sync-segment transitions for a statement list run until break or end of list. -/
def evalListSegs : List SWBreakStmt → X86_64CallLinkSem.SlotEnv → World → Nat
  | [], _, _ => 1
  | s :: rest, env, w =>
    let r := evalSWBreakStmt [] s env w
    match r.2.2 with
    | .brk => evalSegs s env w + 1
    | .cont => evalSegs s env w + evalListSegs rest r.1 r.2.1

/-- Computable source-level sync-segment measure for a `SWBreakProg` on inputs
`(a0, a1, a2, a3, mem0)`. Independent of any native lowering or layout `L`. -/
def sourceMeasure (src : NobleBoundedBreakSem.SWBreakProg) (a0 a1 a2 a3 : W)
    (mem0 : NobleMemSem.Mem) : Nat :=
  evalSegs src.body (X86_64CallLinkSem.initSlotEnv a0 a1 a2 a3) ⟨mem0⟩ + 1

theorem evalListSegs_cons_cont {s : SWBreakStmt} {rest : List SWBreakStmt}
    {env : X86_64CallLinkSem.SlotEnv} {w : World}
    {env1 : X86_64CallLinkSem.SlotEnv} {w1 : World}
    (h : evalSWBreakStmt [] s env w = (env1, w1, .cont)) :
    evalListSegs (s :: rest) env w = evalSegs s env w + evalListSegs rest env1 w1 := by
  simp only [evalListSegs, h]

theorem evalListSegs_cons_brk {s : SWBreakStmt} {rest : List SWBreakStmt}
    {env : X86_64CallLinkSem.SlotEnv} {w : World}
    {env1 : X86_64CallLinkSem.SlotEnv} {w1 : World}
    (h : evalSWBreakStmt [] s env w = (env1, w1, .brk)) :
    evalListSegs (s :: rest) env w = evalSegs s env w + 1 := by
  simp only [evalListSegs, h]

theorem evalListSegs_single (s : SWBreakStmt) (env : X86_64CallLinkSem.SlotEnv) (w : World) :
    evalListSegs [s] env w = evalSegs s env w + 1 := by
  rcases h : evalSWBreakStmt [] s env w with ⟨e1, w1, c1⟩
  cases c1 with
  | brk => exact evalListSegs_cons_brk h
  | cont => rw [evalListSegs_cons_cont h]; rfl

theorem evalListSegs_pair (x y : SWBreakStmt) (rest : List SWBreakStmt)
    (env : X86_64CallLinkSem.SlotEnv) (w : World) :
    evalListSegs (.pair x y :: rest) env w = evalListSegs (x :: y :: rest) env w := by
  rcases hx : evalSWBreakStmt [] x env w with ⟨e1, w1, c1⟩
  cases c1 with
  | brk =>
    have hp : evalSWBreakStmt [] (.pair x y) env w = (e1, w1, .brk) := by
      simp only [evalSWBreakStmt, hx]
    rw [evalListSegs_cons_brk hp, evalListSegs_cons_brk hx]
    simp only [evalSegs, hx]
  | cont =>
    have hp : evalSWBreakStmt [] (.pair x y) env w = evalSWBreakStmt [] y e1 w1 := by
      simp only [evalSWBreakStmt, hx]
    have hps : evalSegs (.pair x y) env w = evalSegs x env w + evalSegs y e1 w1 := by
      simp only [evalSegs, hx]
    rw [evalListSegs_cons_cont hx]
    rcases hy : evalSWBreakStmt [] y e1 w1 with ⟨e2, w2, c2⟩
    cases c2 with
    | brk =>
      rw [evalListSegs_cons_brk (hp.trans hy), evalListSegs_cons_brk hy, hps, Nat.add_assoc]
    | cont =>
      rw [evalListSegs_cons_cont (hp.trans hy), evalListSegs_cons_cont hy, hps, Nat.add_assoc]

/-- Syntactic predicate: statement contains no `forLoop`. -/
def noLoops : SWBreakStmt → Bool
  | .forLoop _ _ _ => false
  | .ifNz _ t e => noLoops t && noLoops e
  | .pair s1 s2 => noLoops s1 && noLoops s2
  | _ => true

theorem evalSegs_of_noLoops : ∀ (s : SWBreakStmt) (env : X86_64CallLinkSem.SlotEnv) (w : World),
    noLoops s = true → evalSegs s env w = 0
  | .nop, _, _, _ | .setConst _ _, _, _, _ | .copy _ _, _, _, _ | .binOp _ _ _ _, _, _, _
  | .load _ _ _ _ _, _, _, _ | .loadBE _ _ _ _ _, _, _, _ | .store _ _ _ _ _, _, _, _
  | .storeBE _ _ _ _ _, _, _, _ | .call _ _ _ _, _, _, _ | .callSW _ _ _ _, _, _, _
  | .breakIf _, _, _, _ => rfl
  | .forLoop _ _ _, _, _, h => by cases h
  | .ifNz c t e, env, w, h => by
    simp only [noLoops, Bool.and_eq_true] at h
    simp only [evalSegs]
    split
    · exact evalSegs_of_noLoops t env w h.1
    · exact evalSegs_of_noLoops e env w h.2
  | .pair s1 s2, env, w, h => by
    simp only [noLoops, Bool.and_eq_true] at h
    simp only [evalSegs]
    split
    · exact evalSegs_of_noLoops s1 env w h.1
    · rw [evalSegs_of_noLoops s1 env w h.1, evalSegs_of_noLoops s2 _ _ h.2]

/-- Generic invariant-based upper bound on `iterSegs`: if each iteration's body has
`bodySegs ≤ c` under `Inv`, then `iterSegs ≤ k * (c + 1) + 1`. -/
theorem iterSegs_bound
    (bodyEval : X86_64CallLinkSem.SlotEnv → World → X86_64CallLinkSem.SlotEnv × World × LoopCtrl)
    (bodySegs : X86_64CallLinkSem.SlotEnv → World → Nat)
    (it c : Nat) (Inv : X86_64CallLinkSem.SlotEnv → World → Prop)
    (hstep : ∀ base env w, Inv env w →
      bodySegs env w ≤ c ∧
      ((bodyEval env w).2.2 = .cont →
        Inv (X86_64CallLinkSem.updateSlot (bodyEval env w).1 it (BitVec.ofNat 64 base + 1#64)) (bodyEval env w).2.1)) :
    ∀ (base k : Nat) (env : X86_64CallLinkSem.SlotEnv) (w : World), Inv env w →
      iterSegs bodyEval bodySegs it base k env w ≤ k * (c + 1) + 1
  | _, 0, _, _, _ => by simp [iterSegs]
  | base, k + 1, env, w, hinv => by
    obtain ⟨hb, hnext⟩ := hstep base env w hinv
    simp only [iterSegs]
    cases hc : (bodyEval env w).2.2 with
    | brk =>
      have : 0 ≤ k * (c + 1) := Nat.zero_le _
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    | cont =>
      have ih := iterSegs_bound bodyEval bodySegs it c Inv hstep (base + 1) k
        (X86_64CallLinkSem.updateSlot (bodyEval env w).1 it (BitVec.ofNat 64 base + 1#64))
        (bodyEval env w).2.1 (hnext hc)
      simp only [Nat.add_mul, Nat.one_mul]
      omega

/-- Any loop whose body contains no inner loops executes at most `k + 1` sync segments
over `k` iterations (including early break or normal exit). -/
theorem iterSegs_of_noLoops {body : SWBreakStmt} (h : noLoops body = true) (it base k : Nat)
    (env : X86_64CallLinkSem.SlotEnv) (w : World) :
    iterSegs (evalSWBreakStmt [] body) (evalSegs body) it base k env w ≤ k + 1 := by
  have hb := iterSegs_bound (evalSWBreakStmt [] body) (evalSegs body) it 0 (fun _ _ => True)
    (fun _ e w' _ => ⟨by rw [evalSegs_of_noLoops body e w' h]; exact Nat.le_refl 0, fun _ => trivial⟩)
    base k env w trivial
  simpa using hb

end NobleNative.Refine
