import NobleNativeRefine

/-!
Soundness of `NobleNativeRefine.validate`, proved once for every image.
-/
set_option autoImplicit false
namespace NobleByteLev.Native.Refine
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev.Native.Sym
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

theorem mkAlu_eval (c : Ctx) (op : AluOp) (x y : E) :
    (mkAlu op x y).eval c = evalAluOp op (x.eval c) (y.eval c) := by
  unfold mkAlu
  split
  · rename_i v
    split
    · rename_i h0
      rw [beq_iff_eq] at h0; subst h0
      simp [E.eval, evalAluOp]
    · exact ordered_alu c rfl x (.lit v)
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

`evalG` is `evalSWBreakStmt []` (no callees) that also tracks the scratch
bytes written so far and whether every heap access fit a native region: a
header qword, an input read of at most four bytes, or initialized scratch;
stores only into scratch. `evalG_agree` shows the slot and memory results are
those of `evalSWBreakStmt`. -/

open NobleBoundedBreakSem (SWBreakStmt LoopCtrl evalSWBreakStmt evalSWBreakForIterCore)
open X86_64CallLinkSem (readLoadWidth LoadWidth)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth MemRegionClass)

structure Gh where
  init : Nat → Bool
  ok : Bool

def loadFits (a : Call) (space : Nat) (init : Nat → Bool) (addr : W) (n : Nat) : Bool :=
  let j := addr.toNat
  let base := a.ctx.toNat + 16
  (n == 8 && (j == a.ctx.toNat || j == a.ctx.toNat + 8)) ||
  (n ≤ 4 && a.io.toNat ≤ j && j + n ≤ a.io.toNat + a.input.size) ||
  (base ≤ j && j + n ≤ base + space && (List.range n).all fun k => init (j - base + k))

def storeFits (a : Call) (space : Nat) (addr : W) (n : Nat) : Bool :=
  let j := addr.toNat
  a.ctx.toNat + 16 ≤ j && j + n ≤ a.ctx.toNat + 16 + space

def Gh.load (a : Call) (space : Nat) (g : Gh) (rc : MemRegionClass) (addr : W) (n : Nat) : Gh :=
  {g with ok := g.ok && rc == .ram && loadFits a space g.init addr n}

def Gh.store (a : Call) (space : Nat) (g : Gh) (rc : MemRegionClass) (addr : W) (n : Nat) : Gh :=
  { init := fun i => g.init i ||
      (addr.toNat - (a.ctx.toNat + 16) ≤ i && i < addr.toNat - (a.ctx.toNat + 16) + n)
    ok := g.ok && rc == .ram && storeFits a space addr n }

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

def evalG (a : Call) (space : Nat) :
    SWBreakStmt → X86_64CallLinkSem.SlotEnv → World → Gh → X86_64CallLinkSem.SlotEnv × World × LoopCtrl × Gh
  | .nop, env, w, g => (env, w, .cont, g)
  | .setConst dst imm, env, w, g => (X86_64CallLinkSem.updateSlot env dst imm, w, .cont, g)
  | .copy dst src, env, w, g => (X86_64CallLinkSem.updateSlot env dst (env src), w, .cont, g)
  | .binOp op dst lhs rhs, env, w, g =>
    (X86_64CallLinkSem.updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs)), w, .cont, g)
  | .load rc lw dst base idx, env, w, g =>
    (X86_64CallLinkSem.updateSlot env dst (readLoadWidth w.mem (env base + env idx) lw), w, .cont,
      g.load a space rc (env base + env idx) lw.byteWidth)
  | .loadBE _ lw dst base idx, env, w, g =>
    (X86_64CallLinkSem.updateSlot env dst (X86_64StoreWorldSem.readLoadWidthBE w.mem (env base + env idx) lw), w, .cont,
      g.fail)
  | .store rc sw base idx val, env, w, g =>
    (env, { mem := writeStoreWidth w.mem (env base + env idx) sw (env val) }, .cont,
      g.store a space rc (env base + env idx) sw.byteWidth)
  | .storeBE _ sw base idx val, env, w, g =>
    (env, { mem := X86_64StoreWorldSem.writeStoreWidthBE w.mem (env base + env idx) sw (env val) },
      .cont, g.fail)
  | .call _ _ _ _, env, w, g | .callSW _ _ _ _, env, w, g => (env, w, .cont, g.fail)
  | .ifNz cond t e, env, w, g =>
    if env cond != 0#64 then evalG a space t env w g else evalG a space e env w g
  | .forLoop countSlot iterSlot body, env, w, g =>
    let res := iterG (stepG (evalG a space body) iterSlot) 0 (env countSlot).toNat
      (X86_64CallLinkSem.updateSlot env iterSlot 0#64) w g
    (res.1, res.2.1, .cont, res.2.2)
  | .breakIf condSlot, env, w, g =>
    if env condSlot != 0#64 then (env, w, .brk, g) else (env, w, .cont, g)
  | .pair s1 s2, env, w, g =>
    let (env1, w1, ctrl1, g1) := evalG a space s1 env w g
    match ctrl1 with
    | .brk => (env1, w1, .brk, g1)
    | .cont => evalG a space s2 env1 w1 g1

/-- The slot, memory and control results of `evalG` are those of the source semantics. -/
theorem evalG_agree (a : Call) (space : Nat) :
    ∀ (s : SWBreakStmt) (env : X86_64CallLinkSem.SlotEnv) (w : World) (g : Gh),
      evalSWBreakStmt [] s env w =
        ((evalG a space s env w g).1, (evalG a space s env w g).2.1, (evalG a space s env w g).2.2.1)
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
    · exact evalG_agree a space t env w g
    · exact evalG_agree a space e env w g
  | .forLoop cnt it body, env, w, g => by
    have hit : ∀ (base k : Nat) (e : X86_64CallLinkSem.SlotEnv) (w0 : World) (g0 : Gh),
        evalSWBreakForIterCore (fun i e w0 =>
            let r := evalSWBreakStmt [] body e w0
            match r.2.2 with
            | .brk => (r.1, r.2.1, LoopCtrl.brk)
            | .cont => (X86_64CallLinkSem.updateSlot r.1 it (i + 1#64), r.2.1, LoopCtrl.cont)) base k e w0 =
          ((iterG (stepG (evalG a space body) it) base k e w0 g0).1,
           (iterG (stepG (evalG a space body) it) base k e w0 g0).2.1) := by
      intro base k
      induction k generalizing base with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro e w0 g0
        simp only [evalSWBreakForIterCore, iterG, stepG]
        rw [evalG_agree a space body e w0 g0]
        cases (evalG a space body e w0 g0).2.2.1
        · exact ih (base + 1) _ _ _
        · rfl
    simp only [evalSWBreakStmt, evalG]
    have h2 := hit 0 (env cnt).toNat (X86_64CallLinkSem.updateSlot env it 0#64) w g
    exact congrArg (fun p => (p.1, p.2, LoopCtrl.cont)) h2
  | .breakIf _, env, w, g => by
    simp only [evalSWBreakStmt, evalG]; split <;> rfl
  | .pair s1 s2, env, w, g => by
    simp only [evalSWBreakStmt, evalG]
    rw [evalG_agree a space s1 env w g]
    cases (evalG a space s1 env w g).2.2.1
    · exact evalG_agree a space s2 _ _ _
    · rfl


end NobleByteLev.Native.Refine
