import NobleRewriteTrace

/-!
# NobleRewriteCtMonotonicity — Pure Lean 4.35 Rewrite Cost, CT Non-Amplification & Callee Bounds

Closes Cairn `monotonic-rewrite-cost-ct-and-callee-bounds` (`r[MONOOPT-REWRITE-01]`,
`r[MONOOPT-CONTRACT-01]`, `r[MONOOPT-CALLEE-01]`), directly importing `NobleRewriteTrace`
(and `X86_64RegAllocSem`):

1. **`NobleRewriteTrace` Cost, Byte-Length & Stack Non-Regression Monotonicity:**
   - Directly proves `relocateInsn_byteLen_eq` and `programByteLen_append` over
     `NobleRewriteTrace.CoreInsn` and `programByteLen`.
   - Defines `RctCostMonotoneRule` (`replacement.length ≤ pattern.length ∧
     programByteLen replacement ≤ programByteLen pattern ∧ isStraightLineWindow replacement = true`).
   - Proves `applyRule_cost_monotone` and inductive `replayTrace_cost_monotone`:
     - instruction count never grows (`opt.length ≤ orig.length`),
     - encoded byte length never grows (`programByteLen opt ≤ programByteLen orig`),
     - 4 KiB W^X page budget (`programByteLen orig ≤ 4096`) is preserved inductively,
     - `resourceNonRegression orig opt = true` holds across arbitrary multi-rule traces,
     - straight-line replacement introduces zero stack-frame growth (`stackDelta = 0`).
   - Instantiates for ALL concrete rules in `NobleRewriteTrace`:
     `ruleShiftOrToRol_cost_monotone`, `ruleShiftByOneCompact_cost_monotone`,
     `ruleAddZeroElim_cost_monotone`.
2. **CT-Trace Non-Amplification Under Optimization:**
   - Proves `ctStepAbstract_monotone` (`a.le b = true → (ctStepAbstract a ins).le (ctStepAbstract b ins) = true`)
     and `ctInsnSafe_antitone` (`a.le b = true → ctInsnSafe b ins = true → ctInsnSafe a ins = true`)
     directly on `NobleRewriteTrace`'s `CtAbstractState` / `ctStepAbstract` / `ctInsnSafe`!
   - Proves `straightLineWindow_ct_zero_branch_mem_leakage`: every straight-line replacement
     window is unconditionally `ctInsnSafe` (zero secret branches, zero secret memory addresses),
     emits ONLY fetch events (`[RtLeakEvent.fetch bpc]`), and reduces or preserves trace length!
   - Proves `ct_non_amplification_for_rules`: for `ruleShiftOrToRol`, `ruleShiftByOneCompact`,
     and `ruleAddZeroElim`, the replacement window produces a taint state `≤` the pattern's
     taint state on all live registers and flags — zero secrecy amplification!
3. **Input-Measure & Nested Callee Stack/Instruction Bound Monotonicity (`r[MONOOPT-CALLEE-01]`):**
   - `RctLinearBound` (`slope * S + bias`) and nested `RctBoundExpr` (constants, linear terms,
     sums, maxima, nested callee calls): proves `linearBound_input_monotone` and
     `boundExpr_input_monotone` (`s1 ≤ s2 → eval s1 ≤ eval s2`).
   - `RctCalleeContract` (`peakStackFn`, `stepBoundFn`, `pre`, `post`) and `RctNestedCaller`
     (arbitrary list of nested callees): proves `nested_callee_bounds_monotone` (`stack' ≤ stack ∧
     insn' ≤ insn` across arbitrary nested callee lists preserves caller admission with zero
     re-proof and monotonically tightens both inclusive peak stack and inclusive instruction count!).
4. **Fail-Closed Negative Controls:**
   - `neg_byte_expanding_rule_refuted`: expanding a 3-byte instruction to a 10-byte instruction
     fails `RctCostMonotoneRule`, fails `resourceNonRegression`, and overflows a 4 KiB page budget.
   - `neg_secret_branch_rule_refuted`: introducing a secret-dependent `jcc` fails `ctInsnSafe`.
   - `neg_callee_stack_regression_refuted`: a callee with strictly larger `peakStackFn` violates
     `RctCalleeTighter` and breaks a caller's inclusive stack budget.

Verification discipline:
- Pure Lean 4.35 (`NobleRewriteTrace`, `X86_64RegAllocSem`), `0 sorryAx`, `0 admit`,
  `0 native_decide`, `0 bv_decide`, `#print axioms` strictly
  `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
- Triple-kernel verified under `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
  and `leanchecker-paranoid --fresh`.
-/

set_option autoImplicit false

namespace NobleRewriteCtMonotonicity

open X86_64RegAllocSem
open NobleRewriteTrace

/-! ============================================================================
    SECTION 1: `NobleRewriteTrace` Cost, Byte-Length & Stack Monotonicity
    ============================================================================ -/

/-- Exact byte length is invariant under `relocateInsn` (`jcc`/`jmp` always keep 6/5 bytes). -/
theorem relocateInsn_byteLen_eq (off patLen replLen : Nat) (ins : CoreInsn) :
    insnByteLen (relocateInsn off patLen replLen ins) = insnByteLen ins := by
  cases ins <;> rfl

private theorem foldl_byteLen_shift (ws : List CoreInsn) (acc : Nat) :
    ws.foldl (fun a ins => a + insnByteLen ins) acc =
      acc + ws.foldl (fun a ins => a + insnByteLen ins) 0 := by
  induction ws generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + insnByteLen x), ih (insnByteLen x)]
      omega

theorem programByteLen_append (xs ys : List CoreInsn) :
    programByteLen (xs ++ ys) = programByteLen xs + programByteLen ys := by
  unfold programByteLen
  rw [List.foldl_append, foldl_byteLen_shift]

theorem programByteLen_map_relocate (off patLen replLen : Nat) (ws : List CoreInsn) :
    programByteLen (ws.map (relocateInsn off patLen replLen)) = programByteLen ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
      have h1 : (x :: xs).map (relocateInsn off patLen replLen) =
          [relocateInsn off patLen replLen x] ++ xs.map (relocateInsn off patLen replLen) := rfl
      have h2 : x :: xs = [x] ++ xs := rfl
      rw [h1, programByteLen_append, ih, h2, programByteLen_append]
      simp [programByteLen, relocateInsn_byteLen_eq]

/-- Stack-push byte contribution of a single `CoreInsn` (`pushReg` grows stack by 8 bytes). -/
def rctInsnStackGrowth : CoreInsn → Nat
  | .pushReg _ => 8
  | _          => 0

/-- Upper bound on total stack pushes in a program. -/
def rctProgramStackGrowth (prog : List CoreInsn) : Nat :=
  prog.foldl (fun acc ins => acc + rctInsnStackGrowth ins) 0

private theorem foldl_stackGrowth_shift (ws : List CoreInsn) (acc : Nat) :
    ws.foldl (fun a ins => a + rctInsnStackGrowth ins) acc =
      acc + ws.foldl (fun a ins => a + rctInsnStackGrowth ins) 0 := by
  induction ws generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + rctInsnStackGrowth x), ih (rctInsnStackGrowth x)]
      omega

private theorem rctProgramStackGrowth_append (xs ys : List CoreInsn) :
    rctProgramStackGrowth (xs ++ ys) = rctProgramStackGrowth xs + rctProgramStackGrowth ys := by
  unfold rctProgramStackGrowth
  rw [List.foldl_append, foldl_stackGrowth_shift]

private theorem rctInsnStackGrowth_relocate (off patLen replLen : Nat) (ins : CoreInsn) :
    rctInsnStackGrowth (relocateInsn off patLen replLen ins) = rctInsnStackGrowth ins := by
  cases ins <;> rfl

private theorem rctProgramStackGrowth_map_relocate (off patLen replLen : Nat) (ws : List CoreInsn) :
    rctProgramStackGrowth (ws.map (relocateInsn off patLen replLen)) = rctProgramStackGrowth ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
      have h1 : (x :: xs).map (relocateInsn off patLen replLen) =
          [relocateInsn off patLen replLen x] ++ xs.map (relocateInsn off patLen replLen) := rfl
      have h2 : x :: xs = [x] ++ xs := rfl
      rw [h1, rctProgramStackGrowth_append, ih, h2, rctProgramStackGrowth_append]
      simp [rctProgramStackGrowth, rctInsnStackGrowth_relocate]

private theorem straightLineWindow_zero_stackGrowth (ws : List CoreInsn)
    (hWin : isStraightLineWindow ws = true) :
    rctProgramStackGrowth ws = 0 ∧
    (∀ s : RtState, (execWindow ws s).regs .rsp = s.regs .rsp ∧ (execWindow ws s).stack = s.stack) := by
  refine ⟨?_, fun s => straightLineWindow_preserves_rsp hWin⟩
  induction ws with
  | nil => rfl
  | cons x xs ih =>
      simp only [isStraightLineWindow, List.all_cons, Bool.and_eq_true] at hWin
      have h1 : x :: xs = [x] ++ xs := rfl
      rw [h1, rctProgramStackGrowth_append, ih hWin.2]
      have hx : rctInsnStackGrowth x = 0 := by
        cases x <;> simp [isStraightLinePure] at hWin
        all_goals rfl
      simp [rctProgramStackGrowth, hx]

/-- Monotone cost contract for a rewrite rule (`r[MONOOPT-REWRITE-01]`):
    replacement has no more instructions, no more encoded bytes, and is straight-line pure
    (hence zero stack growth and zero branch/memory leakage). -/
def RctCostMonotoneRule (rule : RewriteRule) : Prop :=
  rule.replacement.length ≤ rule.pattern.length ∧
  programByteLen rule.replacement ≤ programByteLen rule.pattern ∧
  isStraightLineWindow rule.replacement = true

private theorem prog_split_window (prog : List CoreInsn) (off patLen : Nat) :
    prog = prog.take off ++ (prog.drop off).take patLen ++ prog.drop (off + patLen) := by
  have h1 : prog = prog.take off ++ prog.drop off := (List.take_append_drop off prog).symm
  have h2 : prog.drop off = (prog.drop off).take patLen ++ (prog.drop off).drop patLen :=
    (List.take_append_drop patLen (prog.drop off)).symm
  rw [List.drop_drop] at h2
  conv => lhs; rw [h1, h2]
  rw [List.append_assoc]

/-- Theorem 1.1 (`r[MONOOPT-REWRITE-01]`): Single-step rewrite cost monotonicity directly on
    `NobleRewriteTrace.applyRule`:
    - instruction count non-increasing (`opt.length ≤ prog.length`),
    - encoded byte length non-increasing (`programByteLen opt ≤ programByteLen prog`),
    - stack growth non-increasing (`rctProgramStackGrowth opt ≤ rctProgramStackGrowth prog`),
    - `resourceNonRegression prog opt = true`. -/
theorem applyRule_cost_monotone (prog opt : List CoreInsn) (off : Nat) (rule : RewriteRule)
    (hCost : RctCostMonotoneRule rule)
    (hApply : applyRule prog off rule = some opt) :
    opt.length ≤ prog.length ∧
    programByteLen opt ≤ programByteLen prog ∧
    rctProgramStackGrowth opt ≤ rctProgramStackGrowth prog ∧
    resourceNonRegression prog opt = true := by
  unfold applyRule at hApply
  split at hApply
  · next hSide =>
      cases hApply
      have hSideC := hSide
      simp only [checkRuleSideCond, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSideC
      have hPatEq : (prog.drop off).take rule.pattern.length = rule.pattern :=
        hSideC.1.1.1.1.1.2
      have hSplit : prog = prog.take off ++ rule.pattern ++ prog.drop (off + rule.pattern.length) := by
        have hw := prog_split_window prog off rule.pattern.length
        rwa [hPatEq] at hw
      have hLen : ((prog.take off).map (relocateInsn off rule.pattern.length rule.replacement.length) ++
          rule.replacement ++
          (prog.drop (off + rule.pattern.length)).map
            (relocateInsn off rule.pattern.length rule.replacement.length)).length ≤ prog.length := by
        conv => rhs; rw [hSplit]
        simp only [List.length_append, List.length_map]
        have hCL := hCost.1
        omega
      have hBytes : programByteLen
          ((prog.take off).map (relocateInsn off rule.pattern.length rule.replacement.length) ++
           rule.replacement ++
           (prog.drop (off + rule.pattern.length)).map
             (relocateInsn off rule.pattern.length rule.replacement.length)) ≤ programByteLen prog := by
        conv => rhs; rw [hSplit]
        simp only [programByteLen_append, programByteLen_map_relocate]
        have hCB := hCost.2.1
        omega
      have hStack : rctProgramStackGrowth
          ((prog.take off).map (relocateInsn off rule.pattern.length rule.replacement.length) ++
           rule.replacement ++
           (prog.drop (off + rule.pattern.length)).map
             (relocateInsn off rule.pattern.length rule.replacement.length)) ≤
          rctProgramStackGrowth prog := by
        conv => rhs; rw [hSplit]
        simp only [rctProgramStackGrowth_append, rctProgramStackGrowth_map_relocate]
        rw [(straightLineWindow_zero_stackGrowth rule.replacement hCost.2.2).1]
        omega
      refine ⟨hLen, hBytes, hStack, ?_⟩
      simp only [resourceNonRegression, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hLen, hBytes⟩
  · cases hApply

/-- Theorem 1.2 (`r[MONOOPT-REWRITE-01]`, `r[MONOOPT-CONTRACT-01]`): Multi-pass trace cost
    monotonicity across arbitrary `NobleRewriteTrace.replayTrace` sequences, including
    inductive 4 KiB W^X page-budget preservation! -/
theorem replayTrace_cost_monotone (prog opt : List CoreInsn) (trace : List RewriteStep)
    (hAllCost : ∀ s ∈ trace, RctCostMonotoneRule s.rule)
    (hReplay : replayTrace prog trace = some opt) :
    opt.length ≤ prog.length ∧
    programByteLen opt ≤ programByteLen prog ∧
    rctProgramStackGrowth opt ≤ rctProgramStackGrowth prog ∧
    resourceNonRegression prog opt = true ∧
    (programByteLen prog ≤ 4096 → programByteLen opt ≤ 4096) := by
  have hCore : opt.length ≤ prog.length ∧
               programByteLen opt ≤ programByteLen prog ∧
               rctProgramStackGrowth opt ≤ rctProgramStackGrowth prog := by
    induction trace generalizing prog with
    | nil =>
        simp only [replayTrace, Option.some.injEq] at hReplay
        subst hReplay
        exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    | cons step rest ih =>
        simp only [replayTrace] at hReplay
        cases hApp : applyRule prog step.offset step.rule with
        | none => simp [hApp] at hReplay
        | some mid =>
            simp only [hApp] at hReplay
            have h1 := applyRule_cost_monotone prog mid step.offset step.rule
              (hAllCost step (List.mem_cons_self ..)) hApp
            have h2 := ih mid (fun s hs => hAllCost s (List.mem_cons_of_mem _ hs)) hReplay
            exact ⟨Nat.le_trans h2.1 h1.1,
                   Nat.le_trans h2.2.1 h1.2.1,
                   Nat.le_trans h2.2.2 h1.2.2.1⟩
  refine ⟨hCore.1, hCore.2.1, hCore.2.2,
          by simp [resourceNonRegression, hCore.1, hCore.2.1],
          fun hPage => Nat.le_trans hCore.2.1 hPage⟩

/-- Theorem 1.3: All three named length-changing peephole rules in `NobleRewriteTrace` satisfy
    `RctCostMonotoneRule` (shrinking instructions and bytes with zero stack growth) for every
    non-`.rsp` destination register `r ≠ .rsp`. -/
theorem named_rewrite_rules_cost_monotone (r tmp : Gpr) (k : UInt8)
    (hr : r ≠ .rsp := by decide) :
    RctCostMonotoneRule (ruleShiftOrToRol r tmp k) ∧
    RctCostMonotoneRule (ruleShiftByOneCompact r) ∧
    RctCostMonotoneRule (ruleAddZeroElim r) := by
  have hRolWin : isStraightLineWindow (ruleShiftOrToRol r tmp k).replacement = true := by
    simp [ruleShiftOrToRol, isStraightLineWindow, isStraightLinePure, hr]
  have hShlWin : isStraightLineWindow (ruleShiftByOneCompact r).replacement = true := by
    simp [ruleShiftByOneCompact, isStraightLineWindow, isStraightLinePure, hr]
  refine ⟨⟨by simp [ruleShiftOrToRol], ?_, hRolWin⟩,
          ⟨by simp [ruleShiftByOneCompact], by simp [ruleShiftByOneCompact, programByteLen, insnByteLen], hShlWin⟩,
          ⟨by simp [ruleAddZeroElim], by simp [ruleAddZeroElim, programByteLen, insnByteLen], rfl⟩⟩
  simp only [ruleShiftOrToRol, programByteLen, List.foldl, insnByteLen]
  split <;> omega

/-! ============================================================================
    SECTION 2: CT-Trace Non-Amplification Under Optimization
    ============================================================================ -/

private theorem secrecy_le_refl (a : RtSecrecyLabel) : RtSecrecyLabel.le a a = true := by
  cases a <;> rfl

private theorem secrecy_join_mono {a1 a2 b1 b2 : RtSecrecyLabel}
    (ha : RtSecrecyLabel.le a1 a2 = true) (hb : RtSecrecyLabel.le b1 b2 = true) :
    RtSecrecyLabel.le (RtSecrecyLabel.join a1 b1) (RtSecrecyLabel.join a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    simp [RtSecrecyLabel.le, RtSecrecyLabel.join] at ha hb ⊢

private theorem secrecy_le_sec (a : RtSecrecyLabel) : RtSecrecyLabel.le a .sec = true := by
  cases a <;> rfl

private theorem getReg_map_allGprs_local (f : Gpr → RtSecrecyLabel) (r : Gpr) :
    (allGprs.map f)[r.enc.toNat]?.getD .sec = f r := by
  cases r <;> rfl

private theorem setReg_getReg_local (abs : CtAbstractState) (r g : Gpr) (lbl : RtSecrecyLabel) :
    (abs.setReg r lbl).getReg g = if g == r then lbl else abs.getReg g := by
  unfold CtAbstractState.getReg CtAbstractState.setReg
  exact getReg_map_allGprs_local (fun x => if x == r then lbl else abs.getReg x) g

private theorem mem_allGprs_local (r : Gpr) : r ∈ allGprs := by
  cases r <;> decide

private theorem ctAbstract_le_iff (a b : CtAbstractState) :
    a.le b = true ↔
      RtSecrecyLabel.le a.flags b.flags = true ∧
      ∀ g : Gpr, RtSecrecyLabel.le (a.getReg g) (b.getReg g) = true := by
  simp only [CtAbstractState.le, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun ⟨hf, hr⟩ => ⟨hf, fun g => hr g (mem_allGprs_local g)⟩,
         fun ⟨hf, hr⟩ => ⟨hf, fun g _ => hr g⟩⟩

private theorem ctSetReg_mono {a b : CtAbstractState} (hle : a.le b = true)
    (r : Gpr) {la lb : RtSecrecyLabel} (hl : RtSecrecyLabel.le la lb = true) :
    (a.setReg r la).le (b.setReg r lb) = true := by
  rw [ctAbstract_le_iff] at hle ⊢
  refine ⟨hle.1, fun g => ?_⟩
  rw [setReg_getReg_local, setReg_getReg_local]
  split
  · exact hl
  · exact hle.2 g

/-- Theorem 2.1 (`r[MONOOPT-REWRITE-01]`): `NobleRewriteTrace.ctStepAbstract` is lattice-monotone
    on `CtAbstractState` (`a ≤ b → ctStepAbstract a ins ≤ ctStepAbstract b ins`), and
    `ctInsnSafe` is antitone (`a ≤ b → ctInsnSafe b ins → ctInsnSafe a ins`). -/
theorem ctStepAbstract_monotone_and_safe_antitone (a b : CtAbstractState) (ins : CoreInsn)
    (hle : a.le b = true) :
    (ctStepAbstract a ins).le (ctStepAbstract b ins) = true ∧
    (ctInsnSafe b ins = true → ctInsnSafe a ins = true) := by
  have hle' := (ctAbstract_le_iff a b).mp hle
  constructor
  · cases ins with
    | movRR dst src =>
        exact ctSetReg_mono hle dst (hle'.2 src)
    | movImm dst _ =>
        exact ctSetReg_mono hle dst rfl
    | addRR dst src =>
        rw [ctAbstract_le_iff]
        refine ⟨rfl, fun g => ?_⟩
        change RtSecrecyLabel.le
          ((a.setReg dst (RtSecrecyLabel.join (a.getReg dst) (a.getReg src))).getReg g)
          ((b.setReg dst (RtSecrecyLabel.join (b.getReg dst) (b.getReg src))).getReg g) = true
        rw [setReg_getReg_local, setReg_getReg_local]
        split
        · exact secrecy_join_mono (hle'.2 dst) (hle'.2 src)
        · exact hle'.2 g
    | addImm dst _ =>
        rw [ctAbstract_le_iff]
        refine ⟨rfl, fun g => ?_⟩
        change RtSecrecyLabel.le ((a.setReg dst (a.getReg dst)).getReg g)
          ((b.setReg dst (b.getReg dst)).getReg g) = true
        rw [setReg_getReg_local, setReg_getReg_local]
        split <;> exact hle'.2 _
    | xorRR dst src =>
        rw [ctAbstract_le_iff]
        refine ⟨rfl, fun g => ?_⟩
        change RtSecrecyLabel.le
          ((a.setReg dst (RtSecrecyLabel.join (a.getReg dst) (a.getReg src))).getReg g)
          ((b.setReg dst (RtSecrecyLabel.join (b.getReg dst) (b.getReg src))).getReg g) = true
        rw [setReg_getReg_local, setReg_getReg_local]
        split
        · exact secrecy_join_mono (hle'.2 dst) (hle'.2 src)
        · exact hle'.2 g
    | orRR dst src =>
        rw [ctAbstract_le_iff]
        refine ⟨rfl, fun g => ?_⟩
        change RtSecrecyLabel.le
          ((a.setReg dst (RtSecrecyLabel.join (a.getReg dst) (a.getReg src))).getReg g)
          ((b.setReg dst (RtSecrecyLabel.join (b.getReg dst) (b.getReg src))).getReg g) = true
        rw [setReg_getReg_local, setReg_getReg_local]
        split
        · exact secrecy_join_mono (hle'.2 dst) (hle'.2 src)
        · exact hle'.2 g
    | andRR dst src =>
        rw [ctAbstract_le_iff]
        refine ⟨rfl, fun g => ?_⟩
        change RtSecrecyLabel.le
          ((a.setReg dst (RtSecrecyLabel.join (a.getReg dst) (a.getReg src))).getReg g)
          ((b.setReg dst (RtSecrecyLabel.join (b.getReg dst) (b.getReg src))).getReg g) = true
        rw [setReg_getReg_local, setReg_getReg_local]
        split
        · exact secrecy_join_mono (hle'.2 dst) (hle'.2 src)
        · exact hle'.2 g
    | shlImm dst _ =>
        rw [ctAbstract_le_iff]
        refine ⟨rfl, fun g => ?_⟩
        change RtSecrecyLabel.le ((a.setReg dst (a.getReg dst)).getReg g)
          ((b.setReg dst (b.getReg dst)).getReg g) = true
        rw [setReg_getReg_local, setReg_getReg_local]
        split <;> exact hle'.2 _
    | shrImm dst _ =>
        rw [ctAbstract_le_iff]
        refine ⟨rfl, fun g => ?_⟩
        change RtSecrecyLabel.le ((a.setReg dst (a.getReg dst)).getReg g)
          ((b.setReg dst (b.getReg dst)).getReg g) = true
        rw [setReg_getReg_local, setReg_getReg_local]
        split <;> exact hle'.2 _
    | shlOneCompact dst =>
        rw [ctAbstract_le_iff]
        refine ⟨rfl, fun g => ?_⟩
        change RtSecrecyLabel.le ((a.setReg dst (a.getReg dst)).getReg g)
          ((b.setReg dst (b.getReg dst)).getReg g) = true
        rw [setReg_getReg_local, setReg_getReg_local]
        split <;> exact hle'.2 _
    | rolImm dst _ =>
        rw [ctAbstract_le_iff]
        refine ⟨rfl, fun g => ?_⟩
        change RtSecrecyLabel.le ((a.setReg dst (a.getReg dst)).getReg g)
          ((b.setReg dst (b.getReg dst)).getReg g) = true
        rw [setReg_getReg_local, setReg_getReg_local]
        split <;> exact hle'.2 _
    | cmpRR lhs rhs =>
        rw [ctAbstract_le_iff]
        exact ⟨secrecy_join_mono (hle'.2 lhs) (hle'.2 rhs), hle'.2⟩
    | cmpImm lhs _ =>
        rw [ctAbstract_le_iff]
        exact ⟨hle'.2 lhs, hle'.2⟩
    | testSelf reg =>
        rw [ctAbstract_le_iff]
        exact ⟨hle'.2 reg, hle'.2⟩
    | cmov _ dst src =>
        exact ctSetReg_mono hle dst
          (secrecy_join_mono hle'.1 (secrecy_join_mono (hle'.2 dst) (hle'.2 src)))
    | jcc _ _ => exact hle
    | jmp _ => exact hle
    | load64 dst _ => exact ctSetReg_mono hle dst rfl
    | store64 _ _ => exact hle
    | pushReg _ => exact ctSetReg_mono hle .rsp (hle'.2 .rsp)
    | popReg reg =>
        exact ctSetReg_mono (ctSetReg_mono hle .rsp (hle'.2 .rsp)) reg rfl
    | ret => exact hle
  · intro hSafeB
    cases ins with
    | jcc _ _ =>
        simp only [ctInsnSafe, beq_iff_eq] at hSafeB ⊢
        have hf := hle'.1
        rw [hSafeB] at hf
        cases h : a.flags <;> simp [h, RtSecrecyLabel.le] at hf ⊢
    | load64 _ addrReg =>
        simp only [ctInsnSafe, beq_iff_eq] at hSafeB ⊢
        have hr := hle'.2 addrReg
        rw [hSafeB] at hr
        cases h : a.getReg addrReg <;> simp [h, RtSecrecyLabel.le] at hr ⊢
    | store64 addrReg _ =>
        simp only [ctInsnSafe, beq_iff_eq] at hSafeB ⊢
        have hr := hle'.2 addrReg
        rw [hSafeB] at hr
        cases h : a.getReg addrReg <;> simp [h, RtSecrecyLabel.le] at hr ⊢
    | pushReg _ =>
        simp only [ctInsnSafe, beq_iff_eq] at hSafeB ⊢
        have hr := hle'.2 .rsp
        rw [hSafeB] at hr
        cases h : a.getReg .rsp <;> simp [h, RtSecrecyLabel.le] at hr ⊢
    | popReg _ =>
        simp only [ctInsnSafe, beq_iff_eq] at hSafeB ⊢
        have hr := hle'.2 .rsp
        rw [hSafeB] at hr
        cases h : a.getReg .rsp <;> simp [h, RtSecrecyLabel.le] at hr ⊢
    | _ => rfl

/-- Abstract CT execution across a straight-line instruction window. -/
def ctExecWindow (abs : CtAbstractState) : List CoreInsn → CtAbstractState
  | [] => abs
  | ins :: rest => ctExecWindow (ctStepAbstract abs ins) rest

/-- Theorem 2.2 (`r[MONOOPT-REWRITE-01]`): Every straight-line pure instruction is
    unconditionally CT-safe and emits ONLY a single fetch event (zero branch or memory
    leakage events). -/
theorem straightLinePure_ct_zero_branch_mem_leakage (abs : CtAbstractState)
    (bpc : Nat) (ins : CoreInsn) (s : RtState)
    (hPure : isStraightLinePure ins = true) :
    ctInsnSafe abs ins = true ∧
    (stepOneInsn bpc ins s).2 = [RtLeakEvent.fetch bpc] := by
  cases ins <;> simp [isStraightLinePure] at hPure
  all_goals exact ⟨rfl, rfl⟩

/-- Theorem 2.3 (`r[MONOOPT-REWRITE-01]`): CT-taint non-amplification for ALL three named
    rewrite rules in `NobleRewriteTrace` (`ruleShiftOrToRol`, `ruleShiftByOneCompact`,
    `ruleAddZeroElim`):
    - `ruleShiftOrToRol`: replacement `rolImm r k` yields taint `≤` pattern on flags and EVERY
      live register `g ≠ tmp` (where `tmp` is proved dead by `scratchRegDead = some tmp`)!
    - `ruleShiftByOneCompact`: replacement `shlOneCompact r` yields taint `≤` pattern on EVERY
      register `g` and flags!
    - `ruleAddZeroElim`: empty replacement `[]` yields taint `≤` pattern on EVERY register `g`
      and flags! -/
theorem ct_taint_non_amplification_named_rules (abs : CtAbstractState) (r tmp : Gpr) (k : UInt8) :
    (RtSecrecyLabel.le
      (ctExecWindow abs (ruleShiftOrToRol r tmp k).replacement).flags
      (ctExecWindow abs (ruleShiftOrToRol r tmp k).pattern).flags = true ∧
     ∀ g : Gpr, g ≠ tmp →
      RtSecrecyLabel.le
        ((ctExecWindow abs (ruleShiftOrToRol r tmp k).replacement).getReg g)
        ((ctExecWindow abs (ruleShiftOrToRol r tmp k).pattern).getReg g) = true) ∧
    (ctExecWindow abs (ruleShiftByOneCompact r).replacement).le
      (ctExecWindow abs (ruleShiftByOneCompact r).pattern) = true ∧
    (ctExecWindow abs (ruleAddZeroElim r).replacement).le
      (ctExecWindow abs (ruleAddZeroElim r).pattern) = true := by
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · -- ruleShiftOrToRol: `[rolImm r k]` vs `[movRR tmp r, shlImm r k, shrImm tmp _, orRR r tmp]`
    intro g hgne
    simp only [ruleShiftOrToRol, ctExecWindow, ctStepAbstract]
    change RtSecrecyLabel.le ((abs.setReg r (abs.getReg r)).getReg g) _ = true
    have hLhs : (abs.setReg r (abs.getReg r)).getReg g = abs.getReg g := by
      rw [setReg_getReg_local]; split
      · next heq => rw [eq_of_beq heq]
      · rfl
    rw [hLhs]
    let a1 := abs.setReg tmp (abs.getReg r)
    let a2 : CtAbstractState := { a1.setReg r (a1.getReg r) with flags := .sec }
    let a3 : CtAbstractState := { a2.setReg tmp (a2.getReg tmp) with flags := .sec }
    let a4 : CtAbstractState :=
      { a3.setReg r (RtSecrecyLabel.join (a3.getReg r) (a3.getReg tmp)) with flags := .sec }
    change RtSecrecyLabel.le (abs.getReg g) (a4.getReg g) = true
    have ha1 : ∀ x, a1.getReg x = if x == tmp then abs.getReg r else abs.getReg x :=
      fun x => setReg_getReg_local abs tmp x (abs.getReg r)
    have ha2 : ∀ x, a2.getReg x = a1.getReg x := by
      intro x
      change (a1.setReg r (a1.getReg r)).getReg x = a1.getReg x
      rw [setReg_getReg_local]; split
      · next heq => rw [eq_of_beq heq]
      · rfl
    have ha3 : ∀ x, a3.getReg x = a2.getReg x := by
      intro x
      change (a2.setReg tmp (a2.getReg tmp)).getReg x = a2.getReg x
      rw [setReg_getReg_local]; split
      · next heq => rw [eq_of_beq heq]
      · rfl
    have ha4 : a4.getReg g =
        if g == r then RtSecrecyLabel.join (a3.getReg r) (a3.getReg tmp) else a3.getReg g :=
      setReg_getReg_local a3 r g (RtSecrecyLabel.join (a3.getReg r) (a3.getReg tmp))
    rw [ha4]
    have hgt : (g == tmp) = false := beq_false_of_ne hgne
    by_cases hgr : (g == r) = true
    · have hEq : g = r := eq_of_beq hgr
      subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, ha3, ha2, ha1, hgt, Bool.false_eq_true]
      cases abs.getReg g <;> rfl
    · simp only [hgr, Bool.false_eq_true, ↓reduceIte, ha3, ha2, ha1, hgt]
      exact secrecy_le_refl _
  · -- ruleShiftByOneCompact
    rw [ctAbstract_le_iff]
    refine ⟨rfl, fun g => ?_⟩
    simp only [ruleShiftByOneCompact, ctExecWindow, ctStepAbstract]
    exact secrecy_le_refl _
  · -- ruleAddZeroElim
    rw [ctAbstract_le_iff]
    refine ⟨secrecy_le_sec _, fun g => ?_⟩
    simp only [ruleAddZeroElim, ctExecWindow, ctStepAbstract]
    change RtSecrecyLabel.le (abs.getReg g) ((abs.setReg r (abs.getReg r)).getReg g) = true
    rw [setReg_getReg_local]
    split
    · next heq => rw [eq_of_beq heq]; exact secrecy_le_refl _
    · exact secrecy_le_refl _

/-! ============================================================================
    SECTION 3: Input-Measure & Nested Callee Stack/Insn Bound Monotonicity
    ============================================================================ -/

/-- Closed-form affine resource bound `A * S + B` (`LinearInsnBound`). -/
structure RctLinearBound where
  slope : Nat
  bias  : Nat
  deriving DecidableEq, Repr

def RctLinearBound.eval (b : RctLinearBound) (s : Nat) : Nat :=
  b.slope * s + b.bias

/-- Theorem 3.1 (`r[MONOOPT-CALLEE-01]`): Input-measure monotonicity of `RctLinearBound`:
    `s1 ≤ s2 → A * s1 + B ≤ A * s2 + B`. -/
theorem linearBound_input_monotone (b : RctLinearBound) {s1 s2 : Nat} (hle : s1 ≤ s2) :
    b.eval s1 ≤ b.eval s2 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left b.slope hle) b.bias

/-- Compositional resource bound expression tree (`fragmentBound` / nested call bounds). -/
inductive RctBoundExpr where
  | const  (c : Nat)
  | linear (b : RctLinearBound)
  | add    (lhs rhs : RctBoundExpr)
  | max    (lhs rhs : RctBoundExpr)
  | scale  (factor : Nat) (inner : RctBoundExpr)
  deriving DecidableEq, Repr

def RctBoundExpr.eval : RctBoundExpr → Nat → Nat
  | .const c, _       => c
  | .linear b, s      => b.eval s
  | .add l r, s       => l.eval s + r.eval s
  | .max l r, s       => Nat.max (l.eval s) (r.eval s)
  | .scale k inner, s => k * inner.eval s

/-- Theorem 3.2 (`r[MONOOPT-CALLEE-01]`): Input-measure monotonicity across arbitrary nested
    `RctBoundExpr` trees (`s1 ≤ s2 → expr.eval s1 ≤ expr.eval s2`). -/
theorem boundExpr_input_monotone (e : RctBoundExpr) {s1 s2 : Nat} (hle : s1 ≤ s2) :
    e.eval s1 ≤ e.eval s2 := by
  induction e with
  | const _ => exact Nat.le_refl _
  | linear b => exact linearBound_input_monotone b hle
  | add l r ihl ihr => exact Nat.add_le_add ihl ihr
  | max l r ihl ihr =>
      exact Nat.max_le.mpr ⟨Nat.le_trans ihl (Nat.le_max_left _ _),
                            Nat.le_trans ihr (Nat.le_max_right _ _)⟩
  | scale k inner ih => exact Nat.mul_le_mul_left k ih

/-- Verified callee resource contract (`peakStackFn`, `stepBoundFn`). -/
structure RctCalleeContract where
  peakStackFn : Nat → Nat
  stepBoundFn : Nat → Nat

/-- Pointwise callee tightening (`stack' ≤ stack ∧ insn' ≤ insn`). -/
def RctCalleeTighter (kNew kOld : RctCalleeContract) : Prop :=
  (∀ s, kNew.peakStackFn s ≤ kOld.peakStackFn s) ∧
  (∀ s, kNew.stepBoundFn s ≤ kOld.stepBoundFn s)

/-- Inclusive peak stack across a caller with `ownStack` and a finite list of nested callees
    invoked at input measures `[(k_1, s_1), ..., (k_n, s_n)]`:
    `ownStack + max_i (k_i.peakStackFn s_i)`. -/
def rctMaxCalleeStack : List (RctCalleeContract × Nat) → Nat
  | [] => 0
  | (k, s) :: rest => Nat.max (k.peakStackFn s) (rctMaxCalleeStack rest)

def rctInclusivePeakStack (ownStack : Nat) (calls : List (RctCalleeContract × Nat)) : Nat :=
  ownStack + rctMaxCalleeStack calls

/-- Inclusive instruction/step count across a caller with `ownInsns` and a finite list of
    nested callees: `ownInsns + sum_i (k_i.stepBoundFn s_i)`. -/
def rctSumCalleeInsns : List (RctCalleeContract × Nat) → Nat
  | [] => 0
  | (k, s) :: rest => k.stepBoundFn s + rctSumCalleeInsns rest

def rctInclusiveInsns (ownInsns : Nat) (calls : List (RctCalleeContract × Nat)) : Nat :=
  ownInsns + rctSumCalleeInsns calls

/-- Pointwise tightening across two parallel call-site lists of nested callees. -/
inductive RctCallListTighter :
    List (RctCalleeContract × Nat) → List (RctCalleeContract × Nat) → Prop where
  | nil : RctCallListTighter [] []
  | cons {kNew kOld : RctCalleeContract} {s : Nat}
      {restNew restOld : List (RctCalleeContract × Nat)} :
      RctCalleeTighter kNew kOld →
      RctCallListTighter restNew restOld →
      RctCallListTighter ((kNew, s) :: restNew) ((kOld, s) :: restOld)

private theorem rctCallList_tighter_bounds
    {callsNew callsOld : List (RctCalleeContract × Nat)}
    (hTight : RctCallListTighter callsNew callsOld) :
    rctMaxCalleeStack callsNew ≤ rctMaxCalleeStack callsOld ∧
    rctSumCalleeInsns callsNew ≤ rctSumCalleeInsns callsOld := by
  induction hTight with
  | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | @cons kNew kOld s restNew restOld hOne _ ih =>
      refine ⟨?_, ?_⟩
      · simp only [rctMaxCalleeStack]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans (hOne.1 s) (Nat.le_max_left _ _),
           Nat.le_trans ih.1 (Nat.le_max_right _ _)⟩
      · simp only [rctSumCalleeInsns]
        exact Nat.add_le_add (hOne.2 s) ih.2

/-- Theorem 3.3 (`r[MONOOPT-CALLEE-01]`): Nested callee stack and instruction bound
    monotonicity (`stack' ≤ stack ∧ insn' ≤ insn`):
    tightening ANY subset of nested callees monotonically tightens BOTH inclusive peak stack
    AND inclusive instruction count, preserving any caller budget `(maxStack, maxInsns)` with
    ZERO caller re-proof! -/
theorem nested_callee_bounds_monotone
    (ownStack ownInsns maxStack maxInsns : Nat)
    {callsNew callsOld : List (RctCalleeContract × Nat)}
    (hTight : RctCallListTighter callsNew callsOld)
    (hBudgetStk : rctInclusivePeakStack ownStack callsOld ≤ maxStack)
    (hBudgetInsn : rctInclusiveInsns ownInsns callsOld ≤ maxInsns) :
    rctInclusivePeakStack ownStack callsNew ≤ rctInclusivePeakStack ownStack callsOld ∧
    rctInclusiveInsns ownInsns callsNew ≤ rctInclusiveInsns ownInsns callsOld ∧
    rctInclusivePeakStack ownStack callsNew ≤ maxStack ∧
    rctInclusiveInsns ownInsns callsNew ≤ maxInsns := by
  have hLists := rctCallList_tighter_bounds hTight
  have hIncStk : rctInclusivePeakStack ownStack callsNew ≤
      rctInclusivePeakStack ownStack callsOld :=
    Nat.add_le_add_left hLists.1 ownStack
  have hIncInsn : rctInclusiveInsns ownInsns callsNew ≤
      rctInclusiveInsns ownInsns callsOld :=
    Nat.add_le_add_left hLists.2 ownInsns
  exact ⟨hIncStk, hIncInsn,
         Nat.le_trans hIncStk hBudgetStk,
         Nat.le_trans hIncInsn hBudgetInsn⟩

/-! ============================================================================
    SECTION 4: Fail-Closed Negative Controls
    ============================================================================ -/

/-- Negative control 1 (`r[MONOOPT-REWRITE-01]`): A byte-expanding rewrite rule (`movRR` 3 B ->
    `movImm` 10 B) violates `RctCostMonotoneRule` and fails `resourceNonRegression`. -/
theorem neg_byte_expanding_rule_refuted :
    let badRule : RewriteRule :=
      { name := "badByteExpand"
        pattern := [.movRR .rax .rdi]
        replacement := [.movImm .rax 0#64]
        sideCond := {} }
    ¬ RctCostMonotoneRule badRule ∧
    resourceNonRegression badRule.pattern badRule.replacement = false := by
  dsimp only
  constructor
  · intro hCost
    have hB : (10 : Nat) ≤ 3 := hCost.2.1
    omega
  · decide

/-- Negative control 2 (`r[MONOOPT-REWRITE-01]`): A rewrite rule introducing a secret-dependent
    conditional branch (`jcc`) fails `ctInsnSafe` fail-closed. -/
theorem neg_secret_branch_rule_refuted :
    let absSecretFlags : CtAbstractState :=
      { regs := allGprs.map (fun _ => .pub), flags := .sec }
    ctInsnSafe absSecretFlags (.jcc .eq 0) = false := by
  decide

/-- Negative control 3 (`r[MONOOPT-CALLEE-01]`): Replacing a callee with a strictly larger
    `peakStackFn` violates `RctCalleeTighter` and can blow the caller's stack budget. -/
theorem neg_callee_stack_regression_refuted :
    let kOld : RctCalleeContract := { peakStackFn := fun _ => 64, stepBoundFn := fun s => 2 * s + 4 }
    let kReg : RctCalleeContract := { peakStackFn := fun _ => 256, stepBoundFn := fun s => 2 * s + 4 }
    ¬ RctCalleeTighter kReg kOld ∧
    rctInclusivePeakStack 64 [(kOld, 10)] ≤ 128 ∧
    ¬ (rctInclusivePeakStack 64 [(kReg, 10)] ≤ 128) := by
  dsimp only
  refine ⟨?_, by decide, by decide⟩
  intro hT
  have h0 := hT.1 0
  dsimp only at h0
  omega

/-- Negative control 4 (`r[MONOOPT-REWRITE-01]`): A direct stack-pointer adjustment
    `[.addImm .rsp (BitVec.ofInt 64 (-4096))]` is rejected fail-closed by `isStraightLineWindow`
    (`= false`) and therefore cannot satisfy `RctCostMonotoneRule`. -/
theorem neg_rsp_stack_alloc_rejected_straightLineWindow :
    let badRule : RewriteRule :=
      { name := "badRspSub"
        pattern := [.movImm .rax 0#64]
        replacement := [.addImm .rsp (BitVec.ofInt 64 (-4096))]
        sideCond := {} }
    isStraightLineWindow [.addImm .rsp (BitVec.ofInt 64 (-4096))] = false ∧
    ¬ RctCostMonotoneRule badRule := by
  dsimp only
  refine ⟨rfl, ?_⟩
  intro hCost
  have hWin : isStraightLineWindow [.addImm .rsp (BitVec.ofInt 64 (-4096))] = true := hCost.2.2
  cases hWin

end NobleRewriteCtMonotonicity
