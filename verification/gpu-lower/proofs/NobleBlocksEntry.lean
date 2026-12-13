import NobleBlocksCuts

/-! Entry and exit proofs: the prologue path, the empty path through RET, and
the universal epilogue law. The symbolic executions are equations with the
actual `step`/`evalCode` definitions; no assembly text is consulted. -/
set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-! ## Machine law mirrors

`step` is the only transition; the mirrors below spell out its result so the
symbolic executions can be projected without naming private definitions. -/

private def putM (s : Cpu) (r : Gpr) (v : W) : Cpu := {s with r := updateReg s.r r v}
private def reqM (s : Cpu) (b : Bool) : Cpu := {s with ok := s.ok && b}
private def arithM (s : Cpu) (r : Gpr) (v : W) : Cpu := {putM s r v with flags := none}
private def saveM (s : Cpu) (k : Nat) (v : W) : Cpu :=
  {s with stack := fun i => if i == k then some v else s.stack i}

private def pushM (a : Call) (s : Cpu) (r : Gpr) : Cpu :=
  let sp := s.r .rsp - w 8
  let d := a.sp.toNat - sp.toNat
  saveM (reqM (putM s .rsp sp) (8 ≤ d && d ≤ 48 && d % 8 == 0)) d (s.r r)

private def readSlotM (a : Call) (s : Cpu) (d : Nat) : Cpu :=
  reqM s (inFrame a s d && (s.stack (48+d)).isSome)

private def storeSlotD (a : Call) (s : Cpu) (disp : W) (r : Gpr) : Cpu :=
  saveM (reqM s (inFrame a s (-disp).toNat)) (48 + (-disp).toNat) (s.r r)

private def readSlotD (a : Call) (s : Cpu) (disp : W) : Cpu :=
  reqM s (inFrame a s (-disp).toNat && (s.stack (48 + (-disp).toNat)).isSome)

private def loadSlotD (a : Call) (s : Cpu) (disp : W) (r : Gpr) : Cpu :=
  putM (readSlotD a s disp) r (s.slot (-disp).toNat)

private def branchM (s : Cpu) (d : BitVec 32) : Cpu :=
  match applyRel32 s.pc d with
  | some pc => {s with pc := pc}
  | none => {s with ok := false}

private def jccM (s : Cpu) (cc : CondCode) (d : BitVec 32) : Cpu :=
  let t := reqM s s.flags.isSome
  if evalCond cc (s.flags.getD .zero) then branchM t d else t

private def retM (a : Call) (s : Cpu) : Cpu :=
  let sp := s.r .rsp
  {putM s .rsp (sp + 8) with
    returned := some (readMem64Le a.stackMem0 sp), ok := s.ok && sp == a.sp}

private def setccM (s : Cpu) (cc : CondCode) : Cpu :=
  let bit := evalCond cc (s.flags.getD .zero)
  let x := (s.r .rax &&& (0xffffffffffffff00 : W)) ||| BitVec.ofNat 64 bit.toNat
  reqM (putM s .rax x) s.flags.isSome

private def shrink (s : Cpu) (pc : Nat) : Cpu := if s.pc ≤ pc then compact s else s

private def movzxM (s : Cpu) (r : Gpr) : Cpu := putM s r (s.r .rax &&& (255 : W))

/-! ## One-instruction equations (all by `rfl` on the actual `step`) -/

private theorem step_jcc (a : Call) (s : Cpu) (cc : CondCode) (d : BitVec 32) :
    step a s (.reg (.jccRel32 cc d)) = jccM s cc d := by rfl
private theorem step_ret (a : Call) (s : Cpu) :
    step a s (.reg .ret) = retM a s := by rfl
private def iPush (r : Gpr) : Inst := .reg (.pushReg r)
private def iPop (r : Gpr) : Inst := .reg (.popReg r)
private def iMovRR (r q : Gpr) : Inst := .reg (.movRR r q)
private def iMovImm32S (r : Gpr) (v : BitVec 32) : Inst := .reg (.movImm32S r v)
private def iAluRR (op : AluOp) (r q : Gpr) : Inst := .reg (.aluRR op r q)
private def iAluRI8 (op : AluOp) (r : Gpr) (v : BitVec 8) : Inst := .reg (.aluRI8 op r v)
private def iAluRI32 (op : AluOp) (r : Gpr) (v : BitVec 32) : Inst := .reg (.aluRI32 op r v)
private def iShiftImm8 (op : ShiftOp) (r : Gpr) (n : UInt8) : Inst := .reg (.shiftImm8 op r n)
private def iCmpRR (r q : Gpr) : Inst := .reg (.cmpRR r q)
private def iTestSelf (r : Gpr) : Inst := .reg (.testSelf r)
private def iSetcc (cc : CondCode) : Inst := .reg (.setccAl cc)
private def iMovzx (r : Gpr) : Inst := .reg (.movzxAl r)
private def iJcc (cc : CondCode) (d : BitVec 32) : Inst := .reg (.jccRel32 cc d)
private def iRet : Inst := .reg .ret
private def iSlot (disp : W) (r : Gpr) : Inst := .store false ⟨.rbp, none, disp⟩ r
private def iLoadSlot (disp : W) (r : Gpr) : Inst := .load false r ⟨.rbp, none, disp⟩
private def iLoadHeap (b : Gpr) (disp : W) (r : Gpr) : Inst := .load false r ⟨b, none, disp⟩
private def iLeaIdx (r b i : Gpr) : Inst := .lea r ⟨b, some i, 0⟩
private def iCmpSlot (d : Nat) (imm : W) : Inst := .cmpSlot d imm

private def ops000pre : List Inst := [
  iPush .rbx, iPush .r12, iPush .r13, iPush .r14, iPush .r15, iPush .rbp,
  iMovRR .rbp .rsp, iAluRI32 .sub .rsp 0xe0,
  iSlot (-(w 0x98)) .rdx, iSlot (-(w 0xb8)) .rcx,
  iCmpSlot 0xb8 (0x3fffffff : W), iSetcc .ule, iMovzx .r9,
  iLoadSlot (-(w 0x98)) .rax, iLoadSlot (-(w 0xb8)) .rcx,
  iCmpRR .rax .rcx, iSetcc .ule, iMovzx .r8,
  iMovRR .r10 .r9, iAluRR .band .r10 .r8,
  iMovImm32S .rax 0xffffffff, iSlot (-(w 0xb0)) .rax,
  iTestSelf .r10]

private def ops000 : List Inst := ops000pre ++ [iJcc .eq 0xdca]
private def p000 (a : Call) (s : Cpu) : Cpu := ops000pre.foldl (step a) {s with pc := 0x69}

private def code000 : Code := ⟨0, 0x69, ops000⟩
private theorem atPC_000 : atPC 0 = some code000 := by rfl

private theorem tick000 (a : Call) (s : Cpu) :
    tick a 0 s = shrink (jccM (p000 a s) .eq 0xdca) 0 := by
  simp only [shrink, tick, atPC_000, evalCode, p000]
  rfl

private def ops086pre : List Inst := [
  iLoadHeap .rdi (w 0) .r8, iLoadHeap .rdi (w 8) .r9,
  iLeaIdx .rbx .rsi .r8, iMovRR .rax .rsi, iAluRR .add .rax .r9,
  iSlot (-(w 0x68)) .rax,
  iMovRR .rax .rdi, iAluRI8 .add .rax 0x10, iSlot (-(w 0x50)) .rax,
  iLoadSlot (-(w 0x98)) .rax, iAluRI8 .sub .rax 0x01, iSlot (-(w 0xd8)) .rax,
  iLoadSlot (-(w 0xd8)) .rax, iShiftImm8 .shr .rax 6, iSlot (-(w 0xa8)) .rax,
  iLoadSlot (-(w 0xa8)) .rax, iAluRI8 .add .rax 0x01, iSlot (-(w 0xd0)) .rax,
  iLoadSlot (-(w 0x50)) .rax, iSlot (-(w 0x78)) .rax,
  iCmpSlot 0x98 (3 : W)]

private def ops086 : List Inst := ops086pre ++ [iJcc .ugt 0x118]
private def p086 (a : Call) (s : Cpu) : Cpu := ops086pre.foldl (step a) {s with pc := 0xf2}

private def code086 : Code := ⟨0x86, 0xf2, ops086⟩
private theorem atPC_086 : atPC 0x86 = some code086 := by rfl

private theorem tick086 (a : Call) (s : Cpu) :
    tick a 0x86 s = shrink (jccM (p086 a s) .ugt 0x118) 0x86 := by
  simp only [shrink, tick, atPC_086, evalCode, p086]
  rfl

private def opsE33pre : List Inst := [
  iLoadSlot (-(w 0xb0)) .rax, iAluRI32 .add .rsp 0xe0,
  iPop .rbp, iPop .r15, iPop .r14, iPop .r13, iPop .r12, iPop .rbx]

private def opsE33 : List Inst := opsE33pre ++ [iRet]
private def pE33 (a : Call) (s : Cpu) : Cpu := opsE33pre.foldl (step a) {s with pc := 0xe4c}

private def codeE33 : Code := ⟨0xe33, 0xe4c, opsE33⟩
private theorem atPC_E33 : atPC 0xe33 = some codeE33 := by rfl

private theorem tickE33 (a : Call) (s : Cpu) :
    tick a 0xe33 s = shrink (retM a (pE33 a s)) 0xe33 := by
  simp only [shrink, tick, atPC_E33, evalCode, pE33]
  rfl

section

private theorem stPush (a : Call) (s : Cpu) (r : Gpr) :
    step a s (iPush r) = pushM a s r := by rfl
private theorem stMovRR (a : Call) (s : Cpu) (r q : Gpr) :
    step a s (iMovRR r q) = putM s r (s.r q) := by rfl
private theorem stMovImm32S (a : Call) (s : Cpu) (r : Gpr) (v : BitVec 32) :
    step a s (iMovImm32S r v) = putM s r (v.signExtend 64) := by rfl
private theorem stAluRR (a : Call) (s : Cpu) (op : AluOp) (r q : Gpr) :
    step a s (iAluRR op r q) = arithM s r (evalAluOp op (s.r r) (s.r q)) := by rfl
private theorem stAluRI32 (a : Call) (s : Cpu) (op : AluOp) (r : Gpr) (v : BitVec 32) :
    step a s (iAluRI32 op r v) = arithM s r (evalAluOp op (s.r r) (v.signExtend 64)) := by rfl
private theorem stCmpRR (a : Call) (s : Cpu) (r q : Gpr) :
    step a s (iCmpRR r q) = {s with flags := some (flagsOfSub (s.r r) (s.r q))} := by rfl
private theorem stTestSelf (a : Call) (s : Cpu) (r : Gpr) :
    step a s (iTestSelf r) = {s with flags := some (flagsOfTest (s.r r))} := by rfl
private theorem stSetcc (a : Call) (s : Cpu) (cc : CondCode) :
    step a s (iSetcc cc) = setccM s cc := by rfl
private theorem stMovzx (a : Call) (s : Cpu) (r : Gpr) :
    step a s (iMovzx r) = movzxM s r := by rfl
private theorem stCmpSlot (a : Call) (s : Cpu) (d : Nat) (imm : W) :
    step a s (iCmpSlot d imm) =
      {readSlotM a s d with flags := some (flagsOfSub (s.slot d) imm)} := by rfl
private theorem stSlot (a : Call) (s : Cpu) (disp : W) (r : Gpr) :
    step a s (iSlot disp r) = storeSlotD a s disp r := by rfl
private theorem stLoadSlot (a : Call) (s : Cpu) (disp : W) (r : Gpr) :
    step a s (iLoadSlot disp r) = loadSlotD a s disp r := by rfl
end

/-! ## Arithmetic and Boolean-condition laws -/

private theorem w_toNat {n : Nat} (h : n < 2^64) : (w n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem w_sp (sp : W) : sp = w sp.toNat := by
  rw [BitVec.toNat_eq, w_toNat (by have := sp.isLt; omega)]

private theorem ule_true {x y : W} (h : x.toNat ≤ y.toNat) :
    evalCond .ule (flagsOfSub x y) = true := by
  simp only [evalCond, flagsOfSub]
  by_cases hlt : x.toNat < y.toNat
  · simp [hlt]
  · have he : x = y := by rw [BitVec.toNat_eq]; omega
    subst he
    simp [hlt]

private theorem ugt_decide {x y : W} :
    evalCond .ugt (flagsOfSub x y) = decide (y.toNat < x.toNat) := by
  simp only [evalCond, flagsOfSub]
  by_cases h : x.toNat < y.toNat
  · have h' : ¬ y.toNat < x.toNat := by omega
    simp [h, h']
  · by_cases he : x = y
    · subst he; simp
    · have hne : x.toNat ≠ y.toNat := fun hh => he (BitVec.toNat_eq.mpr hh)
      have h' : y.toNat < x.toNat := by omega
      simp [h, h']
      exact he

private structure Facts (a : Call) : Prop where
  hM : (a.regs .rdx).toNat = a.m
  hN : (a.regs .rcx).toNat = a.n
  mn : a.m ≤ a.n
  nB : a.n ≤ 1073741823
  sp : 272 ≤ a.sp.toNat
  spTop : a.sp.toNat + 8 < 2^64
  ctxB : a.ctx.toNat + 16 + 8 * (a.m + 1) ≤ 2^64
  xoB : a.xo + a.m ≤ a.input.size
  yoB : a.yo + a.n ≤ a.input.size
  srcB : a.io.toNat + a.input.size ≤ 2^64

private theorem facts {a : Call} (h : a.valid = true) : Facts a := by
  have h' := h
  simp only [Call.valid, Bool.and_eq_true_iff, beq_iff_eq] at h'
  rcases h' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩
  have h3' : a.m ≤ a.n := of_decide_eq_true h3
  have h4' : a.n ≤ 1073741823 := of_decide_eq_true h4
  have h7' : 272 ≤ a.sp.toNat := of_decide_eq_true h7
  have h9' : a.sp.toNat + 8 < 2^64 := of_decide_eq_true h9
  have h10' : a.ctx.toNat + (16 + a.space) ≤ 2^64 := of_decide_eq_true h10
  have h5' : a.xo + a.m ≤ a.input.size := of_decide_eq_true h5
  have h6' : a.yo + a.n ≤ a.input.size := of_decide_eq_true h6
  have h11' : a.io.toNat + a.input.size ≤ 2^64 := of_decide_eq_true h11
  refine ⟨h1, h2, h3', h4', h7', h9', ?_, h5', h6', h11'⟩
  have : a.space = 8 * (a.m + 1) := rfl
  omega

private theorem regM {a : Call} (hv : a.valid = true) : a.regs .rdx = w a.m := by
  have hf := facts hv
  rw [← hf.hM]
  exact w_sp _

private theorem regN {a : Call} (hv : a.valid = true) : a.regs .rcx = w a.n := by
  have hf := facts hv
  rw [← hf.hN]
  exact w_sp _

private theorem ylen {a : Call} (hv : a.valid = true) : a.y.length = a.n := by
  have hf := facts hv
  have hb := hf.yoB
  simp only [Call.y, List.length_take, List.length_drop, Array.length_toList]
  rw [Nat.min_eq_left]
  omega

private theorem xlen {a : Call} (hv : a.valid = true) : a.x.length = a.m := by
  have hf := facts hv
  have hb := hf.xoB
  simp only [Call.x, List.length_take, List.length_drop, Array.length_toList]
  rw [Nat.min_eq_left]
  omega

section

private theorem chain48 (sp : W) :
    sp - w 8 - w 8 - w 8 - w 8 - w 8 - w 8 = sp - 48 := by bv_omega

private theorem chainrsp (sp : W) :
    (sp - w 8 - w 8 - w 8 - w 8 - w 8 - w 8) - w 224 = sp - 272 := by bv_omega

private theorem beq_rbp (sp : W) :
    (sp - w 8 - w 8 - w 8 - w 8 - w 8 - w 8 == sp - 48) = true := by
  rw [beq_iff_eq]; bv_omega

private theorem beq_rsp (sp : W) :
    ((sp - w 8 - w 8 - w 8 - w 8 - w 8 - w 8) - w 224 == sp - 272) = true := by
  rw [beq_iff_eq]; bv_omega

private theorem d1 {sp : W} (h : 272 ≤ sp.toNat) :
    sp.toNat - (sp - w 8).toNat = 8 := by bv_omega

private theorem d2 {sp : W} (h : 272 ≤ sp.toNat) :
    sp.toNat - (sp - w 8 - w 8).toNat = 16 := by bv_omega

private theorem d3 {sp : W} (h : 272 ≤ sp.toNat) :
    sp.toNat - (sp - w 8 - w 8 - w 8).toNat = 24 := by bv_omega

private theorem d4 {sp : W} (h : 272 ≤ sp.toNat) :
    sp.toNat - (sp - w 8 - w 8 - w 8 - w 8).toNat = 32 := by bv_omega

private theorem d5 {sp : W} (h : 272 ≤ sp.toNat) :
    sp.toNat - (sp - w 8 - w 8 - w 8 - w 8 - w 8).toNat = 40 := by bv_omega

private theorem d6 {sp : W} (h : 272 ≤ sp.toNat) :
    sp.toNat - (sp - w 8 - w 8 - w 8 - w 8 - w 8 - w 8).toNat = 48 := by bv_omega

macro "pre000" : tactic => `(tactic|
  (simp only [p000, ops000pre, List.foldl]
   rw [stTestSelf, stSlot, stMovImm32S, stAluRR, stMovRR, stMovzx, stSetcc,
     stCmpRR, stLoadSlot, stLoadSlot, stMovzx, stSetcc, stCmpSlot,
     stSlot, stSlot, stAluRI32, stMovRR, stPush, stPush, stPush, stPush, stPush, stPush]
   dsimp only [putM, reqM, saveM, pushM, arithM, setccM, movzxM, loadSlotD, readSlotD,
     storeSlotD, updateReg, entry, Cpu.slot, inFrame]))

private theorem pre000_pc (a : Call) : (p000 a (entry a)).pc = 0x69 := by rfl

private theorem pre000_rbp (a : Call) :
    (p000 a (entry a)).r .rbp = a.sp - w 8 - w 8 - w 8 - w 8 - w 8 - w 8 := by
  rfl

private theorem pre000_rsp (a : Call) :
    (p000 a (entry a)).r .rsp =
      (a.sp - w 8 - w 8 - w 8 - w 8 - w 8 - w 8) - w 224 := by
  rfl

private abbrev chk (d : Nat) : Bool := 8 ≤ d && d ≤ 48 && d % 8 == 0

private abbrev rbp6 (a : Call) : W := a.sp - w 8 - w 8 - w 8 - w 8 - w 8 - w 8

private abbrev inf (a : Call) (d : Nat) : Bool :=
  (rbp6 a == a.sp - 48) && ((rbp6 a - w 224) == a.sp - 272) && 8 ≤ d && d ≤ 224 && d % 8 == 0

private theorem pre000_ok_eq (a : Call) :
    (p000 a (entry a)).ok =
      (true
       && chk (a.sp.toNat - (a.sp - w 8).toNat)
       && chk (a.sp.toNat - (a.sp - w 8 - w 8).toNat)
       && chk (a.sp.toNat - (a.sp - w 8 - w 8 - w 8).toNat)
       && chk (a.sp.toNat - (a.sp - w 8 - w 8 - w 8 - w 8).toNat)
       && chk (a.sp.toNat - (a.sp - w 8 - w 8 - w 8 - w 8 - w 8).toNat)
       && chk (a.sp.toNat - (a.sp - w 8 - w 8 - w 8 - w 8 - w 8 - w 8).toNat)
       && inf a 0x98 && inf a 0xb8 && (inf a 0xb8 && true) && true
       && (inf a 0x98 && true) && (inf a 0xb8 && true) && true
       && inf a 0xb0) := by
  rfl

private theorem pre000_stack_if (a : Call) (i : Nat) :
    (p000 a (entry a)).stack i =
      (if i == 224 then some (BitVec.signExtend 64 (0xffffffff : BitVec 32))
       else if i == 232 then some (a.regs .rcx)
       else if i == 200 then some (a.regs .rdx)
       else if i == a.sp.toNat - (a.sp - w 8 - w 8 - w 8 - w 8 - w 8 - w 8).toNat then some (a.regs .rbp)
       else if i == a.sp.toNat - (a.sp - w 8 - w 8 - w 8 - w 8 - w 8).toNat then some (a.regs .r15)
       else if i == a.sp.toNat - (a.sp - w 8 - w 8 - w 8 - w 8).toNat then some (a.regs .r14)
       else if i == a.sp.toNat - (a.sp - w 8 - w 8 - w 8).toNat then some (a.regs .r13)
       else if i == a.sp.toNat - (a.sp - w 8 - w 8).toNat then some (a.regs .r12)
       else if i == a.sp.toNat - (a.sp - w 8).toNat then some (a.regs .rbx)
       else none) := by
  rfl

private theorem pre000_stack8 {a : Call} (hv : a.valid = true) :
    (p000 a (entry a)).stack 8 = some (a.regs .rbx) := by
  have h := facts hv
  rw [pre000_stack_if, d6 (sp := a.sp) h.sp, d5 (sp := a.sp) h.sp, d4 (sp := a.sp) h.sp,
    d3 (sp := a.sp) h.sp, d2 (sp := a.sp) h.sp, d1 (sp := a.sp) h.sp]
  rfl

private theorem pre000_stack16 {a : Call} (hv : a.valid = true) :
    (p000 a (entry a)).stack 16 = some (a.regs .r12) := by
  have h := facts hv
  rw [pre000_stack_if, d6 (sp := a.sp) h.sp, d5 (sp := a.sp) h.sp, d4 (sp := a.sp) h.sp,
    d3 (sp := a.sp) h.sp, d2 (sp := a.sp) h.sp, d1 (sp := a.sp) h.sp]
  rfl

private theorem pre000_stack24 {a : Call} (hv : a.valid = true) :
    (p000 a (entry a)).stack 24 = some (a.regs .r13) := by
  have h := facts hv
  rw [pre000_stack_if, d6 (sp := a.sp) h.sp, d5 (sp := a.sp) h.sp, d4 (sp := a.sp) h.sp,
    d3 (sp := a.sp) h.sp, d2 (sp := a.sp) h.sp, d1 (sp := a.sp) h.sp]
  rfl

private theorem pre000_stack32 {a : Call} (hv : a.valid = true) :
    (p000 a (entry a)).stack 32 = some (a.regs .r14) := by
  have h := facts hv
  rw [pre000_stack_if, d6 (sp := a.sp) h.sp, d5 (sp := a.sp) h.sp, d4 (sp := a.sp) h.sp,
    d3 (sp := a.sp) h.sp, d2 (sp := a.sp) h.sp, d1 (sp := a.sp) h.sp]
  rfl

private theorem pre000_stack40 {a : Call} (hv : a.valid = true) :
    (p000 a (entry a)).stack 40 = some (a.regs .r15) := by
  have h := facts hv
  rw [pre000_stack_if, d6 (sp := a.sp) h.sp, d5 (sp := a.sp) h.sp, d4 (sp := a.sp) h.sp,
    d3 (sp := a.sp) h.sp, d2 (sp := a.sp) h.sp, d1 (sp := a.sp) h.sp]
  rfl

private theorem pre000_stack48 {a : Call} (hv : a.valid = true) :
    (p000 a (entry a)).stack 48 = some (a.regs .rbp) := by
  have h := facts hv
  rw [pre000_stack_if, d6 (sp := a.sp) h.sp, d5 (sp := a.sp) h.sp, d4 (sp := a.sp) h.sp,
    d3 (sp := a.sp) h.sp, d2 (sp := a.sp) h.sp, d1 (sp := a.sp) h.sp]
  rfl

private theorem pre000_ok {a : Call} (hv : a.valid = true) :
    (p000 a (entry a)).ok = true := by
  have h := facts hv
  rw [pre000_ok_eq, d6 (sp := a.sp) h.sp, d5 (sp := a.sp) h.sp, d4 (sp := a.sp) h.sp,
    d3 (sp := a.sp) h.sp, d2 (sp := a.sp) h.sp, d1 (sp := a.sp) h.sp]
  simp only [chk, inf, rbp6]
  rw [beq_rbp (sp := a.sp), beq_rsp (sp := a.sp)]
  rfl

private theorem pre000_cond (a : Call) :
    evalCond .eq ((p000 a (entry a)).flags.getD .zero) = ((p000 a (entry a)).r .r10 == 0) := by
  rfl
private theorem lowbyte1 (x : W) :
    (((x &&& (0xffffffffffffff00 : W)) ||| 1#64) &&& (255 : W)) = 1 := by
  rw [BitVec.and_or_distrib_right]
  have h0 : (x &&& (0xffffffffffffff00 : W)) &&& (255 : W) = 0#64 := by
    rw [BitVec.and_assoc, show ((0xffffffffffffff00 : W) &&& (255 : W)) = 0#64 from by decide,
      BitVec.and_zero]
  rw [h0, show ((1#64 : W) &&& (255 : W)) = 1#64 from by decide]
  rfl

private theorem lowbyte0 (x : W) :
    (((x &&& (0xffffffffffffff00 : W)) ||| 0#64) &&& (255 : W)) = 0 := by
  rw [BitVec.or_zero]
  rw [BitVec.and_assoc, show ((0xffffffffffffff00 : W) &&& (255 : W)) = 0#64 from by decide,
    BitVec.and_zero]
  rfl

private theorem lowbyte (x : W) (b : Bool) :
    (((x &&& (0xffffffffffffff00 : W)) ||| BitVec.ofNat 64 b.toNat) &&& (255 : W))
      = BitVec.ofNat 64 b.toNat := by
  cases b
  · simpa using lowbyte0 x
  · simpa using lowbyte1 x

private theorem pre000_r10 (a : Call) :
    (p000 a (entry a)).r .r10 =
      ((((a.regs .rax &&& (0xffffffffffffff00 : W)) |||
          BitVec.ofNat 64 (evalCond .ule (flagsOfSub (a.regs .rcx) (0x3fffffff : W))).toNat) &&&
          (255 : W)) &&&
        (((a.regs .rdx &&& (0xffffffffffffff00 : W)) |||
          BitVec.ofNat 64 (evalCond .ule (flagsOfSub (a.regs .rdx) (a.regs .rcx))).toNat) &&&
          (255 : W))) := by
  rfl

private theorem pre000_stack200 (a : Call) :
    (p000 a (entry a)).stack 200 = some (a.regs .rdx) := by rfl

private theorem pre000_stack232 (a : Call) :
    (p000 a (entry a)).stack 232 = some (a.regs .rcx) := by rfl

private theorem pre000_cond_false {a : Call} (hv : a.valid = true) :
    evalCond .eq ((p000 a (entry a)).flags.getD .zero) = false := by
  have hN := regN hv
  have h := facts hv
  have htop : 1073741823 < 2^64 := by decide
  have b1 : evalCond .ule (flagsOfSub (a.regs .rcx) (0x3fffffff : W)) = true := by
    apply ule_true
    rw [hN, w_toNat (Nat.lt_of_le_of_lt h.nB htop)]
    exact h.nB
  have b2 : evalCond .ule (flagsOfSub (a.regs .rdx) (a.regs .rcx)) = true := by
    have hM := regM hv
    apply ule_true
    rw [hM, hN, w_toNat (Nat.lt_of_le_of_lt (Nat.le_trans h.mn h.nB) htop),
      w_toNat (Nat.lt_of_le_of_lt h.nB htop)]
    exact h.mn
  rw [pre000_cond, pre000_r10, b1, b2, lowbyte (a.regs .rax) true, lowbyte (a.regs .rdx) true]
  decide

set_option maxHeartbeats 200000
private theorem jccM_ok (s : Cpu) (cc : CondCode) (d : BitVec 32) :
    (jccM s cc d).ok =
      (if evalCond cc (s.flags.getD .zero) then (branchM (reqM s s.flags.isSome) d).ok
        else (reqM s s.flags.isSome).ok) := by
  rw [jccM]
  by_cases h : evalCond cc (s.flags.getD .zero) = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
private theorem jccM_pc (s : Cpu) (cc : CondCode) (d : BitVec 32) :
    (jccM s cc d).pc =
      (if evalCond cc (s.flags.getD .zero) then (branchM (reqM s s.flags.isSome) d).pc
        else (reqM s s.flags.isSome).pc) := by
  rw [jccM]
  by_cases h : evalCond cc (s.flags.getD .zero) = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
private theorem jccM_stack (s : Cpu) (cc : CondCode) (d : BitVec 32) (i : Nat) :
    (jccM s cc d).stack i =
      (if evalCond cc (s.flags.getD .zero) then (branchM (reqM s s.flags.isSome) d).stack i
        else (reqM s s.flags.isSome).stack i) := by
  rw [jccM]
  by_cases h : evalCond cc (s.flags.getD .zero) = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
private theorem jccM_r (s : Cpu) (cc : CondCode) (d : BitVec 32) (q : Gpr) :
    (jccM s cc d).r q =
      (if evalCond cc (s.flags.getD .zero) then (branchM (reqM s s.flags.isSome) d).r q
        else (reqM s s.flags.isSome).r q) := by
  rw [jccM]
  by_cases h : evalCond cc (s.flags.getD .zero) = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
private theorem jccM_returned (s : Cpu) (cc : CondCode) (d : BitVec 32) :
    (jccM s cc d).returned =
      (if evalCond cc (s.flags.getD .zero) then (branchM (reqM s s.flags.isSome) d).returned
        else (reqM s s.flags.isSome).returned) := by
  rw [jccM]
  by_cases h : evalCond cc (s.flags.getD .zero) = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
private theorem shrink_ok (s : Cpu) (pc : Nat) :
    (shrink s pc).ok = (if s.pc ≤ pc then (compact s).ok else s.ok) := by
  rw [shrink]
  by_cases h : s.pc ≤ pc
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
private theorem shrink_pc (s : Cpu) (pc : Nat) :
    (shrink s pc).pc = (if s.pc ≤ pc then (compact s).pc else s.pc) := by
  rw [shrink]
  by_cases h : s.pc ≤ pc
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
private theorem shrink_stack (s : Cpu) (pc : Nat) (i : Nat) :
    (shrink s pc).stack i = (if s.pc ≤ pc then (compact s).stack i else s.stack i) := by
  rw [shrink]
  by_cases h : s.pc ≤ pc
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
private theorem shrink_r (s : Cpu) (pc : Nat) (q : Gpr) :
    (shrink s pc).r q = (if s.pc ≤ pc then (compact s).r q else s.r q) := by
  rw [shrink]
  by_cases h : s.pc ≤ pc
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
private theorem shrink_returned (s : Cpu) (pc : Nat) :
    (shrink s pc).returned = (if s.pc ≤ pc then (compact s).returned else s.returned) := by
  rw [shrink]
  by_cases h : s.pc ≤ pc
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
private theorem pre000_returned (a : Call) : (p000 a (entry a)).returned = none := by rfl

private theorem jccM_ok_false (s : Cpu) (cc : CondCode) (d : BitVec 32)
    (h : evalCond cc (s.flags.getD .zero) = false) :
    (jccM s cc d).ok = (s.ok && s.flags.isSome) := by
  rw [jccM_ok]
  by_cases h' : evalCond cc (s.flags.getD .zero) = true
  · exact absurd (h'.symm.trans h) (by decide)
  · rw [ite_eq_right h']; rfl
private theorem jccM_pc_false (s : Cpu) (cc : CondCode) (d : BitVec 32)
    (h : evalCond cc (s.flags.getD .zero) = false) : (jccM s cc d).pc = s.pc := by
  rw [jccM_pc]
  by_cases h' : evalCond cc (s.flags.getD .zero) = true
  · exact absurd (h'.symm.trans h) (by decide)
  · rw [ite_eq_right h']; rfl
private theorem jccM_stack_false (s : Cpu) (cc : CondCode) (d : BitVec 32) (i : Nat)
    (h : evalCond cc (s.flags.getD .zero) = false) : (jccM s cc d).stack i = s.stack i := by
  rw [jccM_stack]
  by_cases h' : evalCond cc (s.flags.getD .zero) = true
  · exact absurd (h'.symm.trans h) (by decide)
  · rw [ite_eq_right h']; rfl
private theorem jccM_r_false (s : Cpu) (cc : CondCode) (d : BitVec 32) (q : Gpr)
    (h : evalCond cc (s.flags.getD .zero) = false) : (jccM s cc d).r q = s.r q := by
  rw [jccM_r]
  by_cases h' : evalCond cc (s.flags.getD .zero) = true
  · exact absurd (h'.symm.trans h) (by decide)
  · rw [ite_eq_right h']; rfl
private theorem jccM_returned_false (s : Cpu) (cc : CondCode) (d : BitVec 32)
    (h : evalCond cc (s.flags.getD .zero) = false) : (jccM s cc d).returned = s.returned := by
  rw [jccM_returned]
  by_cases h' : evalCond cc (s.flags.getD .zero) = true
  · exact absurd (h'.symm.trans h) (by decide)
  · rw [ite_eq_right h']; rfl
private theorem shrink_ok_of_gt (s : Cpu) (pc : Nat) (h : ¬(s.pc ≤ pc)) : (shrink s pc).ok = s.ok := by
  rw [shrink_ok, ite_eq_right h]
private theorem shrink_pc_of_gt (s : Cpu) (pc : Nat) (h : ¬(s.pc ≤ pc)) : (shrink s pc).pc = s.pc := by
  rw [shrink_pc, ite_eq_right h]
private theorem shrink_r_of_gt (s : Cpu) (pc : Nat) (q : Gpr) (h : ¬(s.pc ≤ pc)) :
    (shrink s pc).r q = s.r q := by rw [shrink_r, ite_eq_right h]
private theorem shrink_returned_of_gt (s : Cpu) (pc : Nat) (h : ¬(s.pc ≤ pc)) :
    (shrink s pc).returned = s.returned := by rw [shrink_returned, ite_eq_right h]

private theorem jccM000_ok {a : Call} (hv : a.valid = true) :
    (jccM (p000 a (entry a)) .eq 0xdca).ok =
      ((p000 a (entry a)).ok && (p000 a (entry a)).flags.isSome) :=
  jccM_ok_false _ _ _ (pre000_cond_false hv)
private theorem jccM000_pc {a : Call} (hv : a.valid = true) :
    (jccM (p000 a (entry a)) .eq 0xdca).pc = 0x69 := by
  rw [jccM_pc_false _ _ _ (pre000_cond_false hv), pre000_pc]
private theorem jccM000_stack {a : Call} (hv : a.valid = true) (i : Nat) :
    (jccM (p000 a (entry a)) .eq 0xdca).stack i = (p000 a (entry a)).stack i :=
  jccM_stack_false _ _ _ _ (pre000_cond_false hv)
private theorem jccM000_r {a : Call} (hv : a.valid = true) (q : Gpr) :
    (jccM (p000 a (entry a)) .eq 0xdca).r q = (p000 a (entry a)).r q :=
  jccM_r_false _ _ _ _ (pre000_cond_false hv)
private theorem jccM000_returned {a : Call} (hv : a.valid = true) :
    (jccM (p000 a (entry a)) .eq 0xdca).returned = (p000 a (entry a)).returned :=
  jccM_returned_false _ _ _ (pre000_cond_false hv)
private theorem tick000_pc {a : Call} (hv : a.valid = true) : (tick a 0 (entry a)).pc = 0x69 := by
  rw [tick000, shrink_pc, ite_eq_right (by rw [jccM000_pc hv]; decide), jccM000_pc hv]
private theorem tick000_ok {a : Call} (hv : a.valid = true) : (tick a 0 (entry a)).ok = true := by
  rw [tick000, shrink_ok, ite_eq_right (by rw [jccM000_pc hv]; decide), jccM000_ok hv]
  rw [pre000_ok hv]; rfl
private theorem tick000_live {a : Call} (hv : a.valid = true) : (tick a 0 (entry a)).returned = none := by
  rw [tick000, shrink_returned, ite_eq_right (by rw [jccM000_pc hv]; decide), jccM000_returned hv, pre000_returned]
private theorem tick000_stack {a : Call} (hv : a.valid = true) (i : Nat) :
    (tick a 0 (entry a)).stack i = (p000 a (entry a)).stack i := by
  rw [tick000, shrink_stack, ite_eq_right (by rw [jccM000_pc hv]; decide), jccM000_stack hv]
private theorem tick000_r {a : Call} (hv : a.valid = true) (q : Gpr) :
    (tick a 0 (entry a)).r q = (p000 a (entry a)).r q := by
  rw [tick000, shrink_r, ite_eq_right (by rw [jccM000_pc hv]; decide), jccM000_r hv]

set_option maxHeartbeats 1000000

private theorem pE33_pc (a : Call) (s : Cpu) : (pE33 a s).pc = 0xe4c := by rw [pE33]; rfl
private theorem pE33_rsp (a : Call) (s : Cpu) :
    (pE33 a s).r .rsp =
      s.r .rsp + w 224 + w 8 + w 8 + w 8 + w 8 + w 8 + w 8 := by rw [pE33]; rfl
private theorem pE33_rbp (a : Call) (s : Cpu) :
    (pE33 a s).r .rbp = (s.stack (a.sp.toNat - (s.r .rsp + w 224).toNat)).getD 0 := by
  rw [pE33]; rfl
private theorem pE33_r15 (a : Call) (s : Cpu) :
    (pE33 a s).r .r15 =
      (s.stack (a.sp.toNat - (s.r .rsp + w 224 + w 8).toNat)).getD 0 := by rw [pE33]; rfl
private theorem pE33_r14 (a : Call) (s : Cpu) :
    (pE33 a s).r .r14 =
      (s.stack (a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8).toNat)).getD 0 := by rw [pE33]; rfl
private theorem pE33_r13 (a : Call) (s : Cpu) :
    (pE33 a s).r .r13 =
      (s.stack (a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8).toNat)).getD 0 := by rw [pE33]; rfl
private theorem pE33_r12 (a : Call) (s : Cpu) :
    (pE33 a s).r .r12 =
      (s.stack (a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8 + w 8).toNat)).getD 0 := by
  rw [pE33]; rfl
private theorem pE33_rbx (a : Call) (s : Cpu) :
    (pE33 a s).r .rbx =
      (s.stack (a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8 + w 8 + w 8).toNat)).getD 0 := by
  rw [pE33]; rfl
private theorem pE33_ok_eq (a : Call) (s : Cpu) :
    (pE33 a s).ok =
      (s.ok && (inFrame a s 0xb0 && (s.stack 224).isSome)
        && (8 ≤ a.sp.toNat - (s.r .rsp + w 224).toNat &&
            a.sp.toNat - (s.r .rsp + w 224).toNat ≤ 48 &&
            (a.sp.toNat - (s.r .rsp + w 224).toNat) % 8 == 0 &&
            (s.stack (a.sp.toNat - (s.r .rsp + w 224).toNat)).isSome)
        && (8 ≤ a.sp.toNat - (s.r .rsp + w 224 + w 8).toNat &&
            a.sp.toNat - (s.r .rsp + w 224 + w 8).toNat ≤ 48 &&
            (a.sp.toNat - (s.r .rsp + w 224 + w 8).toNat) % 8 == 0 &&
            (s.stack (a.sp.toNat - (s.r .rsp + w 224 + w 8).toNat)).isSome)
        && (8 ≤ a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8).toNat &&
            a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8).toNat ≤ 48 &&
            (a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8).toNat) % 8 == 0 &&
            (s.stack (a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8).toNat)).isSome)
        && (8 ≤ a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8).toNat &&
            a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8).toNat ≤ 48 &&
            (a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8).toNat) % 8 == 0 &&
            (s.stack (a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8).toNat)).isSome)
        && (8 ≤ a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8 + w 8).toNat &&
            a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8 + w 8).toNat ≤ 48 &&
            (a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8 + w 8).toNat) % 8 == 0 &&
            (s.stack (a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8 + w 8).toNat)).isSome)
        && (8 ≤ a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8 + w 8 + w 8).toNat &&
            a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8 + w 8 + w 8).toNat ≤ 48 &&
            (a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8 + w 8 + w 8).toNat) % 8 == 0 &&
            (s.stack (a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8 + w 8 + w 8).toNat)).isSome)) := by
  rw [pE33]; rfl

private theorem pE33_ok {a : Call} (hv : a.valid = true) {s : Cpu} (hs : ExitReady a s) :
    (pE33 a s).ok = true := by
  have h := facts hv
  have hsp : s.r .rsp = a.sp - 272 := hs.sp
  have hsp272 : 272 ≤ a.sp.toNat := h.sp
  have hd1 : a.sp.toNat - (s.r .rsp + w 224).toNat = 48 := by rw [hsp]; bv_omega
  have hd2 : a.sp.toNat - (s.r .rsp + w 224 + w 8).toNat = 40 := by rw [hsp]; bv_omega
  have hd3 : a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8).toNat = 32 := by rw [hsp]; bv_omega
  have hd4 : a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8).toNat = 24 := by rw [hsp]; bv_omega
  have hd5 : a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8 + w 8).toNat = 16 := by
    rw [hsp]; bv_omega
  have hd6 : a.sp.toNat - (s.r .rsp + w 224 + w 8 + w 8 + w 8 + w 8 + w 8).toNat = 8 := by
    rw [hsp]; bv_omega
  have hi : inFrame a s 0xb0 = true := by
    rw [inFrame]
    show ((s.r .rbp == a.sp - 48) && (s.r .rsp == a.sp - 272) &&
      8 ≤ 0xb0 && 0xb0 ≤ 224 && 0xb0 % 8 == 0) = true
    rw [hs.bp, hs.sp, beq_self_eq_true, beq_self_eq_true]
    rfl
  have hscore : (s.stack 224).isSome = true := hs.score
  rw [pE33_ok_eq, hs.ok, hd1, hd2, hd3, hd4, hd5, hd6, hi, hscore, hs.rbp, hs.r15, hs.r14,
    hs.r13, hs.r12, hs.bx]
  rfl

private theorem ret_ok {a : Call} (hv : a.valid = true) {s : Cpu} (hs : ExitReady a s) :
    (retM a (pE33 a s)).ok = true := by
  rw [retM]
  show ((pE33 a s).ok && ((pE33 a s).r .rsp == a.sp)) = true
  rw [pE33_ok hv hs]
  have : (pE33 a s).r .rsp = a.sp := by
    rw [pE33_rsp, hs.sp]; bv_omega
  rw [this, beq_self_eq_true]
  rfl

private theorem retM_pc (a : Call) (s : Cpu) : (retM a s).pc = s.pc := by rw [retM]; rfl

private theorem tickE33_ok {a : Call} (hv : a.valid = true) {s : Cpu} (hs : ExitReady a s) :
    (tick a 0xe33 s).ok = true := by
  rw [tickE33, shrink_ok_of_gt _ _ (by rw [retM_pc, pE33_pc]; decide), ret_ok hv hs]

private theorem retM_rsp (a : Call) (s : Cpu) : (retM a s).r .rsp = s.r .rsp + w 8 := by
  rw [retM]; rfl
private theorem retM_r (a : Call) (s : Cpu) (q : Gpr) (h : q ≠ .rsp) :
    (retM a s).r q = s.r q := by
  rw [retM]
  show (updateReg s.r .rsp (s.r .rsp + w 8)) q = s.r q
  exact updateReg_ne s.r (s.r .rsp + w 8) h
private theorem retM_returned (a : Call) (s : Cpu) :
    (retM a s).returned = some (readMem64Le a.stackMem0 (s.r .rsp)) := by rw [retM]

private theorem pE33_rbp_val {a : Call} (hv : a.valid = true) {s : Cpu} (hs : ExitReady a s) :
    (pE33 a s).r .rbp = a.regs .rbp := by
  have h272 : 272 ≤ a.sp.toNat := (facts hv).sp
  have hd : a.sp.toNat - ((a.sp - 272) + w 224).toNat = 48 := by bv_omega
  simp only [pE33_rbp, hs.sp, hd, hs.rbp, Option.getD_some]
private theorem pE33_r15_val {a : Call} (hv : a.valid = true) {s : Cpu} (hs : ExitReady a s) :
    (pE33 a s).r .r15 = a.regs .r15 := by
  have h272 : 272 ≤ a.sp.toNat := (facts hv).sp
  have hd : a.sp.toNat - ((a.sp - 272) + w 224 + w 8).toNat = 40 := by bv_omega
  simp only [pE33_r15, hs.sp, hd, hs.r15, Option.getD_some]
private theorem pE33_r14_val {a : Call} (hv : a.valid = true) {s : Cpu} (hs : ExitReady a s) :
    (pE33 a s).r .r14 = a.regs .r14 := by
  have h272 : 272 ≤ a.sp.toNat := (facts hv).sp
  have hd : a.sp.toNat - ((a.sp - 272) + w 224 + w 8 + w 8).toNat = 32 := by bv_omega
  simp only [pE33_r14, hs.sp, hd, hs.r14, Option.getD_some]
private theorem pE33_r13_val {a : Call} (hv : a.valid = true) {s : Cpu} (hs : ExitReady a s) :
    (pE33 a s).r .r13 = a.regs .r13 := by
  have h272 : 272 ≤ a.sp.toNat := (facts hv).sp
  have hd : a.sp.toNat - ((a.sp - 272) + w 224 + w 8 + w 8 + w 8).toNat = 24 := by bv_omega
  simp only [pE33_r13, hs.sp, hd, hs.r13, Option.getD_some]
private theorem pE33_r12_val {a : Call} (hv : a.valid = true) {s : Cpu} (hs : ExitReady a s) :
    (pE33 a s).r .r12 = a.regs .r12 := by
  have h272 : 272 ≤ a.sp.toNat := (facts hv).sp
  have hd : a.sp.toNat - ((a.sp - 272) + w 224 + w 8 + w 8 + w 8 + w 8).toNat = 16 := by bv_omega
  simp only [pE33_r12, hs.sp, hd, hs.r12, Option.getD_some]
private theorem pE33_rbx_val {a : Call} (hv : a.valid = true) {s : Cpu} (hs : ExitReady a s) :
    (pE33 a s).r .rbx = a.regs .rbx := by
  have h272 : 272 ≤ a.sp.toNat := (facts hv).sp
  have hd : a.sp.toNat - ((a.sp - 272) + w 224 + w 8 + w 8 + w 8 + w 8 + w 8).toNat = 8 := by
    bv_omega
  simp only [pE33_rbx, hs.sp, hd, hs.bx, Option.getD_some]
private theorem pE33_rsp_val {a : Call} (hv : a.valid = true) {s : Cpu} (hs : ExitReady a s) :
    (pE33 a s).r .rsp = a.sp := by
  have h272 : 272 ≤ a.sp.toNat := (facts hv).sp
  have hd : a.sp - 272 + w 224 + w 8 + w 8 + w 8 + w 8 + w 8 + w 8 = (a.sp : W) := by bv_omega
  simp only [pE33_rsp, hs.sp, hd]
private theorem tickE33_pc {a : Call} {s : Cpu} :
    (tick a 0xe33 s).pc = 0xe4c := by
  rw [tickE33, shrink_pc_of_gt _ _ (by rw [retM_pc, pE33_pc]; decide), retM_pc, pE33_pc]
private theorem tickE33_rsp {a : Call} {s : Cpu} :
    (tick a 0xe33 s).r .rsp = (pE33 a s).r .rsp + w 8 := by
  rw [tickE33, shrink_r_of_gt _ _ _ (by rw [retM_pc, pE33_pc]; decide), retM_rsp]
private theorem tickE33_returned {a : Call} {s : Cpu} :
    (tick a 0xe33 s).returned = some (readMem64Le a.stackMem0 ((pE33 a s).r .rsp)) := by
  rw [tickE33, shrink_returned_of_gt _ _ (by rw [retM_pc, pE33_pc]; decide), retM_returned]
private theorem tickE33_r {a : Call} {s : Cpu}
    (q : Gpr) (hq : q ≠ .rsp) :
    (tick a 0xe33 s).r q = (pE33 a s).r q := by
  rw [tickE33, shrink_r_of_gt _ _ _ (by rw [retM_pc, pE33_pc]; decide), retM_r _ _ q hq]

private theorem advE33 {a : Call} (hv : a.valid = true) {s : Cpu} (hs : ExitReady a s) :
    advance a s = some (tick a 0xe33 s) := by
  have hok := tickE33_ok hv hs
  have hcond : (s.ok && s.returned.isNone && (tick a 0xe33 s).ok) = true := by
    rw [hs.ok, hs.live, hok]; rfl
  simp only [advance, hs.pc, hcond, ite_true]

private theorem restoredE33 {a : Call} (hv : a.valid = true) {s : Cpu} (hs : ExitReady a s) :
    restored a (tick a 0xe33 s) = true := by
  have h272 : 272 ≤ a.sp.toNat := (facts hv).sp
  have hrbp : (tick a 0xe33 s).r .rbp = a.regs .rbp := by
    rw [tickE33_r (a := a) (s := s) .rbp (by decide), pE33_rbp_val hv hs]
  have hr15 : (tick a 0xe33 s).r .r15 = a.regs .r15 := by
    rw [tickE33_r (a := a) (s := s) .r15 (by decide), pE33_r15_val hv hs]
  have hr14 : (tick a 0xe33 s).r .r14 = a.regs .r14 := by
    rw [tickE33_r (a := a) (s := s) .r14 (by decide), pE33_r14_val hv hs]
  have hr13 : (tick a 0xe33 s).r .r13 = a.regs .r13 := by
    rw [tickE33_r (a := a) (s := s) .r13 (by decide), pE33_r13_val hv hs]
  have hr12 : (tick a 0xe33 s).r .r12 = a.regs .r12 := by
    rw [tickE33_r (a := a) (s := s) .r12 (by decide), pE33_r12_val hv hs]
  have hrbx : (tick a 0xe33 s).r .rbx = a.regs .rbx := by
    rw [tickE33_r (a := a) (s := s) .rbx (by decide), pE33_rbx_val hv hs]
  have hrsp : (tick a 0xe33 s).r .rsp = a.sp + 8 := by
    rw [tickE33_rsp (a := a) (s := s), pE33_rsp_val hv hs]; bv_omega
  have hret : (tick a 0xe33 s).returned = some (readMem64Le a.stackMem0 a.sp) := by
    rw [tickE33_returned (a := a) (s := s), pE33_rsp_val hv hs]
  have hpc : (tick a 0xe33 s).pc = 3660 := by
    rw [tickE33_pc (a := a) (s := s)]
  simp only [restored, tickE33_ok hv hs, hpc, hret, hrsp, hrbx, hrbp, hr12, hr13, hr14, hr15,
    beq_self_eq_true, Bool.and_true]

theorem exitLaw {a : Call} (hv : a.valid = true) : ExitLaw a := by
  intro s hs
  exact ⟨tick a 0xe33 s, advE33 hv hs, restoredE33 hv hs⟩
end

private structure Saved (a : Call) (s : Cpu) : Prop where
  ok : s.ok = true
  live : s.returned = none
  sp : s.r .rsp = a.sp - 272
  bp : s.r .rbp = a.sp - 48
  bx : s.stack 8 = some (a.regs .rbx)
  r12 : s.stack 16 = some (a.regs .r12)
  r13 : s.stack 24 = some (a.regs .r13)
  r14 : s.stack 32 = some (a.regs .r14)
  r15 : s.stack 40 = some (a.regs .r15)
  rbp : s.stack 48 = some (a.regs .rbp)
  size : s.scratch.size = a.space
  m : Has s 0x98 (w a.m)
  n : Has s 0xb8 (w a.n)
  ctx : s.r .rdi = a.ctx
  io : s.r .rsi = a.io

private theorem advanceHere {a : Call} {s t : Cpu} {pc : Nat} (ok : s.ok = true)
    (live : s.returned = none) (pos : s.pc = pc) (eq : tick a pc s = t) (good : t.ok = true) :
    advance a s = some t := by simp [advance,pos,eq,ok,live,good]

private def branch69 (a : Call) (s : Cpu) (pc : Nat) : Cpu :=
  {s with pc := pc
          flags := some (flagsOfSub (s.slot 0x98) 0)
          ok := s.ok && (inFrame a s 0x98 && (s.stack (48+0x98)).isSome) && true}

private def ne69 (s : Cpu) := evalCond .ne (flagsOfSub (s.slot 0x98) 0)

private theorem cmp69 (a : Call) (s : Cpu) : tick a 0x69 s =
    shrink (if ne69 s then branch69 a s 0x86 else branch69 a s 0x73) 0x69 := by rfl

private theorem next69 {a : Call} {s : Cpu} (hv : a.valid = true) (hs : Saved a s) (pc : s.pc = 0x69) :
    ∃ t, advance a s = some t ∧ Saved a t ∧ t.pc = if a.m = 0 then 0x73 else 0x86 := by
  let t := branch69 a s (if a.m = 0 then 0x73 else 0x86)
  have small : a.m < 2^64 := by have h := facts hv;have := h.mn;have := h.nB;omega
  have cond : ne69 s = decide (a.m ≠ 0) := by
    rw [Bool.eq_iff_iff];simp [ne69,evalCond,flagsOfSub,hs.m.val,← BitVec.toNat_inj,w_toNat small]
  have eq : tick a 0x69 s = t := by
    rw [cmp69,cond];unfold t;by_cases h : a.m = 0 <;> simp only [h,ne_eq,not_true_eq_false,decide_false,
      not_false_eq_true,decide_true,Bool.false_eq_true,↓reduceIte] <;> rfl
  have ok : t.ok = true := by
    simp [t,branch69,hs.ok,inFrame,hs.bp,hs.sp,show s.stack (48+0x98) = _ from hs.m]
  exact ⟨t,advanceHere hs.ok hs.live pc eq ok,{hs with ok := ok},rfl⟩

private theorem exit73 {a : Call} {s : Cpu} (hs : Saved a s) (pc : s.pc = 0x73) :
    ∃ t, advance a s = some t ∧ ExitReady a t := by
  let t := tick a 0x73 s
  have ok : t.ok = (s.ok && (inFrame a s 0xb8 && (s.stack (48+0xb8)).isSome) && inFrame a s 0xb0) := by rfl
  have good : t.ok = true := by
    rw [ok];simp [hs.ok,inFrame,hs.bp,hs.sp,show s.stack (48+0xb8) = _ from hs.n]
  exact ⟨t,advanceHere hs.ok hs.live pc rfl good,
    ⟨good,hs.live,hs.sp,hs.bp,hs.bx,hs.r12,hs.r13,hs.r14,hs.r15,hs.rbp,rfl,rfl⟩⟩

private def xm (s : Cpu) := s.slot 0x98 - 1
private def units (s : Cpu) := xm s >>> 6
private def initBase (s : Cpu) := s.r .rdi + 16
private def xOff (a : Call) (s : Cpu) := loadHeap a s (s.r .rdi) false
private def yOff (a : Call) (s : Cpu) := loadHeap a s (s.r .rdi + 8) false

private theorem p86ok (a : Call) (s : Cpu) : (p086 a s).ok =
    (s.ok && (xOff a s).isSome && (yOff a s).isSome && inFrame a s 0x68 && inFrame a s 0x50 &&
      (inFrame a s 0x98 && (s.stack (48+0x98)).isSome) && inFrame a s 0xd8 &&
      (inFrame a s 0xd8 && true) && inFrame a s 0xa8 && (inFrame a s 0xa8 && true) &&
      inFrame a s 0xd0 && (inFrame a s 0x50 && true) && inFrame a s 0x78 &&
      (inFrame a s 0x98 && (s.stack (48+0x98)).isSome)) := by rfl

private theorem offsets {a : Call} {s : Cpu} (hv : a.valid = true) (hs : Saved a s) :
    xOff a s = some (w a.xo) ∧ yOff a s = some (w a.yo) := by
  have bound := (facts hv).ctxB
  have sum : (a.ctx + 8).toNat = a.ctx.toNat + 8 := by
    rw [BitVec.toNat_add,show (8:W).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
  unfold xOff yOff;rw [hs.ctx];unfold loadHeap;rw [sum];simp [w]

private theorem setupOk {a : Call} {s : Cpu} (hv : a.valid = true) (hs : Saved a s) :
    (p086 a s).ok = true := by
  obtain ⟨x,y⟩ := offsets hv hs
  rw [p86ok];simp [x,y,hs.ok,inFrame,hs.bp,hs.sp,show s.stack (48+0x98) = _ from hs.m]

private theorem extent86 {a : Call} {s : Cpu} (hv : a.valid = true) (hm : 0 < a.m) (hs : Saved a s) :
    xm s = w (a.m-1) ∧ units s = w (a.blocks-1) ∧ units s + 1 = w a.blocks := by
  have sm : a.m < 2^64 := by have h := facts hv;have := h.mn;have := h.nB;omega
  have m : xm s = w (a.m-1) := by
    rw [xm,hs.m.val];apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub,w_toNat sm,w_toNat (by omega),show (1 : W).toNat = 1 from rfl];omega
  have u : units s = w (a.blocks-1) := by
    rw [units,m];apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,w_toNat (by omega),w_toNat (by unfold Call.blocks;omega)]
    rfl
  refine ⟨m,u,?_⟩
  rw [u,show (1 : W) = w 1 from rfl,← BitVec.ofNat_add];rfl

private theorem setupFrame {a : Call} {s : Cpu} (hv : a.valid = true) (hm : 0 < a.m) (hs : Saved a s) :
    Frame a (p086 a s) ∧ Has (p086 a s) 0x78 a.base ∧ (p086 a s).r .rbx = a.xptr := by
  obtain ⟨x,y⟩ := offsets hv hs
  obtain ⟨m,u,c⟩ := extent86 hv hm hs
  have base : initBase s = a.base := by rw [initBase,hs.ctx];rfl
  have dst : Has (p086 a s) 0x78 (initBase s) := by unfold Has;rfl
  have xb : (p086 a s).r .rbx = s.r .rsi + (xOff a s).getD 0 := by rfl
  have yp : Has (p086 a s) 0x68 (s.r .rsi + (yOff a s).getD 0) := by unfold Has;rfl
  have prev : Has (p086 a s) 0xd8 (xm s) := by unfold Has;rfl
  have whole : Has (p086 a s) 0xa8 (units s) := by unfold Has;rfl
  have count : Has (p086 a s) 0xd0 (units s + 1) := by unfold Has;rfl
  have bp : Has (p086 a s) 0x50 (initBase s) := by unfold Has;rfl
  rw [base] at dst bp
  rw [m] at prev;rw [u] at whole;rw [c] at count
  rw [x,hs.io] at xb;rw [y,hs.io] at yp
  exact ⟨⟨setupOk hv hs,hs.live,hs.sp,hs.bp,hs.bx,hs.r12,hs.r13,hs.r14,hs.r15,hs.rbp,
    hs.size,hs.m,hs.n,prev,whole,count,bp,yp⟩,dst,xb⟩

private def after86 (s : Cpu) (pc : Nat) := {s with pc := pc, ok := s.ok && s.flags.isSome}

private theorem jump86 (s : Cpu) (pc : s.pc = 0xf2) : shrink (jccM s .ugt 0x118) 0x86 =
    after86 s (if evalCond .ugt (s.flags.getD .zero) then 0x20a else 0xf2) := by
  cases s;cases pc;unfold jccM;split <;> rfl

private theorem setup86 {a : Call} {s : Cpu} (hv : a.valid = true) (hm : 0 < a.m)
    (hs : Saved a s) (pc : s.pc = 0x86) : ∃ t, Gap a 1 s t ∧ Start a t := by
  obtain ⟨fr,dst,xb⟩ := setupFrame hv hm hs
  let z := p086 a s
  let t := after86 z (if a.m ≤ 3 then 0xf2 else 0x20a)
  have small : a.m < 2^64 := by have h := facts hv;have := h.mn;have := h.nB;omega
  have flags : z.flags = some (flagsOfSub (s.slot 0x98) 3) := by rfl
  have cond : evalCond .ugt (z.flags.getD .zero) = decide (3 < a.m) := by
    rw [flags,hs.m.val];change evalCond .ugt (flagsOfSub (w a.m) 3) = _
    rw [ugt_decide,w_toNat small];rfl
  have eq : tick a 0x86 s = t := by
    rw [tick086,jump86 z rfl,cond];unfold t
    by_cases c : a.m ≤ 3
    · rw [ite_eq_right (by simp;omega),ite_eq_left c]
    · rw [ite_eq_left (by simp;omega),ite_eq_right c]
  have ok : t.ok = true := by unfold t after86;rw [fr.ok,flags];rfl
  exact ⟨t,.quiet (by rw [pc];rfl) (advanceHere hs.ok hs.live pc eq ok),{fr with ok := ok},dst,xb,rfl⟩

private theorem prologue {a : Call} (hv : a.valid = true) :
    ∃ s, advance a (entry a) = some s ∧ Saved a s ∧ s.pc = 0x69 := by
  let s := tick a 0 (entry a)
  have ok : s.ok = true := tick000_ok hv
  have size : s.scratch.size = a.space := by
    have eq : s.scratch = (entry a).scratch := by
      unfold s;rw [tick000];unfold shrink;split <;> unfold jccM <;>
        rw [pre000_cond_false hv] <;> rfl
    rw [eq];simp [entry]
  refine ⟨s,advanceHere rfl rfl (pc := 0) rfl rfl ok,⟨ok,tick000_live hv,?_,?_,?_,?_,?_,?_,?_,?_,size,?_,?_,?_,?_⟩,tick000_pc hv⟩
  · rw [tick000_r hv,pre000_rsp,chainrsp]
  · rw [tick000_r hv,pre000_rbp,chain48]
  · rw [tick000_stack hv];exact pre000_stack8 hv
  · rw [tick000_stack hv];exact pre000_stack16 hv
  · rw [tick000_stack hv];exact pre000_stack24 hv
  · rw [tick000_stack hv];exact pre000_stack32 hv
  · rw [tick000_stack hv];exact pre000_stack40 hv
  · rw [tick000_stack hv];exact pre000_stack48 hv
  · unfold Has;rw [tick000_stack hv,← regM hv];exact pre000_stack200 a
  · unfold Has;rw [tick000_stack hv,← regN hv];exact pre000_stack232 a
  · rw [tick000_r hv];rfl
  · rw [tick000_r hv];rfl

theorem enter {a : Call} (hv : a.valid = true) (hm : 0 < a.m) :
    ∃ t, Gap a 3 (entry a) t ∧ Start a t := by
  obtain ⟨s,step,hs,pc⟩ := prologue hv
  obtain ⟨z,step',hz,pz⟩ := next69 hv hs pc
  rw [ite_eq_right (by omega)] at pz
  obtain ⟨t,g,ht⟩ := setup86 hv hm hz pz
  have beginPath : Gap a 1 (entry a) s := .quiet rfl step
  have nextPath : Gap a 1 s z := .quiet (by rw [pc];rfl) step'
  exact ⟨t,(beginPath.cat nextPath).cat g,ht⟩

theorem empty_complete {a : Call} (hv : a.valid = true) (hm : a.m = 0) {f : Nat} (hf : 4 ≤ f) :
    ∃ t, check a f = some t ∧ runMachine a 4 (entry a) = some t := by
  obtain ⟨s,st,hs,pc⟩ := prologue hv
  obtain ⟨z,sz,hz,pz⟩ := next69 hv hs pc
  rw [ite_eq_left hm] at pz
  obtain ⟨u,zu,hu⟩ := exit73 hz pz
  obtain ⟨t,ut,good⟩ := exitLaw hv u hu
  have found : seek a (· == 0x73) f (entry a) = some z := by
    obtain ⟨k,rfl⟩ : ∃ k, f = k+3 := ⟨f-3,by omega⟩
    have p : (entry a).pc = 0 := rfl
    simp only [seek,p,st,Option.bind_some,pc,sz,pz];rfl
  have eq : a.x = [] := List.eq_nil_of_length_eq_zero ((xlen hv).trans hm)
  have run : execute a f = some t := by
    simp [execute,eq,found,hz.n.val,ylen hv,w,finish,pz,zu,hu.pc,ut]
  have returned : t.returned.isSome = true := by
    simp only [restored,Bool.and_eq_true_iff,beq_iff_eq] at good
    rw [good.1.1.1.1.1.1.1.2];rfl
  refine ⟨t,by simp [check,hv,run,good],?_⟩
  have live : (entry a).returned = none := rfl
  simp [runMachine,live,st,hs.live,sz,hz.live,zu,hu.live,ut,returned]

end NobleByteLev.Blocks.Native
