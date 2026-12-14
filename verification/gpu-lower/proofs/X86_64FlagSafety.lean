import X86_64RegAllocSem
import X86_64RegAllocLinkedSem
import X86_64CallLinkSem
import X86_64StoreWorldSem

/-!
# Pre-Step Check 1: Stale-Flag Safety & Strict Flag-Clearing Equivalence (`X86_64FlagSafety`)

Pure Lean 4.35 formal proof (`0 sorryAx`, `0` native `bv_decide`/`native_decide` axioms —
strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`) proving that every retained
validator-backed x86-64 route whose step semantics keeps flags unchanged across arithmetic,
multiplication, shifts, increment, or `bswap16` (`rol r16, 8`) is **sound and equivalent to
strict flag-clearing semantics** on EVERY accepted machine-code image.
-/

set_option autoImplicit false

namespace X86_64FlagSafety

/-! ============================================================================
    SECTION 1: `X86_64RegAllocSem` — Strict Flag-Clearing Equivalence
    ============================================================================ -/

section RegAlloc

open X86_64RegAllocSem

/-- Instructions in `X86_64RegAllocSem.X86Inst` that modify or clobber RFLAGS on real x86-64
hardware (treated conservatively as clearing `flags := none`, including `xorSelf32`). -/
def flagClobberingRA : X86Inst → Bool
  | .aluRR _ _ _      => true
  | .aluRI8 _ _ _     => true
  | .aluRI32 _ _ _    => true
  | .imulRR _ _       => true
  | .shiftCl _ _      => true
  | .shiftImm8 _ _ _  => true
  | .incReg _         => true
  | .xorSelf32 _      => true
  | _                 => false

/-- Instructions in `X86Inst` that define architectural RFLAGS for subsequent consumers. -/
def flagDefiningRA : X86Inst → Bool
  | .cmpRR _ _    => true
  | .cmpRI8 _ _   => true
  | .cmpRI32 _ _  => true
  | .testSelf _   => true
  | _             => false

/-- Instructions in `X86Inst` that read RFLAGS. -/
def flagConsumingRA : X86Inst → Bool
  | .setccAl _    => true
  | .jccRel32 _ _ => true
  | _             => false

/-- Instructions in `X86Inst` that neither read nor modify RFLAGS on real x86-64 hardware. -/
def flagPreservingRA : X86Inst → Bool
  | .pushReg _         => true
  | .popReg _          => true
  | .movRR _ _         => true
  | .movImm64 _ _      => true
  | .movImm32Z _ _     => true
  | .movImm32S _ _     => true
  | .movzxAl _         => true
  | .loadSpill _ _     => true
  | .storeSpill _ _    => true
  | .loadMemIdx _ _ _  => true
  | .storeMemIdx _ _ _ => true
  | .jmpRel32 _        => true
  | .ret               => true
  | _                  => false

/-- Every `X86Inst` belongs to exactly one of the four flag classes. -/
theorem ra_flag_class_partition (inst : X86Inst) :
    (flagClobberingRA inst = true ∧ flagDefiningRA inst = false ∧
     flagConsumingRA inst = false ∧ flagPreservingRA inst = false) ∨
    (flagClobberingRA inst = false ∧ flagDefiningRA inst = true ∧
     flagConsumingRA inst = false ∧ flagPreservingRA inst = false) ∨
    (flagClobberingRA inst = false ∧ flagDefiningRA inst = false ∧
     flagConsumingRA inst = true ∧ flagPreservingRA inst = false) ∨
    (flagClobberingRA inst = false ∧ flagDefiningRA inst = false ∧
     flagConsumingRA inst = false ∧ flagPreservingRA inst = true) := by
  cases inst <;>
    first
    | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))

/-- Strict flag-clearing architectural state for `X86_64RegAllocSem`: `flags = none` means
RFLAGS are clobbered/uninitialized and any subsequent flag read MUST fail closed (`none`). -/
structure StrictRAState where
  regs   : RegFile
  flags  : Option X86Flags
  pc     : Nat
  mem    : Mem
  halted : Bool
  steps  : Nat

/-- Strict single-instruction step semantics:
- Every `flagClobberingRA` instruction sets `flags := none`.
- Every `flagDefiningRA` instruction sets `flags := some (...)`.
- Every `flagConsumingRA` instruction fails closed (`none`) when `st.flags = none`.
- Every `flagPreservingRA` instruction leaves `st.flags` unchanged. -/
def stepInstStrictFlags (inst : X86Inst) (nextPc : Nat) (st : StrictRAState) :
    Option StrictRAState :=
  match inst with
  | .pushReg r =>
    let newRsp := st.regs .rsp - 8#64
    let newMem := writeMem64Le st.mem newRsp (st.regs r)
    some { st with regs := updateReg st.regs .rsp newRsp, mem := newMem, pc := nextPc, steps := st.steps + 1 }
  | .popReg r =>
    let oldRsp := st.regs .rsp
    let v := readMem64Le st.mem oldRsp
    let regs1 := updateReg st.regs .rsp (oldRsp + 8#64)
    let regs2 := updateReg regs1 r v
    some { st with regs := regs2, pc := nextPc, steps := st.steps + 1 }
  | .movRR dst src =>
    some { st with regs := updateReg st.regs dst (st.regs src), pc := nextPc, steps := st.steps + 1 }
  | .movImm64 dst imm =>
    some { st with regs := updateReg st.regs dst imm, pc := nextPc, steps := st.steps + 1 }
  | .movImm32Z dst imm =>
    some { st with regs := updateReg st.regs dst (BitVec.zeroExtend 64 imm), pc := nextPc, steps := st.steps + 1 }
  | .movImm32S dst imm =>
    some { st with regs := updateReg st.regs dst (BitVec.signExtend 64 imm), pc := nextPc, steps := st.steps + 1 }
  | .xorSelf32 dst =>
    some { st with regs := updateReg st.regs dst 0#64, flags := none, pc := nextPc, steps := st.steps + 1 }
  | .aluRR op dst src =>
    let res := evalAluOp op (st.regs dst) (st.regs src)
    some { st with regs := updateReg st.regs dst res, flags := none, pc := nextPc, steps := st.steps + 1 }
  | .aluRI8 op dst imm8 =>
    let res := evalAluOp op (st.regs dst) (BitVec.signExtend 64 imm8)
    some { st with regs := updateReg st.regs dst res, flags := none, pc := nextPc, steps := st.steps + 1 }
  | .aluRI32 op dst imm32 =>
    let res := evalAluOp op (st.regs dst) (BitVec.signExtend 64 imm32)
    some { st with regs := updateReg st.regs dst res, flags := none, pc := nextPc, steps := st.steps + 1 }
  | .imulRR dst src =>
    let res := st.regs dst * st.regs src
    some { st with regs := updateReg st.regs dst res, flags := none, pc := nextPc, steps := st.steps + 1 }
  | .shiftCl op dst =>
    let res := evalShiftOp op (st.regs dst) (st.regs .rcx).toNat
    some { st with regs := updateReg st.regs dst res, flags := none, pc := nextPc, steps := st.steps + 1 }
  | .shiftImm8 op dst shamt =>
    let res := evalShiftOp op (st.regs dst) shamt.toNat
    some { st with regs := updateReg st.regs dst res, flags := none, pc := nextPc, steps := st.steps + 1 }
  | .cmpRR lhs rhs =>
    some { st with flags := some (flagsOfSub (st.regs lhs) (st.regs rhs)), pc := nextPc, steps := st.steps + 1 }
  | .cmpRI8 lhs imm8 =>
    some { st with flags := some (flagsOfSub (st.regs lhs) (BitVec.signExtend 64 imm8)), pc := nextPc, steps := st.steps + 1 }
  | .cmpRI32 lhs imm32 =>
    some { st with flags := some (flagsOfSub (st.regs lhs) (BitVec.signExtend 64 imm32)), pc := nextPc, steps := st.steps + 1 }
  | .testSelf r =>
    some { st with flags := some (flagsOfTest (st.regs r)), pc := nextPc, steps := st.steps + 1 }
  | .incReg r =>
    some { st with regs := updateReg st.regs r (st.regs r + 1#64), flags := none, pc := nextPc, steps := st.steps + 1 }
  | .setccAl cc =>
    match st.flags with
    | none => none
    | some fl =>
      let v : BitVec 64 := if evalCond cc fl then 1#64 else 0#64
      let newRax := ((st.regs .rax >>> 8) <<< 8) ||| v
      some { st with regs := updateReg st.regs .rax newRax, pc := nextPc, steps := st.steps + 1 }
  | .movzxAl dst =>
    let lo8 := BitVec.zeroExtend 64 ((st.regs .rax).extractLsb' 0 8)
    some { st with regs := updateReg st.regs dst lo8, pc := nextPc, steps := st.steps + 1 }
  | .loadSpill dst disp8 =>
    let addr := st.regs .rbp - BitVec.ofNat 64 disp8.toNat
    let v := readMem64Le st.mem addr
    some { st with regs := updateReg st.regs dst v, pc := nextPc, steps := st.steps + 1 }
  | .storeSpill disp8 src =>
    let addr := st.regs .rbp - BitVec.ofNat 64 disp8.toNat
    let newMem := writeMem64Le st.mem addr (st.regs src)
    some { st with mem := newMem, pc := nextPc, steps := st.steps + 1 }
  | .loadMemIdx dst base idx =>
    let addr := st.regs base + st.regs idx
    let v := readMem64Le st.mem addr
    some { st with regs := updateReg st.regs dst v, pc := nextPc, steps := st.steps + 1 }
  | .storeMemIdx base idx src =>
    let addr := st.regs base + st.regs idx
    let newMem := writeMem64Le st.mem addr (st.regs src)
    some { st with mem := newMem, pc := nextPc, steps := st.steps + 1 }
  | .jccRel32 cc rel32 =>
    match st.flags with
    | none => none
    | some fl =>
      if evalCond cc fl then
        match applyRel32 nextPc rel32 with
        | some tgt => some { st with pc := tgt, steps := st.steps + 1 }
        | none => none
      else
        some { st with pc := nextPc, steps := st.steps + 1 }
  | .jmpRel32 rel32 =>
    match applyRel32 nextPc rel32 with
    | some tgt => some { st with pc := tgt, steps := st.steps + 1 }
    | none => none
  | .ret =>
    some { st with halted := true, pc := nextPc, steps := st.steps + 1 }

/-- Fuel-bounded execution under strict flag-clearing semantics. -/
def execX86StrictFlags (code : List UInt8) : Nat → StrictRAState → Option StrictRAState
  | 0, st => some st
  | fuel + 1, st =>
    if st.halted then some st
    else
      match decodeAt code st.pc with
      | some (inst, nextPc) =>
        match stepInstStrictFlags inst nextPc st with
        | some st' => execX86StrictFlags code fuel st'
        | none => none
      | none => none

/-- Architectural agreement (ignoring flags) between `RegAllocState` and `StrictRAState`. -/
def raStatesAgree (st : RegAllocState) (stS : StrictRAState) : Prop :=
  st.regs = stS.regs ∧ st.mem = stS.mem ∧ st.pc = stS.pc ∧
  st.halted = stS.halted ∧ st.steps = stS.steps

/-- General 2-state flag-safety CFG invariant for `X86_64RegAllocSem` machine code:
- At any `SafePC pc`, `pc` decodes to a non-flag-consuming instruction.
- At any `LivePC pc`, `pc` decodes to a non-flag-clobbering instruction (allowing arbitrary
  flag-preserving instructions such as `mov`/`load`/`store` between `cmp`/`test` and `jcc`/`setcc`). -/
structure FlagSafeCfgRA (code : List UInt8) (SafePC LivePC : Nat → Prop) : Prop where
  safe_step : ∀ pc, SafePC pc →
    ∃ inst nextPc, decodeAt code pc = some (inst, nextPc) ∧
      flagConsumingRA inst = false ∧
      (if flagDefiningRA inst then LivePC nextPc ∨ SafePC nextPc
       else match inst with
         | .ret => True
         | .jmpRel32 rel => ∀ tgt, applyRel32 nextPc rel = some tgt → SafePC tgt
         | _ => SafePC nextPc)
  live_step : ∀ pc, LivePC pc →
    ∃ inst nextPc, decodeAt code pc = some (inst, nextPc) ∧
      flagClobberingRA inst = false ∧
      (match inst with
       | .ret => True
       | .jmpRel32 rel => ∀ tgt, applyRel32 nextPc rel = some tgt → LivePC tgt ∨ SafePC tgt
       | .jccRel32 _ rel =>
           (LivePC nextPc ∨ SafePC nextPc) ∧
           (∀ tgt, applyRel32 nextPc rel = some tgt → LivePC tgt ∨ SafePC tgt)
       | _ => LivePC nextPc ∨ SafePC nextPc)

private theorem stepInst_agree_nonConsumer {inst : X86Inst} {nextPc : Nat}
    {st : RegAllocState} {stS : StrictRAState}
    (hagree : raStatesAgree st stS)
    (hnc : flagConsumingRA inst = false) :
    match stepInst inst nextPc st, stepInstStrictFlags inst nextPc stS with
    | none, none => True
    | some st', some stS' =>
        raStatesAgree st' stS' ∧
        (flagDefiningRA inst = true → stS'.flags = some st'.flags) ∧
        (flagPreservingRA inst = true → stS.flags = some st.flags → stS'.flags = some st'.flags)
    | _, _ => False := by
  rcases hagree with ⟨hregs, hmem, hpc, hhalted, hsteps⟩
  cases inst with
  | setccAl _ => exact Bool.noConfusion hnc
  | jccRel32 _ _ => exact Bool.noConfusion hnc
  | jmpRel32 rel =>
    simp only [stepInst, stepInstStrictFlags]
    cases applyRel32 nextPc rel with
    | none => trivial
    | some tgt =>
      exact ⟨⟨hregs, hmem, rfl, hhalted, congrArg (· + 1) hsteps⟩,
        fun h => Bool.noConfusion h, fun _ hfl => hfl⟩
  | pushReg _ | popReg _ | movRR _ _ | movImm64 _ _ | movImm32Z _ _ | movImm32S _ _
  | movzxAl _ | loadSpill _ _ | storeSpill _ _ | loadMemIdx _ _ _ | storeMemIdx _ _ _ | ret =>
    simp only [stepInst, stepInstStrictFlags, hregs, hmem, hhalted, hsteps]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => Bool.noConfusion h, fun _ hfl => hfl⟩
  | xorSelf32 _ | aluRR _ _ _ | aluRI8 _ _ _ | aluRI32 _ _ _ | imulRR _ _
  | shiftCl _ _ | shiftImm8 _ _ _ | incReg _ =>
    simp only [stepInst, stepInstStrictFlags, hregs, hmem, hhalted, hsteps]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | cmpRR _ _ | cmpRI8 _ _ | cmpRI32 _ _ | testSelf _ =>
    simp only [stepInst, stepInstStrictFlags, hregs, hmem, hhalted, hsteps]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => trivial, fun h => Bool.noConfusion h⟩

private theorem stepInst_agree_consumer {inst : X86Inst} {nextPc : Nat}
    {st : RegAllocState} {stS : StrictRAState}
    (hagree : raStatesAgree st stS)
    (hc : flagConsumingRA inst = true)
    (hfl : stS.flags = some st.flags) :
    match stepInst inst nextPc st, stepInstStrictFlags inst nextPc stS with
    | none, none => True
    | some st', some stS' => raStatesAgree st' stS' ∧ stS'.flags = some st'.flags
    | _, _ => False := by
  rcases hagree with ⟨hregs, hmem, hpc, hhalted, hsteps⟩
  cases inst with
  | setccAl cc =>
    simp only [stepInst, stepInstStrictFlags, hfl, hregs, hmem, hhalted, hsteps]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
  | jccRel32 cc rel =>
    simp only [stepInst, stepInstStrictFlags, hfl]
    cases evalCond cc st.flags with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hregs, hmem, hhalted, hsteps]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
    | true =>
      simp only [↓reduceIte]
      cases applyRel32 nextPc rel with
      | none => trivial
      | some tgt =>
        simp only [hregs, hmem, hhalted, hsteps]
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
  | _ => exact Bool.noConfusion hc

/-- **General Simulation Theorem (`execX86_equiv_strictFlags_of_cfg`)**:
For ANY machine-code image satisfying `FlagSafeCfgRA`, executing `fuel` steps under strict
flag-clearing semantics agrees bit-for-bit on `(regs, mem, pc, halted, steps)` with `execX86`
(including failure vs. success!). -/
theorem execX86_equiv_strictFlags_of_cfg {code : List UInt8} {SafePC LivePC : Nat → Prop}
    (hcfg : FlagSafeCfgRA code SafePC LivePC) :
    ∀ (fuel : Nat) (st : RegAllocState) (stS : StrictRAState),
      raStatesAgree st stS →
      (st.halted = true ∨ SafePC st.pc ∨ (LivePC st.pc ∧ stS.flags = some st.flags)) →
      match execX86 code fuel st, execX86StrictFlags code fuel stS with
      | none, none => True
      | some st', some stS' => raStatesAgree st' stS'
      | _, _ => False := by
  intro fuel
  induction fuel with
  | zero =>
    intro st stS hagree _
    simpa [execX86, execX86StrictFlags] using hagree
  | succ k ih =>
    intro st stS hagree hinv
    have hhaltEq : st.halted = stS.halted := hagree.2.2.2.1
    have hpcEq : st.pc = stS.pc := hagree.2.2.1
    unfold execX86 execX86StrictFlags
    cases hh : st.halted with
    | true =>
      have hhS : stS.halted = true := hhaltEq.symm.trans hh
      simp only [hhS, ↓reduceIte]
      exact hagree
    | false =>
      have hhS : stS.halted = false := hhaltEq.symm.trans hh
      simp only [hhS, Bool.false_eq_true, ↓reduceIte, ← hpcEq]
      rcases hinv with hhT | hsafe | ⟨hlive, hfl⟩
      · rw [hh] at hhT; exact Bool.noConfusion hhT
      · rcases hcfg.safe_step st.pc hsafe with ⟨inst, nextPc, hdec, hnc, hnext⟩
        simp only [hdec]
        have hstep := stepInst_agree_nonConsumer (nextPc := nextPc) hagree hnc
        cases hs1 : stepInst inst nextPc st with
        | none =>
          cases hs2 : stepInstStrictFlags inst nextPc stS with
          | none => trivial
          | some _ => simp only [hs1, hs2] at hstep
        | some st' =>
          cases hs2 : stepInstStrictFlags inst nextPc stS with
          | none => simp only [hs1, hs2] at hstep
          | some stS' =>
            simp only [hs1, hs2] at hstep
            rcases hstep with ⟨hagree', hdefFl, _⟩
            apply ih st' stS' hagree'
            cases hdef : flagDefiningRA inst with
            | true =>
              simp only [hdef, ↓reduceIte] at hnext
              have hfl' : stS'.flags = some st'.flags := hdefFl hdef
              have hpc' : st'.pc = nextPc := by
                cases inst <;> try (exact Bool.noConfusion hdef)
                all_goals (simp only [stepInst, Option.some.injEq] at hs1; rw [← hs1])
              rw [hpc']
              rcases hnext with hL | hS
              · exact Or.inr (Or.inr ⟨hL, hfl'⟩)
              · exact Or.inr (Or.inl hS)
            | false =>
              simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hnext
              cases inst with
              | ret =>
                simp only [stepInst, Option.some.injEq] at hs1
                rw [← hs1]; exact Or.inl rfl
              | jmpRel32 rel =>
                simp only [stepInst] at hs1
                cases happ : applyRel32 nextPc rel with
                | none => simp only [happ] at hs1; cases hs1
                | some tgt =>
                  simp only [happ, Option.some.injEq] at hs1
                  rw [← hs1]; exact Or.inr (Or.inl (hnext tgt happ))
              | setccAl _ => exact Bool.noConfusion hnc
              | jccRel32 _ _ => exact Bool.noConfusion hnc
              | cmpRR _ _ | cmpRI8 _ _ | cmpRI32 _ _ | testSelf _ => exact Bool.noConfusion hdef
              | pushReg _ | popReg _ | movRR _ _ | movImm64 _ _ | movImm32Z _ _ | movImm32S _ _
              | xorSelf32 _ | aluRR _ _ _ | aluRI8 _ _ _ | aluRI32 _ _ _ | imulRR _ _
              | shiftCl _ _ | shiftImm8 _ _ _ | incReg _ | movzxAl _
              | loadSpill _ _ | storeSpill _ _ | loadMemIdx _ _ _ | storeMemIdx _ _ _ =>
                simp only [stepInst, Option.some.injEq] at hs1
                rw [← hs1]; exact Or.inr (Or.inl hnext)
      · rcases hcfg.live_step st.pc hlive with ⟨inst, nextPc, hdec, hnclob, hnext⟩
        simp only [hdec]
        cases hcons : flagConsumingRA inst with
        | true =>
          have hstep := stepInst_agree_consumer (nextPc := nextPc) hagree hcons hfl
          cases hs1 : stepInst inst nextPc st with
          | none =>
            cases hs2 : stepInstStrictFlags inst nextPc stS with
            | none => trivial
            | some _ => simp only [hs1, hs2] at hstep
          | some st' =>
            cases hs2 : stepInstStrictFlags inst nextPc stS with
            | none => simp only [hs1, hs2] at hstep
            | some stS' =>
              simp only [hs1, hs2] at hstep
              rcases hstep with ⟨hagree', hfl'⟩
              apply ih st' stS' hagree'
              cases inst with
              | setccAl cc =>
                simp only [stepInst, Option.some.injEq] at hs1
                have hpc' : st'.pc = nextPc := by rw [← hs1]
                rw [hpc']
                rcases hnext with hL | hS
                · exact Or.inr (Or.inr ⟨hL, hfl'⟩)
                · exact Or.inr (Or.inl hS)
              | jccRel32 cc rel =>
                rcases hnext with ⟨hfall, hbr⟩
                simp only [stepInst] at hs1
                cases hev : evalCond cc st.flags with
                | false =>
                  simp only [hev, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs1
                  have hpc' : st'.pc = nextPc := by rw [← hs1]
                  rw [hpc']
                  rcases hfall with hL | hS
                  · exact Or.inr (Or.inr ⟨hL, hfl'⟩)
                  · exact Or.inr (Or.inl hS)
                | true =>
                  simp only [hev, ↓reduceIte] at hs1
                  cases happ : applyRel32 nextPc rel with
                  | none => simp only [happ] at hs1; cases hs1
                  | some tgt =>
                    simp only [happ, Option.some.injEq] at hs1
                    have hpc' : st'.pc = tgt := by rw [← hs1]
                    rw [hpc']
                    rcases hbr tgt happ with hL | hS
                    · exact Or.inr (Or.inr ⟨hL, hfl'⟩)
                    · exact Or.inr (Or.inl hS)
              | _ => exact Bool.noConfusion hcons
        | false =>
          have hstep := stepInst_agree_nonConsumer (nextPc := nextPc) hagree hcons
          cases hs1 : stepInst inst nextPc st with
          | none =>
            cases hs2 : stepInstStrictFlags inst nextPc stS with
            | none => trivial
            | some _ => simp only [hs1, hs2] at hstep
          | some st' =>
            cases hs2 : stepInstStrictFlags inst nextPc stS with
            | none => simp only [hs1, hs2] at hstep
            | some stS' =>
              simp only [hs1, hs2] at hstep
              rcases hstep with ⟨hagree', hdefFl, hpresFl⟩
              apply ih st' stS' hagree'
              have hfl' : stS'.flags = some st'.flags := by
                rcases ra_flag_class_partition inst with hcl | hdef | hco | hpr
                · rw [hnclob] at hcl; exact Bool.noConfusion hcl.1
                · exact hdefFl hdef.2.1
                · rw [hcons] at hco; exact Bool.noConfusion hco.2.2.1
                · exact hpresFl hpr.2.2.2 hfl
              cases inst with
              | ret =>
                simp only [stepInst, Option.some.injEq] at hs1
                rw [← hs1]; exact Or.inl rfl
              | jmpRel32 rel =>
                simp only [stepInst] at hs1
                cases happ : applyRel32 nextPc rel with
                | none => simp only [happ] at hs1; cases hs1
                | some tgt =>
                  simp only [happ, Option.some.injEq] at hs1
                  have hpc' : st'.pc = tgt := by rw [← hs1]
                  rw [hpc']
                  rcases hnext tgt happ with hL | hS
                  · exact Or.inr (Or.inr ⟨hL, hfl'⟩)
                  · exact Or.inr (Or.inl hS)
              | setccAl _ => exact Bool.noConfusion hcons
              | jccRel32 _ _ => exact Bool.noConfusion hcons
              | aluRR _ _ _ | aluRI8 _ _ _ | aluRI32 _ _ _ | imulRR _ _
              | shiftCl _ _ | shiftImm8 _ _ _ | incReg _ | xorSelf32 _ =>
                exact Bool.noConfusion hnclob
              | pushReg _ | popReg _ | movRR _ _ | movImm64 _ _ | movImm32Z _ _ | movImm32S _ _
              | cmpRR _ _ | cmpRI8 _ _ | cmpRI32 _ _ | testSelf _ | movzxAl _
              | loadSpill _ _ | storeSpill _ _ | loadMemIdx _ _ _ | storeMemIdx _ _ _ =>
                simp only [stepInst, Option.some.injEq] at hs1
                have hpc' : st'.pc = nextPc := by rw [← hs1]
                rw [hpc']
                rcases hnext with hL | hS
                · exact Or.inr (Or.inr ⟨hL, hfl'⟩)
                · exact Or.inr (Or.inl hS)

/-- Compositional open-exit fragment invariant in `Prop` for `X86_64RegAllocSem`. -/
structure FlagSafeFragBodyRA (code : List UInt8) (pcStart pcEnd : Nat)
    (SafePC LivePC : Nat → Prop) : Prop where
  entry_safe : SafePC pcStart
  safe_step : ∀ pc, SafePC pc → pc ≠ pcEnd →
    ∃ inst nextPc, decodeAt code pc = some (inst, nextPc) ∧
      flagConsumingRA inst = false ∧
      (if flagDefiningRA inst then LivePC nextPc ∨ SafePC nextPc ∨ nextPc = pcEnd
       else match inst with
         | .ret => True
         | .jmpRel32 rel => ∀ tgt, applyRel32 nextPc rel = some tgt → SafePC tgt ∨ tgt = pcEnd
         | _ => SafePC nextPc ∨ nextPc = pcEnd)
  live_step : ∀ pc, LivePC pc →
    ∃ inst nextPc, decodeAt code pc = some (inst, nextPc) ∧
      flagClobberingRA inst = false ∧
      (match inst with
       | .ret => True
       | .jmpRel32 rel => ∀ tgt, applyRel32 nextPc rel = some tgt → LivePC tgt ∨ SafePC tgt ∨ tgt = pcEnd
       | .jccRel32 _ rel =>
           (LivePC nextPc ∨ SafePC nextPc ∨ nextPc = pcEnd) ∧
           (∀ tgt, applyRel32 nextPc rel = some tgt → LivePC tgt ∨ SafePC tgt ∨ tgt = pcEnd)
       | _ => LivePC nextPc ∨ SafePC nextPc ∨ nextPc = pcEnd)

def FlagSafeFragRA (code : List UInt8) (pcStart pcEnd : Nat) : Prop :=
  ∃ SafePC LivePC, FlagSafeFragBodyRA code pcStart pcEnd SafePC LivePC

private theorem fragRA_empty (code : List UInt8) (pc : Nat) : FlagSafeFragRA code pc pc :=
  ⟨fun p => p = pc, fun _ => False, {
    entry_safe := rfl
    safe_step := fun _ hp hne => False.elim (hne hp)
    live_step := fun _ hf => False.elim hf
  }⟩

private theorem fragRA_single (code : List UInt8) (pc nextPc : Nat) (inst : X86Inst)
    (hdec : decodeAt code pc = some (inst, nextPc))
    (hnc : flagConsumingRA inst = false)
    (hnd : flagDefiningRA inst = false)
    (hnj : ∀ rel, inst ≠ .jmpRel32 rel) :
    FlagSafeFragRA code pc nextPc := by
  refine ⟨fun p => p = pc, fun _ => False, {
    entry_safe := rfl
    safe_step := ?_
    live_step := fun _ hf => False.elim hf
  }⟩
  intro p hp _
  subst hp
  refine ⟨inst, nextPc, hdec, hnc, ?_⟩
  simp only [hnd, Bool.false_eq_true, ↓reduceIte]
  cases inst with
  | ret => trivial
  | jmpRel32 rel => exact False.elim (hnj rel rfl)
  | _ => exact Or.inr trivial

private theorem fragRA_defUse (code : List UInt8) (pc pc1 pc2 : Nat) (defI : X86Inst) (cc : CondCode)
    (hdec1 : decodeAt code pc = some (defI, pc1))
    (hdec2 : decodeAt code pc1 = some (.setccAl cc, pc2))
    (hdef : flagDefiningRA defI = true) :
    FlagSafeFragRA code pc pc2 := by
  refine ⟨fun p => p = pc, fun p => p = pc1, {
    entry_safe := rfl
    safe_step := ?_
    live_step := ?_
  }⟩
  · intro p hp _
    subst hp
    have hnc : flagConsumingRA defI = false := by
      cases defI <;> try (exact Bool.noConfusion hdef)
      all_goals rfl
    refine ⟨defI, pc1, hdec1, hnc, ?_⟩
    simp only [hdef, ↓reduceIte]
    exact Or.inl trivial
  · intro p hp
    subst hp
    exact ⟨.setccAl cc, pc2, hdec2, rfl, Or.inr (Or.inr rfl)⟩

private theorem fragRA_seq {code : List UInt8} {a b c : Nat}
    (hf1 : FlagSafeFragRA code a b) (hf2 : FlagSafeFragRA code b c) :
    FlagSafeFragRA code a c := by
  rcases hf1 with ⟨S1, L1, f1⟩
  rcases hf2 with ⟨S2, L2, f2⟩
  refine ⟨fun p => (S1 p ∧ p ≠ b) ∨ S2 p, fun p => L1 p ∨ L2 p, {
    entry_safe := ?_
    safe_step := ?_
    live_step := ?_
  }⟩
  · by_cases h : a = b
    · subst h; exact Or.inr f2.entry_safe
    · exact Or.inl ⟨f1.entry_safe, h⟩
  · intro p hp hnec
    rcases hp with ⟨h1, hneb⟩ | h2
    · rcases f1.safe_step p h1 hneb with ⟨inst, nextPc, hdec, hnc, hnext⟩
      refine ⟨inst, nextPc, hdec, hnc, ?_⟩
      have liftS : ∀ q, S1 q ∨ q = b → ((S1 q ∧ q ≠ b) ∨ S2 q) ∨ q = c := by
        intro q hq
        by_cases hqb : q = b
        · subst hqb; exact Or.inl (Or.inr f2.entry_safe)
        · rcases hq with hqs | hqeq
          · exact Or.inl (Or.inl ⟨hqs, hqb⟩)
          · exact False.elim (hqb hqeq)
      cases hdef : flagDefiningRA inst with
      | true =>
        simp only [hdef, ↓reduceIte] at hnext ⊢
        rcases hnext with hL | hS | heq
        · exact Or.inl (Or.inl hL)
        · exact Or.inr (liftS nextPc (Or.inl hS))
        · exact Or.inr (liftS nextPc (Or.inr heq))
      | false =>
        simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
        cases inst with
        | ret => trivial
        | jmpRel32 rel => intro tgt ht; exact liftS tgt (hnext tgt ht)
        | _ => exact liftS nextPc hnext
    · rcases f2.safe_step p h2 hnec with ⟨inst, nextPc, hdec, hnc, hnext⟩
      refine ⟨inst, nextPc, hdec, hnc, ?_⟩
      cases hdef : flagDefiningRA inst with
      | true =>
        simp only [hdef, ↓reduceIte] at hnext ⊢
        rcases hnext with hL | hS | heq
        · exact Or.inl (Or.inr hL)
        · exact Or.inr (Or.inl (Or.inr hS))
        · exact Or.inr (Or.inr heq)
      | false =>
        simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
        cases inst with
        | ret => trivial
        | jmpRel32 rel =>
          intro tgt ht
          rcases hnext tgt ht with hS | heq
          · exact Or.inl (Or.inr hS)
          · exact Or.inr heq
        | _ =>
          rcases hnext with hS | heq
          · exact Or.inl (Or.inr hS)
          · exact Or.inr heq
  · intro p hp
    have liftL1 : ∀ q, L1 q ∨ S1 q ∨ q = b →
        (L1 q ∨ L2 q) ∨ ((S1 q ∧ q ≠ b) ∨ S2 q) ∨ q = c := by
      intro q hq
      rcases hq with hL | hS | heq
      · exact Or.inl (Or.inl hL)
      · by_cases hqb : q = b
        · subst hqb; exact Or.inr (Or.inl (Or.inr f2.entry_safe))
        · exact Or.inr (Or.inl (Or.inl ⟨hS, hqb⟩))
      · subst heq; exact Or.inr (Or.inl (Or.inr f2.entry_safe))
    have liftL2 : ∀ q, L2 q ∨ S2 q ∨ q = c →
        (L1 q ∨ L2 q) ∨ ((S1 q ∧ q ≠ b) ∨ S2 q) ∨ q = c := by
      intro q hq
      rcases hq with hL | hS | heq
      · exact Or.inl (Or.inr hL)
      · exact Or.inr (Or.inl (Or.inr hS))
      · exact Or.inr (Or.inr heq)
    rcases hp with h1 | h2
    · rcases f1.live_step p h1 with ⟨inst, nextPc, hdec, hnclob, hnext⟩
      refine ⟨inst, nextPc, hdec, hnclob, ?_⟩
      cases inst with
      | ret => trivial
      | jmpRel32 rel => intro tgt ht; exact liftL1 tgt (hnext tgt ht)
      | jccRel32 _ rel => exact ⟨liftL1 nextPc hnext.1, fun tgt ht => liftL1 tgt (hnext.2 tgt ht)⟩
      | _ => exact liftL1 nextPc hnext
    · rcases f2.live_step p h2 with ⟨inst, nextPc, hdec, hnclob, hnext⟩
      refine ⟨inst, nextPc, hdec, hnclob, ?_⟩
      cases inst with
      | ret => trivial
      | jmpRel32 rel => intro tgt ht; exact liftL2 tgt (hnext tgt ht)
      | jccRel32 _ rel => exact ⟨liftL2 nextPc hnext.1, fun tgt ht => liftL2 tgt (hnext.2 tgt ht)⟩
      | _ => exact liftL2 nextPc hnext

private theorem matchInst_decode {bytes : List UInt8} {pc pc' : Nat} {inst : X86Inst}
    (hwf : wfInst inst) (hm : matchInst bytes pc inst = some pc') :
    decodeAt bytes pc = some (inst, pc') := by
  unfold matchInst at hm
  dsimp only at hm
  split at hm
  · rename_i hb
    simp only [Option.some.injEq] at hm
    rw [← hm]
    exact decodeAt_encodeInst bytes pc inst hwf hb
  · cases hm

private theorem wfAllocPlan_slot_wf {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {s : Nat} {loc : SlotLoc}
    (hloc : plan.slotLocs[s]? = some loc) :
    match loc with
    | .reg r => r ≠ .rsp
    | .spill disp8 => 1 ≤ (UInt8.ofNat disp8).toNat ∧ (UInt8.ofNat disp8).toNat ≤ 127 := by
  simp only [wfAllocPlan, Bool.and_eq_true, List.all_eq_true] at hwf
  have hall := hwf.2 loc (List.mem_of_getElem? hloc)
  cases loc with
  | reg r =>
    simp only [Bool.and_eq_true] at hall
    cases r <;> first | exact Bool.noConfusion hall.1 | (intro h; cases h)
  | spill d =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
    have hd1 : 8 ≤ d := hall.1.1.1
    have hd2 : d < 128 := hall.2
    have hto : (UInt8.ofNat d).toNat = d := by
      change d % 256 = d
      exact Nat.mod_eq_of_lt (by omega)
    omega

private theorem fragRA_matchLoadSlot {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8} {pc pc' s : Nat} {loc : SlotLoc}
    {dst : Gpr} (hloc : plan.slotLocs[s]? = some loc)
    (hm : matchLoadSlot bytes pc loc dst = some pc') :
    FlagSafeFragRA bytes pc pc' := by
  have hsl := wfAllocPlan_slot_wf hwf hloc
  cases loc with
  | reg r =>
    unfold matchLoadSlot at hm; dsimp only at hm
    split at hm
    · simp only [Option.some.injEq] at hm; subst hm; exact fragRA_empty bytes pc
    · exact fragRA_single bytes pc pc' (.movRR dst r) (matchInst_decode trivial hm) rfl rfl
        (fun _ h => X86Inst.noConfusion h)
  | spill d =>
    unfold matchLoadSlot at hm; dsimp only at hm
    exact fragRA_single bytes pc pc' (.loadSpill dst (UInt8.ofNat d))
      (matchInst_decode hsl hm) rfl rfl (fun _ h => X86Inst.noConfusion h)

private theorem fragRA_matchStoreSlot {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8} {pc pc' s : Nat} {loc : SlotLoc}
    {src : Gpr} (hloc : plan.slotLocs[s]? = some loc)
    (hm : matchStoreSlot bytes pc loc src = some pc') :
    FlagSafeFragRA bytes pc pc' := by
  have hsl := wfAllocPlan_slot_wf hwf hloc
  cases loc with
  | reg r =>
    unfold matchStoreSlot at hm; dsimp only at hm
    split at hm
    · simp only [Option.some.injEq] at hm; subst hm; exact fragRA_empty bytes pc
    · exact fragRA_single bytes pc pc' (.movRR r src) (matchInst_decode trivial hm) rfl rfl
        (fun _ h => X86Inst.noConfusion h)
  | spill d =>
    unfold matchStoreSlot at hm; dsimp only at hm
    exact fragRA_single bytes pc pc' (.storeSpill (UInt8.ofNat d) src)
      (matchInst_decode hsl hm) rfl rfl (fun _ h => X86Inst.noConfusion h)

private theorem fragRA_matchMaterialize {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8} {pc pc' s : Nat} {loc : SlotLoc}
    {scr r : Gpr} (hloc : plan.slotLocs[s]? = some loc)
    (hscr : scr ≠ .rsp)
    (hm : matchMaterialize bytes pc loc scr = some (r, pc')) :
    FlagSafeFragRA bytes pc pc' ∧ r ≠ .rsp := by
  have hsl := wfAllocPlan_slot_wf hwf hloc
  cases loc with
  | reg gr =>
    unfold matchMaterialize at hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨fragRA_empty bytes pc, hsl⟩
  | spill d =>
    unfold matchMaterialize at hm; dsimp only at hm
    cases hmi : matchInst bytes pc (.loadSpill scr (UInt8.ofNat d)) with
    | none => simp only [hmi] at hm; cases hm
    | some p1 =>
      simp only [hmi, Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      exact ⟨fragRA_single bytes pc p1 (.loadSpill scr (UInt8.ofNat d))
        (matchInst_decode hsl hmi) rfl rfl (fun _ h => X86Inst.noConfusion h), hscr⟩

private theorem fragRA_matchSetImm {bytes : List UInt8} {pc pc' : Nat} {dst : Gpr} {imm : BitVec 64}
    (hm : matchSetImm bytes pc dst imm = some pc') :
    FlagSafeFragRA bytes pc pc' := by
  unfold matchSetImm at hm; dsimp only at hm
  split at hm
  · cases h1 : matchInst bytes pc (.xorSelf32 dst) with
    | some p1 =>
      simp only [h1, Option.some.injEq] at hm; subst hm
      exact fragRA_single bytes pc p1 (.xorSelf32 dst) (matchInst_decode trivial h1) rfl rfl
        (fun _ h => X86Inst.noConfusion h)
    | none =>
      simp only [h1] at hm
      exact fragRA_single bytes pc pc' (.movImm64 dst imm) (matchInst_decode trivial hm) rfl rfl
        (fun _ h => X86Inst.noConfusion h)
  · split at hm
    · cases h1 : matchInst bytes pc (.movImm32Z dst (imm.extractLsb' 0 32)) with
      | some p1 =>
        simp only [h1, Option.some.injEq] at hm; subst hm
        exact fragRA_single bytes pc p1 (.movImm32Z dst _) (matchInst_decode trivial h1) rfl rfl
          (fun _ h => X86Inst.noConfusion h)
      | none =>
        simp only [h1] at hm
        exact fragRA_single bytes pc pc' (.movImm64 dst imm) (matchInst_decode trivial hm) rfl rfl
          (fun _ h => X86Inst.noConfusion h)
    · split at hm
      · cases h1 : matchInst bytes pc (.movImm32S dst (imm.extractLsb' 0 32)) with
        | some p1 =>
          simp only [h1, Option.some.injEq] at hm; subst hm
          exact fragRA_single bytes pc p1 (.movImm32S dst _) (matchInst_decode trivial h1) rfl rfl
            (fun _ h => X86Inst.noConfusion h)
        | none =>
          simp only [h1] at hm
          exact fragRA_single bytes pc pc' (.movImm64 dst imm) (matchInst_decode trivial hm) rfl rfl
            (fun _ h => X86Inst.noConfusion h)
      · exact fragRA_single bytes pc pc' (.movImm64 dst imm) (matchInst_decode trivial hm) rfl rfl
          (fun _ h => X86Inst.noConfusion h)

private theorem fragRA_matchPushList {bytes : List UInt8} :
    ∀ {rs : List Gpr} {pc pc' : Nat}, matchPushList bytes rs pc = some pc' →
      FlagSafeFragRA bytes pc pc'
  | [], pc, pc', hm => by
    simp only [matchPushList, Option.some.injEq] at hm; subst hm; exact fragRA_empty bytes pc
  | r :: rs, pc, pc', hm => by
    unfold matchPushList at hm
    cases h1 : matchInst bytes pc (.pushReg r) with
    | none => simp only [h1] at hm; cases hm
    | some p1 =>
      simp only [h1] at hm
      exact fragRA_seq
        (fragRA_single bytes pc p1 (.pushReg r) (matchInst_decode trivial h1) rfl rfl
          (fun _ h => X86Inst.noConfusion h))
        (fragRA_matchPushList hm)

private theorem fragRA_matchPopList {bytes : List UInt8} :
    ∀ {rs : List Gpr} {pc pc' : Nat}, matchPopList bytes rs pc = some pc' →
      FlagSafeFragRA bytes pc pc'
  | [], pc, pc', hm => by
    simp only [matchPopList, Option.some.injEq] at hm; subst hm; exact fragRA_empty bytes pc
  | r :: rs, pc, pc', hm => by
    unfold matchPopList at hm
    cases h1 : matchInst bytes pc (.popReg r) with
    | none => simp only [h1] at hm; cases hm
    | some p1 =>
      simp only [h1] at hm
      exact fragRA_seq
        (fragRA_single bytes pc p1 (.popReg r) (matchInst_decode trivial h1) rfl rfl
          (fun _ h => X86Inst.noConfusion h))
        (fragRA_matchPopList hm)

private theorem fragRA_validateBinOp {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8} {pc pc' : Nat}
    {op : BinOp} {dst lhs rhs : Nat}
    (hv : validateBinOp plan bytes pc op dst lhs rhs = some pc') :
    FlagSafeFragRA bytes pc pc' := by
  unfold validateBinOp at hv; dsimp only at hv
  cases hd : plan.slotLocs[dst]? with
  | none => simp only [hd] at hv; cases hv
  | some dstLoc =>
    cases hl : plan.slotLocs[lhs]? with
    | none => simp only [hd, hl] at hv; cases hv
    | some lhsLoc =>
      cases hr : plan.slotLocs[rhs]? with
      | none => simp only [hd, hl, hr] at hv; cases hv
      | some rhsLoc =>
        simp only [hd, hl, hr] at hv
        cases halu : binOpToAlu? op with
        | some aop =>
          simp only [halu] at hv
          cases dstLoc with
          | reg dr =>
            dsimp only at hv; split at hv
            · cases h1 : matchLoadSlot bytes pc lhsLoc dr with
              | none => simp only [h1] at hv; cases hv
              | some pc1 =>
                simp only [h1] at hv
                cases h2 : matchMaterialize bytes pc1 rhsLoc .rcx with
                | none => simp only [h2] at hv; cases hv
                | some p2 =>
                  rcases p2 with ⟨rr, pc2⟩; simp only [h2] at hv
                  exact fragRA_seq (fragRA_matchLoadSlot hwf hl h1)
                    (fragRA_seq (fragRA_matchMaterialize hwf hr (by decide) h2).1
                      (fragRA_single bytes pc2 pc' (.aluRR aop dr rr) (matchInst_decode trivial hv) rfl rfl
                        (fun _ h => X86Inst.noConfusion h)))
            · cases h1 : matchLoadSlot bytes pc lhsLoc .rax with
              | none => simp only [h1] at hv; cases hv
              | some pc1 =>
                simp only [h1] at hv
                cases h2 : matchMaterialize bytes pc1 rhsLoc .rcx with
                | none => simp only [h2] at hv; cases hv
                | some p2 =>
                  rcases p2 with ⟨rr, pc2⟩; simp only [h2] at hv
                  cases h3 : matchInst bytes pc2 (.aluRR aop .rax rr) with
                  | none => simp only [h3] at hv; cases hv
                  | some pc3 =>
                    simp only [h3] at hv
                    exact fragRA_seq (fragRA_matchLoadSlot hwf hl h1)
                      (fragRA_seq (fragRA_matchMaterialize hwf hr (by decide) h2).1
                        (fragRA_seq (fragRA_single bytes pc2 pc3 (.aluRR aop .rax rr)
                            (matchInst_decode trivial h3) rfl rfl (fun _ h => X86Inst.noConfusion h))
                          (fragRA_matchStoreSlot hwf hd hv)))
          | spill d =>
            dsimp only at hv
            cases h1 : matchLoadSlot bytes pc lhsLoc .rax with
            | none => simp only [h1] at hv; cases hv
            | some pc1 =>
              simp only [h1] at hv
              cases h2 : matchMaterialize bytes pc1 rhsLoc .rcx with
              | none => simp only [h2] at hv; cases hv
              | some p2 =>
                rcases p2 with ⟨rr, pc2⟩; simp only [h2] at hv
                cases h3 : matchInst bytes pc2 (.aluRR aop .rax rr) with
                | none => simp only [h3] at hv; cases hv
                | some pc3 =>
                  simp only [h3] at hv
                  exact fragRA_seq (fragRA_matchLoadSlot hwf hl h1)
                    (fragRA_seq (fragRA_matchMaterialize hwf hr (by decide) h2).1
                      (fragRA_seq (fragRA_single bytes pc2 pc3 (.aluRR aop .rax rr)
                          (matchInst_decode trivial h3) rfl rfl (fun _ h => X86Inst.noConfusion h))
                        (fragRA_matchStoreSlot hwf hd hv)))
        | none =>
          simp only [halu] at hv
          split at hv
          · split at hv
            · rename_i pc1 h1
              split at hv
              · rename_i rr pc2 h2
                split at hv
                · rename_i pc3 h3
                  exact fragRA_seq (fragRA_matchLoadSlot hwf hl h1)
                    (fragRA_seq (fragRA_matchMaterialize hwf hr (by decide) h2).1
                      (fragRA_seq (fragRA_single bytes pc2 pc3 (.imulRR _ rr)
                          (matchInst_decode trivial h3) rfl rfl (fun _ h => X86Inst.noConfusion h))
                        (fragRA_matchStoreSlot hwf hd hv)))
                · cases hv
              · cases hv
            · cases hv
          · cases hsh : binOpToShift? op with
            | some sop =>
              simp only [hsh] at hv
              split at hv
              · rename_i pc1 h1
                split at hv
                · rename_i pc2 h2
                  split at hv
                  · rename_i pc3 h3
                    exact fragRA_seq (fragRA_matchLoadSlot hwf hr h1)
                      (fragRA_seq (fragRA_matchLoadSlot hwf hl h2)
                        (fragRA_seq (fragRA_single bytes pc2 pc3 (.shiftCl sop _)
                            (matchInst_decode trivial h3) rfl rfl (fun _ h => X86Inst.noConfusion h))
                          (fragRA_matchStoreSlot hwf hd hv)))
                  · cases hv
                · cases hv
              · cases hv
            | none =>
              simp only [hsh] at hv
              cases hcc : binOpToCond? op with
              | none => simp only [hcc] at hv; cases hv
              | some cc =>
                simp only [hcc] at hv
                split at hv
                · rename_i lr pc1 h1
                  split at hv
                  · rename_i rr pc2 h2
                    split at hv
                    · rename_i pc3 h3
                      split at hv
                      · rename_i pc4 h4
                        split at hv
                        · rename_i pc5 h5
                          exact fragRA_seq (fragRA_matchMaterialize hwf hl (by decide) h1).1
                            (fragRA_seq (fragRA_matchMaterialize hwf hr (by decide) h2).1
                              (fragRA_seq (fragRA_defUse bytes pc2 pc3 pc4 (.cmpRR lr rr) cc
                                  (matchInst_decode trivial h3) (matchInst_decode trivial h4) rfl)
                                (fragRA_seq (fragRA_single bytes pc4 pc5 (.movzxAl _)
                                    (matchInst_decode trivial h5) rfl rfl (fun _ h => X86Inst.noConfusion h))
                                  (fragRA_matchStoreSlot hwf hd hv))))
                        · cases hv
                      · cases hv
                    · cases hv
                  · cases hv
                · cases hv

private theorem fragRA_validateBinOpImm {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8} {pc pc' : Nat}
    {op : BinOp} {dst lhs : Nat} {imm : BitVec 64}
    (hv : validateBinOpImm plan bytes pc op dst lhs imm = some pc') :
    FlagSafeFragRA bytes pc pc' := by
  unfold validateBinOpImm at hv; dsimp only at hv
  cases hd : plan.slotLocs[dst]? with
  | none => simp only [hd] at hv; cases hv
  | some dstLoc =>
    cases hl : plan.slotLocs[lhs]? with
    | none => simp only [hd, hl] at hv; cases hv
    | some lhsLoc =>
      simp only [hd, hl] at hv
      cases halu : binOpToAlu? op with
      | some aop =>
        simp only [halu] at hv
        split at hv
        · rename_i pc1 h1
          split at hv
          · rename_i pc2 hq
            have hfragMid : FlagSafeFragRA bytes pc1 pc2 := by
              split at hq
              · exact fragRA_single bytes pc1 pc2 (.aluRI8 aop _ _) (matchInst_decode trivial hq)
                  rfl rfl (fun _ h => X86Inst.noConfusion h)
              · split at hq
                · exact fragRA_single bytes pc1 pc2 (.aluRI32 aop _ _) (matchInst_decode trivial hq)
                    rfl rfl (fun _ h => X86Inst.noConfusion h)
                · split at hq
                  · rename_i pcImm hsi
                    exact fragRA_seq (fragRA_matchSetImm hsi)
                      (fragRA_single bytes pcImm pc2 (.aluRR aop _ .rcx) (matchInst_decode trivial hq)
                        rfl rfl (fun _ h => X86Inst.noConfusion h))
                  · cases hq
            exact fragRA_seq (fragRA_matchLoadSlot hwf hl h1)
              (fragRA_seq hfragMid (fragRA_matchStoreSlot hwf hd hv))
          · cases hv
        · cases hv
      | none =>
        simp only [halu] at hv
        cases hsh : binOpToShift? op with
        | some sop =>
          simp only [hsh] at hv
          split at hv
          · rename_i pc1 h1
            split at hv
            · rename_i pc2 h2
              exact fragRA_seq (fragRA_matchLoadSlot hwf hl h1)
                (fragRA_seq (fragRA_single bytes pc1 pc2 (.shiftImm8 sop _ _)
                    (matchInst_decode trivial h2) rfl rfl (fun _ h => X86Inst.noConfusion h))
                  (fragRA_matchStoreSlot hwf hd hv))
            · cases hv
          · cases hv
        | none =>
          simp only [hsh] at hv
          cases hcc : binOpToCond? op with
          | some cc =>
            simp only [hcc] at hv
            split at hv
            · rename_i lr pc1 h1
              split at hv
              · rename_i pc2 hcmp
                split at hv
                · rename_i pc3 h3
                  split at hv
                  · rename_i pc4 h4
                    have hfragCmpSet : FlagSafeFragRA bytes pc1 pc3 := by
                      split at hcmp
                      · exact fragRA_defUse bytes pc1 pc2 pc3 (.cmpRI8 lr _) cc
                          (matchInst_decode trivial hcmp) (matchInst_decode trivial h3) rfl
                      · split at hcmp
                        · exact fragRA_defUse bytes pc1 pc2 pc3 (.cmpRI32 lr _) cc
                            (matchInst_decode trivial hcmp) (matchInst_decode trivial h3) rfl
                        · split at hcmp
                          · rename_i pcImm hsi
                            exact fragRA_seq (fragRA_matchSetImm hsi)
                              (fragRA_defUse bytes pcImm pc2 pc3 (.cmpRR lr .rcx) cc
                                (matchInst_decode trivial hcmp) (matchInst_decode trivial h3) rfl)
                          · cases hcmp
                    exact fragRA_seq (fragRA_matchMaterialize hwf hl (by decide) h1).1
                      (fragRA_seq hfragCmpSet
                        (fragRA_seq (fragRA_single bytes pc3 pc4 (.movzxAl _)
                            (matchInst_decode trivial h4) rfl rfl (fun _ h => X86Inst.noConfusion h))
                          (fragRA_matchStoreSlot hwf hd hv)))
                  · cases hv
                · cases hv
              · cases hv
            · cases hv
          | none =>
            simp only [hcc] at hv
            split at hv
            · rename_i pc1 h1
              split at hv
              · rename_i pc2 h2
                split at hv
                · rename_i pc3 h3
                  exact fragRA_seq (fragRA_matchLoadSlot hwf hl h1)
                    (fragRA_seq (fragRA_matchSetImm h2)
                      (fragRA_seq (fragRA_single bytes pc2 pc3 (.imulRR _ .rcx)
                          (matchInst_decode trivial h3) rfl rfl (fun _ h => X86Inst.noConfusion h))
                        (fragRA_matchStoreSlot hwf hd hv)))
                · cases hv
              · cases hv
            · cases hv

private theorem applyRel32_ofNat_lt {base len : Nat} (hlen : len < 2 ^ 31) :
    applyRel32 base (BitVec.ofNat 32 len) = some (base + len) := by
  unfold applyRel32
  have htoInt : (BitVec.ofNat 32 len).toInt = (len : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hmod : (BitVec.ofNat 32 len).toNat = len := by
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hlt : 2 * len < 2 ^ 32 := by omega
    simp only [hlt, ↓reduceIte]
  rw [htoInt]
  have hlt : ¬ ((base : Int) + (len : Int) < 0) := by omega
  simp only [hlt, ↓reduceIte, Option.some.injEq]
  omega

private theorem applyRel32_neg_back {pcHead pcExit : Nat}
    (hle : pcHead ≤ pcExit) (hdiff : pcExit - pcHead ≤ 2 ^ 31) :
    applyRel32 pcExit (BitVec.ofInt 32 ((pcHead : Int) - (pcExit : Int))) = some pcHead := by
  unfold applyRel32
  have htoInt : (BitVec.ofInt 32 ((pcHead : Int) - (pcExit : Int))).toInt =
      (pcHead : Int) - (pcExit : Int) := by
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [htoInt]
  have heq : (pcExit : Int) + ((pcHead : Int) - (pcExit : Int)) = (pcHead : Int) := by omega
  rw [heq]
  have hlt : ¬ ((pcHead : Int) < 0) := by omega
  simp only [hlt, ↓reduceIte, Int.toNat_natCast]

private theorem fragRA_validateStmt {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8} :
    ∀ (stmt : RegAllocStmt) {pc pc' : Nat}, validateStmt plan bytes stmt pc = some pc' →
      FlagSafeFragRA bytes pc pc'
  | .nop, pc, pc', hv => by
    simp only [validateStmt, Option.some.injEq] at hv; subst hv; exact fragRA_empty bytes pc
  | .setConst dst imm, pc, pc', hv => by
    unfold validateStmt at hv
    cases hd : plan.slotLocs[dst]? with
    | none => simp only [hd] at hv; cases hv
    | some loc =>
      simp only [hd] at hv
      have hsl := wfAllocPlan_slot_wf hwf hd
      cases loc with
      | reg dr => exact fragRA_matchSetImm hv
      | spill d =>
        cases h1 : matchSetImm bytes pc .rax imm with
        | none => simp only [h1] at hv; cases hv
        | some pc1 =>
          simp only [h1] at hv
          exact fragRA_seq (fragRA_matchSetImm h1)
            (fragRA_single bytes pc1 pc' (.storeSpill (UInt8.ofNat d) .rax)
              (matchInst_decode hsl hv) rfl rfl (fun _ h => X86Inst.noConfusion h))
  | .copy dst src, pc, pc', hv => by
    unfold validateStmt at hv
    split at hv
    · split at hv
      · simp only [Option.some.injEq] at hv; subst hv; exact fragRA_empty bytes pc
      · cases hv
    · cases hd : plan.slotLocs[dst]? with
      | none => simp only [hd] at hv; cases hv
      | some dstLoc =>
        cases hs : plan.slotLocs[src]? with
        | none => simp only [hd, hs] at hv; cases hv
        | some srcLoc =>
          simp only [hd, hs] at hv
          have hdl := wfAllocPlan_slot_wf hwf hd
          have hsl := wfAllocPlan_slot_wf hwf hs
          cases dstLoc with
          | reg dr => exact fragRA_matchLoadSlot hwf hs hv
          | spill dD =>
            cases srcLoc with
            | reg sr =>
              exact fragRA_single bytes pc pc' (.storeSpill (UInt8.ofNat dD) sr)
                (matchInst_decode hdl hv) rfl rfl (fun _ h => X86Inst.noConfusion h)
            | spill dS =>
              cases h1 : matchInst bytes pc (.loadSpill .rax (UInt8.ofNat dS)) with
              | none => simp only [h1] at hv; cases hv
              | some pc1 =>
                simp only [h1] at hv
                exact fragRA_seq
                  (fragRA_single bytes pc pc1 (.loadSpill .rax (UInt8.ofNat dS))
                    (matchInst_decode hsl h1) rfl rfl (fun _ h => X86Inst.noConfusion h))
                  (fragRA_single bytes pc1 pc' (.storeSpill (UInt8.ofNat dD) .rax)
                    (matchInst_decode hdl hv) rfl rfl (fun _ h => X86Inst.noConfusion h))
  | .binOp op dst lhs rhs, pc, pc', hv => fragRA_validateBinOp hwf hv
  | .binOpImm op dst lhs imm, pc, pc', hv => fragRA_validateBinOpImm hwf hv
  | .load64 dst base idx, pc, pc', hv => by
    unfold validateStmt at hv; dsimp only at hv
    cases hd : plan.slotLocs[dst]? with
    | none => simp only [hd] at hv; cases hv
    | some dstLoc =>
      cases hb : plan.slotLocs[base]? with
      | none => simp only [hd, hb] at hv; cases hv
      | some baseLoc =>
        cases hi : plan.slotLocs[idx]? with
        | none => simp only [hd, hb, hi] at hv; cases hv
        | some idxLoc =>
          simp only [hd, hb, hi] at hv
          split at hv
          · rename_i br pc1 h1
            split at hv
            · rename_i ir pc2 h2
              have hm2 := fragRA_matchMaterialize hwf hi (by decide) h2
              split at hv
              · rename_i pc3 h3
                exact fragRA_seq (fragRA_matchMaterialize hwf hb (by decide) h1).1
                  (fragRA_seq hm2.1
                    (fragRA_seq (fragRA_single bytes pc2 pc3 (.loadMemIdx _ br ir)
                        (matchInst_decode hm2.2 h3) rfl rfl (fun _ h => X86Inst.noConfusion h))
                      (fragRA_matchStoreSlot hwf hd hv)))
              · cases hv
            · cases hv
          · cases hv
  | .store64 base idx val, pc, pc', hv => by
    unfold validateStmt at hv
    cases hb : plan.slotLocs[base]? with
    | none => simp only [hb] at hv; cases hv
    | some baseLoc =>
      cases hi : plan.slotLocs[idx]? with
      | none => simp only [hb, hi] at hv; cases hv
      | some idxLoc =>
        cases hva : plan.slotLocs[val]? with
        | none => simp only [hb, hi, hva] at hv; cases hv
        | some valLoc =>
          simp only [hb, hi, hva] at hv
          cases h1 : matchMaterialize bytes pc baseLoc .rax with
          | none => simp only [h1] at hv; cases hv
          | some p1 =>
            rcases p1 with ⟨br, pc1⟩; simp only [h1] at hv
            cases h2 : matchMaterialize bytes pc1 idxLoc .rcx with
            | none => simp only [h2] at hv; cases hv
            | some p2 =>
              rcases p2 with ⟨ir, pc2⟩; simp only [h2] at hv
              have hm2 := fragRA_matchMaterialize hwf hi (by decide) h2
              cases h3 : matchMaterialize bytes pc2 valLoc .rdx with
              | none => simp only [h3] at hv; cases hv
              | some p3 =>
                rcases p3 with ⟨vr, pc3⟩; simp only [h3] at hv
                exact fragRA_seq (fragRA_matchMaterialize hwf hb (by decide) h1).1
                  (fragRA_seq hm2.1
                    (fragRA_seq (fragRA_matchMaterialize hwf hva (by decide) h3).1
                      (fragRA_single bytes pc3 pc' (.storeMemIdx br ir vr)
                        (matchInst_decode hm2.2 hv) rfl rfl (fun _ h => X86Inst.noConfusion h))))
  | .ifNz cond thenBody elseBody, pc, pc', hv => by
    unfold validateStmt at hv; dsimp only at hv
    cases hc : plan.slotLocs[cond]? with
    | none => simp only [hc] at hv; cases hv
    | some condLoc =>
      simp only [hc] at hv
      cases h1 : matchMaterialize bytes pc condLoc .rax with
      | none => simp only [h1] at hv; cases hv
      | some p1 =>
        rcases p1 with ⟨cr, pc1⟩; simp only [h1] at hv
        cases h2 : matchInst bytes pc1 (.testSelf cr) with
        | none => simp only [h2] at hv; cases hv
        | some pcJcc =>
          simp only [h2] at hv
          split at hv
          · rename_i pcAfterThen h3
            let pcThen := pcJcc + 6
            rcases fragRA_validateStmt hwf thenBody h3 with ⟨ST, LT, fThen⟩
            split at hv
            · split at hv
              · rename_i hbounds
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
                let rel := BitVec.ofNat 32 (pcAfterThen - pcThen)
                split at hv
                · rename_i pcJccEnd hj
                  simp only [Option.some.injEq] at hv; subst hv
                  have hdecTest : decodeAt bytes pc1 = some (.testSelf cr, pcJcc) :=
                    matchInst_decode (inst := .testSelf cr) trivial h2
                  have hdecJcc : decodeAt bytes pcJcc = some (.jccRel32 .eq rel, pcThen) := by
                    have hd := matchInst_decode (inst := .jccRel32 .eq rel) trivial hj
                    have hlen : (encodeInst (.jccRel32 .eq rel)).length = 6 := by
                      simp only [encodeInst, u32ToLeBytes, List.length_append, List.length_cons, List.length_nil]
                    have hpcJE : pcJccEnd = pcThen := by
                      unfold matchInst at hj; dsimp only at hj; split at hj
                      · simp only [Option.some.injEq] at hj; rw [← hj, hlen]
                      · cases hj
                    simpa [hpcJE] using hd
                  have happ : applyRel32 pcThen rel = some pcAfterThen := by
                    have h := applyRel32_ofNat_lt (base := pcThen) hbounds.2
                    simpa [rel, pcThen, Nat.add_sub_of_le hbounds.1] using h
                  have fBranch : FlagSafeFragRA bytes pc1 pcAfterThen := by
                    refine ⟨fun p => p = pc1 ∨ ST p, fun p => p = pcJcc ∨ LT p, {
                      entry_safe := Or.inl rfl
                      safe_step := ?_
                      live_step := ?_
                    }⟩
                    · intro p hp hne
                      rcases hp with rfl | hT
                      · refine ⟨.testSelf cr, pcJcc, hdecTest, rfl, ?_⟩
                        simp only [flagDefiningRA, ↓reduceIte]
                        exact Or.inl (Or.inl trivial)
                      · rcases fThen.safe_step p hT hne with ⟨inst, nextPc, hd, hnc, hn⟩
                        refine ⟨inst, nextPc, hd, hnc, ?_⟩
                        cases hdef : flagDefiningRA inst with
                        | true =>
                          simp only [hdef, ↓reduceIte] at hn ⊢
                          rcases hn with hL | hS | he
                          · exact Or.inl (Or.inr hL)
                          · exact Or.inr (Or.inl (Or.inr hS))
                          · exact Or.inr (Or.inr he)
                        | false =>
                          simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
                          cases inst with
                          | ret => trivial
                          | jmpRel32 r =>
                            intro tgt ht
                            rcases hn tgt ht with hS | he
                            · exact Or.inl (Or.inr hS)
                            · exact Or.inr he
                          | _ =>
                            rcases hn with hS | he
                            · exact Or.inl (Or.inr hS)
                            · exact Or.inr he
                    · intro p hp
                      rcases hp with rfl | hT
                      · refine ⟨.jccRel32 .eq rel, pcThen, hdecJcc, rfl, ?_, ?_⟩
                        · exact Or.inr (Or.inl (Or.inr fThen.entry_safe))
                        · intro tgt ht
                          rw [happ] at ht; simp only [Option.some.injEq] at ht
                          exact Or.inr (Or.inr ht.symm)
                      · rcases fThen.live_step p hT with ⟨inst, nextPc, hd, hncl, hn⟩
                        refine ⟨inst, nextPc, hd, hncl, ?_⟩
                        have lift : ∀ q, LT q ∨ ST q ∨ q = pcAfterThen →
                            (q = pcJcc ∨ LT q) ∨ (q = pc1 ∨ ST q) ∨ q = pcAfterThen := by
                          intro q hq
                          rcases hq with hL | hS | he
                          · exact Or.inl (Or.inr hL)
                          · exact Or.inr (Or.inl (Or.inr hS))
                          · exact Or.inr (Or.inr he)
                        cases inst with
                        | ret => trivial
                        | jmpRel32 r => intro tgt ht; exact lift tgt (hn tgt ht)
                        | jccRel32 _ r => exact ⟨lift nextPc hn.1, fun tgt ht => lift tgt (hn.2 tgt ht)⟩
                        | _ => exact lift nextPc hn
                  exact fragRA_seq (fragRA_matchMaterialize hwf hc (by decide) h1).1 fBranch
                · cases hv
              · cases hv
            · split at hv
              · rename_i pcEnd h4
                let pcElse := pcAfterThen + 5
                rcases fragRA_validateStmt hwf elseBody h4 with ⟨SE, LE, fElse⟩
                split at hv
                · rename_i hbounds
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
                  let relFalse := BitVec.ofNat 32 (pcElse - pcThen)
                  let relEnd := BitVec.ofNat 32 (pcEnd - pcElse)
                  split at hv
                  · rename_i pcJccEnd pcJmpEnd hj hjmp
                    simp only [Option.some.injEq] at hv; subst hv
                    have hdecTest : decodeAt bytes pc1 = some (.testSelf cr, pcJcc) :=
                      matchInst_decode (inst := .testSelf cr) trivial h2
                    have hdecJcc : decodeAt bytes pcJcc = some (.jccRel32 .eq relFalse, pcThen) := by
                      have hd := matchInst_decode (inst := .jccRel32 .eq relFalse) trivial hj
                      have hlen : (encodeInst (.jccRel32 .eq relFalse)).length = 6 := by
                        simp only [encodeInst, u32ToLeBytes, List.length_append, List.length_cons, List.length_nil]
                      have hpcJE : pcJccEnd = pcThen := by
                        unfold matchInst at hj; dsimp only at hj; split at hj
                        · simp only [Option.some.injEq] at hj; rw [← hj, hlen]
                        · cases hj
                      simpa [hpcJE] using hd
                    have hdecJmp : decodeAt bytes pcAfterThen = some (.jmpRel32 relEnd, pcElse) := by
                      have hd := matchInst_decode (inst := .jmpRel32 relEnd) trivial hjmp
                      have hlen : (encodeInst (.jmpRel32 relEnd)).length = 5 := by
                        simp only [encodeInst, u32ToLeBytes, List.length_append, List.length_cons, List.length_nil]
                      have hpcJM : pcJmpEnd = pcElse := by
                        unfold matchInst at hjmp; dsimp only at hjmp; split at hjmp
                        · simp only [Option.some.injEq] at hjmp; rw [← hjmp, hlen]
                        · cases hjmp
                      simpa [hpcJM] using hd
                    have happF : applyRel32 pcThen relFalse = some pcElse := by
                      have h := applyRel32_ofNat_lt (base := pcThen) hbounds.1.1.2
                      have heq : pcThen + (pcElse - pcThen) = pcElse := by omega
                      rwa [heq] at h
                    have happE : applyRel32 pcElse relEnd = some pcEnd := by
                      have h := applyRel32_ofNat_lt (base := pcElse) hbounds.2
                      simpa [relEnd, pcElse, Nat.add_sub_of_le hbounds.1.2] using h
                    have fBranch : FlagSafeFragRA bytes pc1 pcEnd := by
                      refine ⟨fun p => p = pc1 ∨ (ST p ∧ p ≠ pcAfterThen) ∨ p = pcAfterThen ∨ SE p,
                              fun p => p = pcJcc ∨ LT p ∨ LE p, {
                        entry_safe := Or.inl rfl
                        safe_step := ?_
                        live_step := ?_
                      }⟩
                      · intro p hp hne
                        have liftT : ∀ q, ST q ∨ q = pcAfterThen →
                            (q = pc1 ∨ (ST q ∧ q ≠ pcAfterThen) ∨ q = pcAfterThen ∨ SE q) ∨
                            q = pcEnd := by
                          intro q hq
                          by_cases hqa : q = pcAfterThen
                          · exact Or.inl (Or.inr (Or.inr (Or.inl hqa)))
                          · rcases hq with hS | he
                            · exact Or.inl (Or.inr (Or.inl ⟨hS, hqa⟩))
                            · exact False.elim (hqa he)
                        rcases hp with rfl | ⟨hT, hnea⟩ | rfl | hE
                        · refine ⟨.testSelf cr, pcJcc, hdecTest, rfl, ?_⟩
                          simp only [flagDefiningRA, ↓reduceIte]
                          exact Or.inl (Or.inl trivial)
                        · rcases fThen.safe_step p hT hnea with ⟨inst, nextPc, hd, hnc, hn⟩
                          refine ⟨inst, nextPc, hd, hnc, ?_⟩
                          cases hdef : flagDefiningRA inst with
                          | true =>
                            simp only [hdef, ↓reduceIte] at hn ⊢
                            rcases hn with hL | hS | he
                            · exact Or.inl (Or.inr (Or.inl hL))
                            · exact Or.inr (liftT nextPc (Or.inl hS))
                            · exact Or.inr (liftT nextPc (Or.inr he))
                          | false =>
                            simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
                            cases inst with
                            | ret => trivial
                            | jmpRel32 r => intro tgt ht; exact liftT tgt (hn tgt ht)
                            | _ => exact liftT nextPc hn
                        · refine ⟨.jmpRel32 relEnd, pcElse, hdecJmp, rfl, ?_⟩
                          simp only [flagDefiningRA, Bool.false_eq_true, ↓reduceIte]
                          intro tgt ht
                          rw [happE] at ht; simp only [Option.some.injEq] at ht
                          exact Or.inr ht.symm
                        · rcases fElse.safe_step p hE hne with ⟨inst, nextPc, hd, hnc, hn⟩
                          refine ⟨inst, nextPc, hd, hnc, ?_⟩
                          cases hdef : flagDefiningRA inst with
                          | true =>
                            simp only [hdef, ↓reduceIte] at hn ⊢
                            rcases hn with hL | hS | he
                            · exact Or.inl (Or.inr (Or.inr hL))
                            · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hS))))
                            · exact Or.inr (Or.inr he)
                          | false =>
                            simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
                            cases inst with
                            | ret => trivial
                            | jmpRel32 r =>
                              intro tgt ht
                              rcases hn tgt ht with hS | he
                              · exact Or.inl (Or.inr (Or.inr (Or.inr hS)))
                              · exact Or.inr he
                            | _ =>
                              rcases hn with hS | he
                              · exact Or.inl (Or.inr (Or.inr (Or.inr hS)))
                              · exact Or.inr he
                      · intro p hp
                        have liftLT : ∀ q, LT q ∨ ST q ∨ q = pcAfterThen →
                            (q = pcJcc ∨ LT q ∨ LE q) ∨
                            (q = pc1 ∨ (ST q ∧ q ≠ pcAfterThen) ∨ q = pcAfterThen ∨ SE q) ∨
                            q = pcEnd := by
                          intro q hq
                          rcases hq with hL | hS | he
                          · exact Or.inl (Or.inr (Or.inl hL))
                          · by_cases hqa : q = pcAfterThen
                            · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hqa))))
                            · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hS, hqa⟩)))
                          · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl he))))
                        have liftLE : ∀ q, LE q ∨ SE q ∨ q = pcEnd →
                            (q = pcJcc ∨ LT q ∨ LE q) ∨
                            (q = pc1 ∨ (ST q ∧ q ≠ pcAfterThen) ∨ q = pcAfterThen ∨ SE q) ∨
                            q = pcEnd := by
                          intro q hq
                          rcases hq with hL | hS | he
                          · exact Or.inl (Or.inr (Or.inr hL))
                          · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hS))))
                          · exact Or.inr (Or.inr he)
                        rcases hp with rfl | hT | hE
                        · refine ⟨.jccRel32 .eq relFalse, pcThen, hdecJcc, rfl, ?_, ?_⟩
                          · exact liftLT pcThen (Or.inr (Or.inl fThen.entry_safe))
                          · intro tgt ht
                            rw [happF] at ht; simp only [Option.some.injEq] at ht; subst ht
                            exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr fElse.entry_safe))))
                        · rcases fThen.live_step p hT with ⟨inst, nextPc, hd, hncl, hn⟩
                          refine ⟨inst, nextPc, hd, hncl, ?_⟩
                          cases inst with
                          | ret => trivial
                          | jmpRel32 r => intro tgt ht; exact liftLT tgt (hn tgt ht)
                          | jccRel32 _ r => exact ⟨liftLT nextPc hn.1, fun tgt ht => liftLT tgt (hn.2 tgt ht)⟩
                          | _ => exact liftLT nextPc hn
                        · rcases fElse.live_step p hE with ⟨inst, nextPc, hd, hncl, hn⟩
                          refine ⟨inst, nextPc, hd, hncl, ?_⟩
                          cases inst with
                          | ret => trivial
                          | jmpRel32 r => intro tgt ht; exact liftLE tgt (hn tgt ht)
                          | jccRel32 _ r => exact ⟨liftLE nextPc hn.1, fun tgt ht => liftLE tgt (hn.2 tgt ht)⟩
                          | _ => exact liftLE nextPc hn
                    exact fragRA_seq (fragRA_matchMaterialize hwf hc (by decide) h1).1 fBranch
                  · cases hv
                · cases hv
              · cases hv
          · cases hv
  | .forLoop countSlot iterSlot body, pc, pc', hv => by
    unfold validateStmt at hv; dsimp only at hv
    split at hv
    · cases hv
    split at hv
    · cases hv
    cases hc : plan.slotLocs[countSlot]? with
    | none => simp only [hc] at hv; cases hv
    | some cntLoc =>
      cases hi : plan.slotLocs[iterSlot]? with
      | none => simp only [hc, hi] at hv; cases hv
      | some iterLoc =>
        simp only [hc, hi] at hv
        have hil := wfAllocPlan_slot_wf hwf hi
        split at hv
        · rename_i pcLoopHead hinit
          have fInit : FlagSafeFragRA bytes pc pcLoopHead := by
            cases iterLoc with
            | reg ir =>
              exact fragRA_single bytes pc pcLoopHead (.xorSelf32 ir) (matchInst_decode trivial hinit)
                rfl rfl (fun _ h => X86Inst.noConfusion h)
            | spill d =>
              dsimp only at hinit
              cases h1 : matchInst bytes pc (.xorSelf32 .rax) with
              | none => simp only [h1] at hinit; cases hinit
              | some pc1 =>
                simp only [h1] at hinit
                exact fragRA_seq
                  (fragRA_single bytes pc pc1 (.xorSelf32 .rax) (matchInst_decode trivial h1) rfl rfl
                    (fun _ h => X86Inst.noConfusion h))
                  (fragRA_single bytes pc1 pcLoopHead (.storeSpill (UInt8.ofNat d) .rax)
                    (matchInst_decode hil hinit) rfl rfl (fun _ h => X86Inst.noConfusion h))
          cases hm1 : matchMaterialize bytes pcLoopHead iterLoc .rax with
          | none => simp only [hm1] at hv; cases hv
          | some p1 =>
            rcases p1 with ⟨ir, pc1⟩; simp only [hm1] at hv
            cases hm2 : matchMaterialize bytes pc1 cntLoc .rcx with
            | none => simp only [hm2] at hv; cases hv
            | some p2 =>
              rcases p2 with ⟨cr, pc2⟩; simp only [hm2] at hv
              cases hcmp : matchInst bytes pc2 (.cmpRR ir cr) with
              | none => simp only [hcmp] at hv; cases hv
              | some pcJae =>
                simp only [hcmp] at hv
                let pcBody := pcJae + 6
                cases hbody : validateStmt plan bytes body pcBody with
                | none => simp only [pcBody] at hbody; simp only [hbody] at hv; cases hv
                | some pcInc =>
                  simp only [pcBody] at hbody; simp only [hbody] at hv
                  have fBody := fragRA_validateStmt hwf body hbody
                  split at hv
                  · rename_i pcJmp hinc
                    have fInc : FlagSafeFragRA bytes pcInc pcJmp := by
                      cases iterLoc with
                      | reg r =>
                        exact fragRA_single bytes pcInc pcJmp (.incReg r) (matchInst_decode trivial hinc)
                          rfl rfl (fun _ h => X86Inst.noConfusion h)
                      | spill d =>
                        dsimp only at hinc
                        cases hi1 : matchInst bytes pcInc (.loadSpill .rax (UInt8.ofNat d)) with
                        | none => simp only [hi1] at hinc; cases hinc
                        | some pcI1 =>
                          simp only [hi1] at hinc
                          cases hi2 : matchInst bytes pcI1 (.incReg .rax) with
                          | none => simp only [hi2] at hinc; cases hinc
                          | some pcI2 =>
                            simp only [hi2] at hinc
                            exact fragRA_seq
                              (fragRA_single bytes pcInc pcI1 (.loadSpill .rax (UInt8.ofNat d))
                                (matchInst_decode hil hi1) rfl rfl (fun _ h => X86Inst.noConfusion h))
                              (fragRA_seq
                                (fragRA_single bytes pcI1 pcI2 (.incReg .rax)
                                  (matchInst_decode trivial hi2) rfl rfl (fun _ h => X86Inst.noConfusion h))
                                (fragRA_single bytes pcI2 pcJmp (.storeSpill (UInt8.ofNat d) .rax)
                                  (matchInst_decode hil hinc) rfl rfl (fun _ h => X86Inst.noConfusion h)))
                    let pcExit := pcJmp + 5
                    split at hv
                    · rename_i hbounds
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
                      let relExit := BitVec.ofNat 32 (pcExit - pcBody)
                      let relBack := BitVec.ofInt 32 ((pcLoopHead : Int) - (pcExit : Int))
                      split at hv
                      · rename_i pcJaeEnd pcJmpEnd hjae hjmp
                        simp only [Option.some.injEq] at hv; subst hv
                        rcases fragRA_seq (fragRA_matchMaterialize hwf hi (by decide) hm1).1
                          (fragRA_matchMaterialize hwf hc (by decide) hm2).1 with ⟨SH, LH, fHdr⟩
                        rcases fragRA_seq fBody fInc with ⟨SBI, LBI, fBodyInc⟩
                        have hdecCmp : decodeAt bytes pc2 = some (.cmpRR ir cr, pcJae) :=
                          matchInst_decode (inst := .cmpRR ir cr) trivial hcmp
                        have hdecJae : decodeAt bytes pcJae = some (.jccRel32 .uge relExit, pcBody) := by
                          have hd := matchInst_decode (inst := .jccRel32 .uge relExit) trivial hjae
                          have hlen : (encodeInst (.jccRel32 .uge relExit)).length = 6 := by
                            simp only [encodeInst, u32ToLeBytes, List.length_append, List.length_cons, List.length_nil]
                          have hpcJE : pcJaeEnd = pcBody := by
                            unfold matchInst at hjae; dsimp only at hjae; split at hjae
                            · simp only [Option.some.injEq] at hjae; rw [← hjae, hlen]
                            · cases hjae
                          simpa [hpcJE] using hd
                        have hdecJmp : decodeAt bytes pcJmp = some (.jmpRel32 relBack, pcExit) := by
                          have hd := matchInst_decode (inst := .jmpRel32 relBack) trivial hjmp
                          have hlen : (encodeInst (.jmpRel32 relBack)).length = 5 := by
                            simp only [encodeInst, u32ToLeBytes, List.length_append, List.length_cons, List.length_nil]
                          have hpcJM : pcJmpEnd = pcExit := by
                            unfold matchInst at hjmp; dsimp only at hjmp; split at hjmp
                            · simp only [Option.some.injEq] at hjmp; rw [← hjmp, hlen]
                            · cases hjmp
                          simpa [hpcJM] using hd
                        have happEx : applyRel32 pcBody relExit = some pcExit := by
                          have h := applyRel32_ofNat_lt (base := pcBody) hbounds.1.1.2
                          have heq : pcBody + (pcExit - pcBody) = pcExit := by omega
                          rwa [heq] at h
                        have happBk : applyRel32 pcExit relBack = some pcLoopHead :=
                          applyRel32_neg_back hbounds.1.2 hbounds.2
                        have fLoop : FlagSafeFragRA bytes pcLoopHead pcExit := by
                          refine ⟨fun p => (SH p ∧ p ≠ pc2) ∨ p = pc2 ∨ (SBI p ∧ p ≠ pcJmp) ∨ p = pcJmp,
                                  fun p => LH p ∨ p = pcJae ∨ LBI p, {
                            entry_safe := ?_
                            safe_step := ?_
                            live_step := ?_
                          }⟩
                          · by_cases h : pcLoopHead = pc2
                            · exact Or.inr (Or.inl h)
                            · exact Or.inl ⟨fHdr.entry_safe, h⟩
                          · intro p hp _
                            have liftHdr : ∀ q, SH q ∨ q = pc2 →
                                ((SH q ∧ q ≠ pc2) ∨ q = pc2 ∨ (SBI q ∧ q ≠ pcJmp) ∨ q = pcJmp) ∨
                                q = pcExit := by
                              intro q hq
                              by_cases hq2 : q = pc2
                              · exact Or.inl (Or.inr (Or.inl hq2))
                              · rcases hq with hS | he
                                · exact Or.inl (Or.inl ⟨hS, hq2⟩)
                                · exact False.elim (hq2 he)
                            have liftBI : ∀ q, SBI q ∨ q = pcJmp →
                                ((SH q ∧ q ≠ pc2) ∨ q = pc2 ∨ (SBI q ∧ q ≠ pcJmp) ∨ q = pcJmp) ∨
                                q = pcExit := by
                              intro q hq
                              by_cases hqj : q = pcJmp
                              · exact Or.inl (Or.inr (Or.inr (Or.inr hqj)))
                              · rcases hq with hS | he
                                · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hS, hqj⟩)))
                                · exact False.elim (hqj he)
                            rcases hp with ⟨hH, hne2⟩ | rfl | ⟨hBI, hnej⟩ | rfl
                            · rcases fHdr.safe_step p hH hne2 with ⟨inst, nextPc, hd, hnc, hn⟩
                              refine ⟨inst, nextPc, hd, hnc, ?_⟩
                              cases hdef : flagDefiningRA inst with
                              | true =>
                                simp only [hdef, ↓reduceIte] at hn ⊢
                                rcases hn with hL | hS | he
                                · exact Or.inl (Or.inl hL)
                                · exact Or.inr (liftHdr nextPc (Or.inl hS))
                                · exact Or.inr (liftHdr nextPc (Or.inr he))
                              | false =>
                                simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
                                cases inst with
                                | ret => trivial
                                | jmpRel32 r => intro tgt ht; exact liftHdr tgt (hn tgt ht)
                                | _ => exact liftHdr nextPc hn
                            · refine ⟨.cmpRR ir cr, pcJae, hdecCmp, rfl, ?_⟩
                              simp only [flagDefiningRA, ↓reduceIte]
                              exact Or.inl (Or.inr (Or.inl trivial))
                            · rcases fBodyInc.safe_step p hBI hnej with ⟨inst, nextPc, hd, hnc, hn⟩
                              refine ⟨inst, nextPc, hd, hnc, ?_⟩
                              cases hdef : flagDefiningRA inst with
                              | true =>
                                simp only [hdef, ↓reduceIte] at hn ⊢
                                rcases hn with hL | hS | he
                                · exact Or.inl (Or.inr (Or.inr hL))
                                · exact Or.inr (liftBI nextPc (Or.inl hS))
                                · exact Or.inr (liftBI nextPc (Or.inr he))
                              | false =>
                                simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
                                cases inst with
                                | ret => trivial
                                | jmpRel32 r => intro tgt ht; exact liftBI tgt (hn tgt ht)
                                | _ => exact liftBI nextPc hn
                            · refine ⟨.jmpRel32 relBack, pcExit, hdecJmp, rfl, ?_⟩
                              simp only [flagDefiningRA, Bool.false_eq_true, ↓reduceIte]
                              intro tgt ht
                              rw [happBk] at ht; simp only [Option.some.injEq] at ht; subst ht
                              exact liftHdr pcLoopHead (Or.inl fHdr.entry_safe)
                          · intro p hp
                            have liftLH : ∀ q, LH q ∨ SH q ∨ q = pc2 →
                                (LH q ∨ q = pcJae ∨ LBI q) ∨
                                ((SH q ∧ q ≠ pc2) ∨ q = pc2 ∨ (SBI q ∧ q ≠ pcJmp) ∨ q = pcJmp) ∨
                                q = pcExit := by
                              intro q hq
                              rcases hq with hL | hS | he
                              · exact Or.inl (Or.inl hL)
                              · by_cases hq2 : q = pc2
                                · exact Or.inr (Or.inl (Or.inr (Or.inl hq2)))
                                · exact Or.inr (Or.inl (Or.inl ⟨hS, hq2⟩))
                              · exact Or.inr (Or.inl (Or.inr (Or.inl he)))
                            have liftLBI : ∀ q, LBI q ∨ SBI q ∨ q = pcJmp →
                                (LH q ∨ q = pcJae ∨ LBI q) ∨
                                ((SH q ∧ q ≠ pc2) ∨ q = pc2 ∨ (SBI q ∧ q ≠ pcJmp) ∨ q = pcJmp) ∨
                                q = pcExit := by
                              intro q hq
                              rcases hq with hL | hS | he
                              · exact Or.inl (Or.inr (Or.inr hL))
                              · by_cases hqj : q = pcJmp
                                · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hqj))))
                                · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hS, hqj⟩))))
                              · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr he))))
                            rcases hp with hH | rfl | hBI
                            · rcases fHdr.live_step p hH with ⟨inst, nextPc, hd, hncl, hn⟩
                              refine ⟨inst, nextPc, hd, hncl, ?_⟩
                              cases inst with
                              | ret => trivial
                              | jmpRel32 r => intro tgt ht; exact liftLH tgt (hn tgt ht)
                              | jccRel32 _ r => exact ⟨liftLH nextPc hn.1, fun tgt ht => liftLH tgt (hn.2 tgt ht)⟩
                              | _ => exact liftLH nextPc hn
                            · refine ⟨.jccRel32 .uge relExit, pcBody, hdecJae, rfl, ?_, ?_⟩
                              · exact liftLBI pcBody (Or.inr (Or.inl fBodyInc.entry_safe))
                              · intro tgt ht
                                rw [happEx] at ht; simp only [Option.some.injEq] at ht
                                exact Or.inr (Or.inr ht.symm)
                            · rcases fBodyInc.live_step p hBI with ⟨inst, nextPc, hd, hncl, hn⟩
                              refine ⟨inst, nextPc, hd, hncl, ?_⟩
                              cases inst with
                              | ret => trivial
                              | jmpRel32 r => intro tgt ht; exact liftLBI tgt (hn tgt ht)
                              | jccRel32 _ r => exact ⟨liftLBI nextPc hn.1, fun tgt ht => liftLBI tgt (hn.2 tgt ht)⟩
                              | _ => exact liftLBI nextPc hn
                        exact fragRA_seq fInit fLoop
                      · cases hv
                    · cases hv
                  · cases hv
        · cases hv
  | .seq s1 s2, pc, pc', hv => by
    unfold validateStmt at hv
    cases h1 : validateStmt plan bytes s1 pc with
    | none => simp only [h1] at hv; cases hv
    | some pc1 =>
      simp only [h1] at hv
      exact fragRA_seq (fragRA_validateStmt hwf s1 h1) (fragRA_validateStmt hwf s2 hv)

private theorem fragRA_validatePrologue {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8} {pcBody : Nat}
    (hv : validatePrologue plan bytes = some pcBody) :
    FlagSafeFragRA bytes 0 pcBody := by
  unfold validatePrologue at hv
  cases h1 : matchPushList bytes plan.savedCalleeRegs 0 with
  | none => simp only [h1] at hv; cases hv
  | some pc1 =>
    simp only [h1] at hv
    split at hv
    · rename_i pcA0 hfr
      have fFrame : FlagSafeFragRA bytes pc1 pcA0 := by
        split at hfr
        · cases hp2 : matchInst bytes pc1 (.pushReg .rbp) with
          | none => simp only [hp2] at hfr; cases hfr
          | some pc2 =>
            simp only [hp2] at hfr
            cases hp3 : matchInst bytes pc2 (.movRR .rbp .rsp) with
            | none => simp only [hp3] at hfr; cases hfr
            | some pc3 =>
              simp only [hp3] at hfr
              exact fragRA_seq
                (fragRA_single bytes pc1 pc2 (.pushReg .rbp) (matchInst_decode trivial hp2) rfl rfl
                  (fun _ h => X86Inst.noConfusion h))
                (fragRA_seq
                  (fragRA_single bytes pc2 pc3 (.movRR .rbp .rsp) (matchInst_decode trivial hp3) rfl rfl
                    (fun _ h => X86Inst.noConfusion h))
                  (fragRA_single bytes pc3 pcA0 (.aluRI8 .sub .rsp _) (matchInst_decode trivial hfr) rfl rfl
                    (fun _ h => X86Inst.noConfusion h)))
        · simp only [Option.some.injEq] at hfr; subst hfr; exact fragRA_empty bytes pc1
      cases h0 : plan.slotLocs[0]? with
      | none => simp only [h0] at hv; cases hv
      | some l0 =>
        cases h1s : plan.slotLocs[1]? with
        | none => simp only [h0, h1s] at hv; cases hv
        | some l1 =>
          cases h2s : plan.slotLocs[2]? with
          | none => simp only [h0, h1s, h2s] at hv; cases hv
          | some l2 =>
            cases h3s : plan.slotLocs[3]? with
            | none => simp only [h0, h1s, h2s, h3s] at hv; cases hv
            | some l3 =>
              simp only [h0, h1s, h2s, h3s] at hv
              cases ha1 : matchStoreSlot bytes pcA0 l0 .rdi with
              | none => simp only [ha1] at hv; cases hv
              | some pcA1 =>
                simp only [ha1] at hv
                cases ha2 : matchStoreSlot bytes pcA1 l1 .rsi with
                | none => simp only [ha2] at hv; cases hv
                | some pcA2 =>
                  simp only [ha2] at hv
                  cases ha3 : matchStoreSlot bytes pcA2 l2 .rdx with
                  | none => simp only [ha3] at hv; cases hv
                  | some pcA3 =>
                    simp only [ha3] at hv
                    exact fragRA_seq (fragRA_matchPushList h1)
                      (fragRA_seq fFrame
                        (fragRA_seq (fragRA_matchStoreSlot hwf h0 ha1)
                          (fragRA_seq (fragRA_matchStoreSlot hwf h1s ha2)
                            (fragRA_seq (fragRA_matchStoreSlot hwf h2s ha3)
                              (fragRA_matchStoreSlot hwf h3s hv)))))
    · cases hv

private theorem fragRA_validateEpilogue {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {retSlot : Nat} {bytes : List UInt8} {pcEpi pcEnd : Nat}
    (hv : validateEpilogue plan retSlot bytes pcEpi = some pcEnd) :
    ∃ (SafePC LivePC : Nat → Prop), SafePC pcEpi ∧ FlagSafeCfgRA bytes SafePC LivePC := by
  unfold validateEpilogue at hv; dsimp only at hv
  cases hr : plan.slotLocs[retSlot]? with
  | none => simp only [hr] at hv; cases hv
  | some retLoc =>
    simp only [hr] at hv
    cases h1 : matchLoadSlot bytes pcEpi retLoc .rax with
    | none => simp only [h1] at hv; cases hv
    | some pc1 =>
      simp only [h1] at hv
      split at hv
      · rename_i pcPops hfr
        have fFrame : FlagSafeFragRA bytes pc1 pcPops := by
          split at hfr
          · cases ha : matchInst bytes pc1 (.aluRI8 .add .rsp (BitVec.ofNat 8 plan.frameBytes)) with
            | none => simp only [ha] at hfr; cases hfr
            | some pc2 =>
              simp only [ha] at hfr
              exact fragRA_seq
                (fragRA_single bytes pc1 pc2 (.aluRI8 .add .rsp _) (matchInst_decode trivial ha) rfl rfl
                  (fun _ h => X86Inst.noConfusion h))
                (fragRA_single bytes pc2 pcPops (.popReg .rbp) (matchInst_decode trivial hfr) rfl rfl
                  (fun _ h => X86Inst.noConfusion h))
          · simp only [Option.some.injEq] at hfr; subst hfr; exact fragRA_empty bytes pc1
        cases hpops : matchPopList bytes plan.savedCalleeRegs.reverse pcPops with
        | none => simp only [hpops] at hv; cases hv
        | some pcRet =>
          simp only [hpops] at hv
          rcases fragRA_seq (fragRA_matchLoadSlot hwf hr h1)
            (fragRA_seq fFrame (fragRA_matchPopList hpops)) with ⟨SP, LP, fPre⟩
          have hdecRet : decodeAt bytes pcRet = some (.ret, pcEnd) := matchInst_decode trivial hv
          refine ⟨fun p => (SP p ∧ p ≠ pcRet) ∨ p = pcRet, LP, ?_, ?_⟩
          · by_cases h : pcEpi = pcRet
            · exact Or.inr h
            · exact Or.inl ⟨fPre.entry_safe, h⟩
          · refine ⟨?_, ?_⟩
            · intro p hp
              have lift : ∀ q, SP q ∨ q = pcRet → (SP q ∧ q ≠ pcRet) ∨ q = pcRet := by
                intro q hq
                by_cases hqr : q = pcRet
                · exact Or.inr hqr
                · rcases hq with hS | he
                  · exact Or.inl ⟨hS, hqr⟩
                  · exact False.elim (hqr he)
              rcases hp with ⟨hS, hner⟩ | rfl
              · rcases fPre.safe_step p hS hner with ⟨inst, nextPc, hd, hnc, hn⟩
                refine ⟨inst, nextPc, hd, hnc, ?_⟩
                cases hdef : flagDefiningRA inst with
                | true =>
                  simp only [hdef, ↓reduceIte] at hn ⊢
                  rcases hn with hL | hS' | he
                  · exact Or.inl hL
                  · exact Or.inr (lift nextPc (Or.inl hS'))
                  · exact Or.inr (lift nextPc (Or.inr he))
                | false =>
                  simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
                  cases inst with
                  | ret => trivial
                  | jmpRel32 r => intro tgt ht; exact lift tgt (hn tgt ht)
                  | _ => exact lift nextPc hn
              · exact ⟨.ret, pcEnd, hdecRet, rfl, by simp only [flagDefiningRA, Bool.false_eq_true, ↓reduceIte]⟩
            · intro p hp
              have liftL : ∀ q, LP q ∨ SP q ∨ q = pcRet →
                  LP q ∨ ((SP q ∧ q ≠ pcRet) ∨ q = pcRet) := by
                intro q hq
                rcases hq with hL | hS | he
                · exact Or.inl hL
                · by_cases hqr : q = pcRet
                  · exact Or.inr (Or.inr hqr)
                  · exact Or.inr (Or.inl ⟨hS, hqr⟩)
                · exact Or.inr (Or.inr he)
              rcases fPre.live_step p hp with ⟨inst, nextPc, hd, hncl, hn⟩
              refine ⟨inst, nextPc, hd, hncl, ?_⟩
              cases inst with
              | ret => trivial
              | jmpRel32 r => intro tgt ht; exact liftL tgt (hn tgt ht)
              | jccRel32 _ r => exact ⟨liftL nextPc hn.1, fun tgt ht => liftL tgt (hn.2 tgt ht)⟩
              | _ => exact liftL nextPc hn
      · cases hv

private theorem fragRA_close {code : List UInt8} {a b : Nat}
    (hf : FlagSafeFragRA code a b) {Safe2 Live2 : Nat → Prop}
    (hb : Safe2 b) (hcfg2 : FlagSafeCfgRA code Safe2 Live2) :
    ∃ (SafePC LivePC : Nat → Prop), SafePC a ∧ FlagSafeCfgRA code SafePC LivePC := by
  rcases hf with ⟨S1, L1, f⟩
  refine ⟨fun p => (S1 p ∧ p ≠ b) ∨ Safe2 p, fun p => L1 p ∨ Live2 p, ?_, ?_⟩
  · by_cases h : a = b
    · subst h; exact Or.inr hb
    · exact Or.inl ⟨f.entry_safe, h⟩
  · refine ⟨?_, ?_⟩
    · intro p hp
      have lift : ∀ q, S1 q ∨ q = b → (S1 q ∧ q ≠ b) ∨ Safe2 q := by
        intro q hq
        by_cases hqb : q = b
        · subst hqb; exact Or.inr hb
        · rcases hq with hS | he
          · exact Or.inl ⟨hS, hqb⟩
          · exact False.elim (hqb he)
      rcases hp with ⟨h1, hneb⟩ | h2
      · rcases f.safe_step p h1 hneb with ⟨inst, nextPc, hd, hnc, hn⟩
        refine ⟨inst, nextPc, hd, hnc, ?_⟩
        cases hdef : flagDefiningRA inst with
        | true =>
          simp only [hdef, ↓reduceIte] at hn ⊢
          rcases hn with hL | hS | he
          · exact Or.inl (Or.inl hL)
          · exact Or.inr (lift nextPc (Or.inl hS))
          · exact Or.inr (lift nextPc (Or.inr he))
        | false =>
          simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
          cases inst with
          | ret => trivial
          | jmpRel32 r => intro tgt ht; exact lift tgt (hn tgt ht)
          | _ => exact lift nextPc hn
      · rcases hcfg2.safe_step p h2 with ⟨inst, nextPc, hd, hnc, hn⟩
        refine ⟨inst, nextPc, hd, hnc, ?_⟩
        cases hdef : flagDefiningRA inst with
        | true =>
          simp only [hdef, ↓reduceIte] at hn ⊢
          rcases hn with hL | hS
          · exact Or.inl (Or.inr hL)
          · exact Or.inr (Or.inr hS)
        | false =>
          simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
          cases inst with
          | ret => trivial
          | jmpRel32 r => intro tgt ht; exact Or.inr (hn tgt ht)
          | _ => exact Or.inr hn
    · intro p hp
      have liftL1 : ∀ q, L1 q ∨ S1 q ∨ q = b →
          (L1 q ∨ Live2 q) ∨ ((S1 q ∧ q ≠ b) ∨ Safe2 q) := by
        intro q hq
        rcases hq with hL | hS | he
        · exact Or.inl (Or.inl hL)
        · by_cases hqb : q = b
          · subst hqb; exact Or.inr (Or.inr hb)
          · exact Or.inr (Or.inl ⟨hS, hqb⟩)
        · subst he; exact Or.inr (Or.inr hb)
      have liftL2 : ∀ q, Live2 q ∨ Safe2 q →
          (L1 q ∨ Live2 q) ∨ ((S1 q ∧ q ≠ b) ∨ Safe2 q) := by
        intro q hq
        rcases hq with hL | hS
        · exact Or.inl (Or.inr hL)
        · exact Or.inr (Or.inr hS)
      rcases hp with h1 | h2
      · rcases f.live_step p h1 with ⟨inst, nextPc, hd, hncl, hn⟩
        refine ⟨inst, nextPc, hd, hncl, ?_⟩
        cases inst with
        | ret => trivial
        | jmpRel32 r => intro tgt ht; exact liftL1 tgt (hn tgt ht)
        | jccRel32 _ r => exact ⟨liftL1 nextPc hn.1, fun tgt ht => liftL1 tgt (hn.2 tgt ht)⟩
        | _ => exact liftL1 nextPc hn
      · rcases hcfg2.live_step p h2 with ⟨inst, nextPc, hd, hncl, hn⟩
        refine ⟨inst, nextPc, hd, hncl, ?_⟩
        cases inst with
        | ret => trivial
        | jmpRel32 r => intro tgt ht; exact liftL2 tgt (hn tgt ht)
        | jccRel32 _ r => exact ⟨liftL2 nextPc hn.1, fun tgt ht => liftL2 tgt (hn.2 tgt ht)⟩
        | _ => exact liftL2 nextPc hn

/-- **Main Structural Invariant (`validateRegAllocProg_flagSafeCfg`)**:
EVERY machine-code image accepted by `X86_64RegAllocSem.validateRegAllocProg` admits a closed
`FlagSafeCfgRA` covering entry `pc = 0` with zero stale-flag reads. -/
theorem validateRegAllocProg_flagSafeCfg (plan : RegAllocPlan) (prog : RegAllocProg)
    (bytes : List UInt8) (hval : validateRegAllocProg plan prog bytes = true) :
    ∃ (SafePC LivePC : Nat → Prop), SafePC 0 ∧ FlagSafeCfgRA bytes SafePC LivePC := by
  unfold validateRegAllocProg at hval
  cases hwf : wfAllocPlan prog.numSlots plan with
  | false => simp only [hwf, Bool.not_false, ↓reduceIte] at hval; exact Bool.noConfusion hval
  | true =>
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval
    split at hval
    · exact Bool.noConfusion hval
    cases hdef : checkDefInit [0, 1, 2, 3] prog.body with
    | none => simp only [hdef] at hval; exact Bool.noConfusion hval
    | some defOut =>
      simp only [hdef] at hval
      split at hval
      · exact Bool.noConfusion hval
      cases hpro : validatePrologue plan bytes with
      | none => simp only [hpro] at hval; exact Bool.noConfusion hval
      | some pcBody =>
        simp only [hpro] at hval
        cases hbody : validateStmt plan bytes prog.body pcBody with
        | none => simp only [hbody] at hval; exact Bool.noConfusion hval
        | some pcEpi =>
          simp only [hbody] at hval
          cases hepi : validateEpilogue plan prog.retSlot bytes pcEpi with
          | none => simp only [hepi] at hval; exact Bool.noConfusion hval
          | some pcEnd =>
            have fPro := fragRA_validatePrologue hwf hpro
            have fBody := fragRA_validateStmt hwf prog.body hbody
            rcases fragRA_validateEpilogue hwf hepi with ⟨SafeE, LiveE, hE0, hcfgE⟩
            exact fragRA_close (fragRA_seq fPro fBody) hE0 hcfgE

/-- **Main Soundness Theorem 1 (`validateRegAllocProg_strict_flags_equiv`)**:
For EVERY `(plan, prog, bytes)` accepted by `validateRegAllocProg`, executing `fuel` steps
under strict flag-clearing semantics (`execX86StrictFlags`, starting from `flags := none`,
clearing `flags := none` on every ALU/mul/shift/inc/xorSelf32 instruction, and failing closed
on any stale flag read) agrees bit-for-bit on `(regs, mem, pc, halted, steps)` with `execX86`
from ANY initial `fl0 : X86Flags`! -/
theorem validateRegAllocProg_strict_flags_equiv (plan : RegAllocPlan) (prog : RegAllocProg)
    (bytes : List UInt8) (hval : validateRegAllocProg plan prog bytes = true)
    (fuel : Nat) (regs : RegFile) (mem : Mem) (fl0 : X86Flags) :
    let st0  : RegAllocState := ⟨regs, fl0, 0, mem, false, 0⟩
    let stS0 : StrictRAState := ⟨regs, none, 0, mem, false, 0⟩
    match execX86 bytes fuel st0, execX86StrictFlags bytes fuel stS0 with
    | none, none => True
    | some st', some stS' => raStatesAgree st' stS'
    | _, _ => False := by
  rcases validateRegAllocProg_flagSafeCfg plan prog bytes hval with ⟨SafePC, LivePC, h0, hcfg⟩
  exact execX86_equiv_strictFlags_of_cfg hcfg fuel
    ⟨regs, fl0, 0, mem, false, 0⟩ ⟨regs, none, 0, mem, false, 0⟩
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (Or.inr (Or.inl h0))

end RegAlloc

/-! ============================================================================
    SHARED CURSOR HELPERS (Used by Sections 2 and 3)
    ============================================================================ -/

section CursorHelpers

open X86_64CallLinkSem (CursorMatches hasBytesAt consumeBytes consumeBytesAt popFromRest
  isEmptyChunks isEmptyRest PopRes ScanRes ScanResPc)
open X86_64RegAllocLinkedSem (popOneByte readRel32At ReadRel32Res)
open X86_64RegAllocSem (u32ToLeBytes leBytesToU32)

private theorem popFromRest_flat :
    ∀ (rest : List (List UInt8)) (b : UInt8) (bs : List UInt8) (rs : List (List UInt8)),
      popFromRest rest = .some b bs rs →
      rest.flatten = b :: (bs ++ rs.flatten)
  | [], _, _, _, h => by cases h
  | (b0 :: bs0) :: cs, b, bs, rs, h => by
    simp only [popFromRest, PopRes.some.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  | [] :: cs, b, bs, rs, h => by
    simp only [popFromRest] at h
    simpa [List.flatten] using popFromRest_flat cs b bs rs h

private theorem consumeBytes_flat (expected : List UInt8) :
    ∀ (cur : List UInt8) (rest : List (List UInt8)) (cur' : List UInt8) (rest' : List (List UInt8)),
      consumeBytes expected cur rest = .ok cur' rest' →
      cur ++ rest.flatten = expected ++ (cur' ++ rest'.flatten) := by
  induction expected with
  | nil =>
    intro cur rest cur' rest' h
    simp only [consumeBytes, ScanRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | cons e es ih =>
    intro cur rest cur' rest' h
    cases cur with
    | cons b bs =>
      simp only [consumeBytes] at h
      cases hbeq : (b == e) with
      | false => simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hbeq, ↓reduceIte] at h
        have hbe : b = e := eq_of_beq hbeq; subst hbe
        simp only [List.cons_append, ih bs rest cur' rest' h]
    | nil =>
      simp only [consumeBytes] at h
      cases hp : popFromRest rest with
      | none => simp only [hp] at h; cases h
      | some b bs rs =>
        simp only [hp] at h
        cases hbeq : (b == e) with
        | false => simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h; cases h
        | true =>
          simp only [hbeq, ↓reduceIte] at h
          have hbe : b = e := eq_of_beq hbeq; subst hbe
          have hpop := popFromRest_flat rest b bs rs hp
          have htail := ih bs rs cur' rest' h
          simp only [List.nil_append, hpop, htail, List.cons_append]

private theorem cursor_consumeBytesAt {code : List UInt8}
    {cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' : Nat}
    {expected : List UInt8}
    (hm : CursorMatches code cur rest pc)
    (hcon : consumeBytesAt expected cur rest pc = .ok cur' rest' pc') :
    hasBytesAt code pc expected ∧ CursorMatches code cur' rest' pc' ∧
    pc' = pc + expected.length ∧ pc' < 2 ^ 31 := by
  unfold consumeBytesAt at hcon
  cases hc : consumeBytes expected cur rest with
  | err => simp only [hc] at hcon; cases hcon
  | ok c1 r1 =>
    simp only [hc] at hcon
    split at hcon
    · rename_i hlt
      simp only [ScanResPc.ok.injEq] at hcon
      rcases hcon with ⟨rfl, rfl, rfl⟩
      rcases hm with ⟨hdrop, hle⟩
      have hflat := consumeBytes_flat expected cur rest c1 r1 hc
      have hdrop_eq : code.drop pc = expected ++ (c1 ++ r1.flatten) := by rw [hdrop, hflat]
      have hdrop' : code.drop (pc + expected.length) = c1 ++ r1.flatten := by
        have hd := congrArg (List.drop expected.length) hdrop_eq
        rw [List.drop_drop, List.drop_left] at hd
        simpa [Nat.add_comm] using hd
      have hle' : pc + expected.length ≤ code.length := by
        have hlen := congrArg List.length hdrop_eq
        simp only [List.length_drop, List.length_append] at hlen; omega
      refine ⟨?_, ⟨hdrop', hle'⟩, rfl, hlt⟩
      unfold hasBytesAt; rw [hdrop_eq, hdrop']
    · cases hcon

private theorem popOneByte_flat :
    ∀ (cur : List UInt8) (rest : List (List UInt8)) (b : UInt8) (c' : List UInt8) (r' : List (List UInt8)),
      popOneByte cur rest = some (b, c', r') →
      cur ++ rest.flatten = b :: (c' ++ r'.flatten)
  | b0 :: bs0, rest, b, c', r', h => by
    simp only [popOneByte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  | [], [], _, _, _, h => by cases h
  | [], [] :: rs, b, c', r', h => by
    simp only [popOneByte] at h
    simpa [List.flatten] using popOneByte_flat [] rs b c' r' h
  | [], (b0 :: bs0) :: rs, b, c', r', h => by
    simp only [popOneByte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl

private theorem u32ToLeBytes_leBytesToU32_local (b0 b1 b2 b3 : UInt8) :
    u32ToLeBytes (leBytesToU32 b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  have hb0 : UInt8.ofBitVec ((leBytesToU32 b0 b1 b2 b3).extractLsb' 0 8) = b0 := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold leBytesToU32
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, Nat.zero_add]
    simp [hi, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  have hb1 : UInt8.ofBitVec ((leBytesToU32 b0 b1 b2 b3).extractLsb' 8 8) = b1 := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold leBytesToU32
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]
    simp [hi, show i < 32 by omega, show 8 + i < 32 by omega, show ¬(8 + i < 8) by omega,
      show 8 + i < 16 by omega, show 8 + i < 24 by omega, show 8 + i - 8 = i by omega]
  have hb2 : UInt8.ofBitVec ((leBytesToU32 b0 b1 b2 b3).extractLsb' 16 8) = b2 := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold leBytesToU32
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]
    have hge0 : b0.toBitVec.getLsbD (16 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have hge1 : b1.toBitVec.getLsbD (16 + i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hi, hge0, hge1, show i < 32 by omega, show 16 + i < 32 by omega,
      show ¬(16 + i < 8) by omega, show ¬(16 + i < 16) by omega,
      show 16 + i < 24 by omega, show 16 + i - 16 = i by omega]
  have hb3 : UInt8.ofBitVec ((leBytesToU32 b0 b1 b2 b3).extractLsb' 24 8) = b3 := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold leBytesToU32
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]
    have hge0 : b0.toBitVec.getLsbD (24 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have hge1 : b1.toBitVec.getLsbD (24 + i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have hge2 : b2.toBitVec.getLsbD (24 + i - 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hi, hge0, hge1, hge2, show i < 32 by omega, show 24 + i < 32 by omega,
      show ¬(24 + i < 8) by omega, show ¬(24 + i < 16) by omega,
      show ¬(24 + i < 24) by omega, show 24 + i - 24 = i by omega]
  unfold u32ToLeBytes
  rw [hb0, hb1, hb2, hb3]

private theorem cursor_readRel32At {code : List UInt8}
    {cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' : Nat}
    {rel32 : BitVec 32}
    (hm : CursorMatches code cur rest pc)
    (hr : readRel32At cur rest pc = .ok cur' rest' pc' rel32) :
    hasBytesAt code pc (u32ToLeBytes rel32) ∧ CursorMatches code cur' rest' pc' ∧
    pc' = pc + 4 ∧ pc' < 2 ^ 31 := by
  unfold readRel32At at hr
  cases h0 : popOneByte cur rest with
  | none => simp only [h0] at hr; cases hr
  | some p0 =>
    rcases p0 with ⟨b0, c0, r0⟩; simp only [h0] at hr
    cases h1 : popOneByte c0 r0 with
    | none => simp only [h1] at hr; cases hr
    | some p1 =>
      rcases p1 with ⟨b1, c1, r1⟩; simp only [h1] at hr
      cases h2 : popOneByte c1 r1 with
      | none => simp only [h2] at hr; cases hr
      | some p2 =>
        rcases p2 with ⟨b2, c2, r2⟩; simp only [h2] at hr
        cases h3 : popOneByte c2 r2 with
        | none => simp only [h3] at hr; cases hr
        | some p3 =>
          rcases p3 with ⟨b3, c3, r3⟩; simp only [h3] at hr
          split at hr
          · rename_i hlt
            simp only [ReadRel32Res.ok.injEq] at hr
            rcases hr with ⟨rfl, rfl, rfl, rfl⟩
            rcases hm with ⟨hdrop, hle⟩
            have hf0 := popOneByte_flat cur rest b0 c0 r0 h0
            have hf1 := popOneByte_flat c0 r0 b1 c1 r1 h1
            have hf2 := popOneByte_flat c1 r1 b2 c2 r2 h2
            have hf3 := popOneByte_flat c2 r2 b3 c3 r3 h3
            have hdrop_eq : code.drop pc = [b0, b1, b2, b3] ++ (c3 ++ r3.flatten) := by
              rw [hdrop, hf0, hf1, hf2, hf3]; rfl
            have hdrop' : code.drop (pc + 4) = c3 ++ r3.flatten := by
              have hd := congrArg (List.drop 4) hdrop_eq
              rw [List.drop_drop] at hd
              simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero] at hd
              simpa [Nat.add_comm] using hd
            have hle' : pc + 4 ≤ code.length := by
              have hlen := congrArg List.length hdrop_eq
              simp only [List.length_drop, List.length_append, List.length_cons, List.length_nil] at hlen
              omega
            refine ⟨?_, ⟨hdrop', hle'⟩, rfl, hlt⟩
            rw [u32ToLeBytes_leBytesToU32_local]
            unfold hasBytesAt
            have hlen4 : ([b0, b1, b2, b3] : List UInt8).length = 4 := rfl
            rw [hlen4, hdrop_eq, hdrop']
          · cases hr

end CursorHelpers

/-! ============================================================================
    SECTION 2: `X86_64RegAllocLinkedSem` — Strict Flag-Clearing Equivalence
    ============================================================================ -/

namespace RegAllocLinked

open X86_64RegAllocSem (Gpr RegFile X86Flags CondCode X86Inst applyRel32 wfInst
  evalCond u32ToLeBytes)
open X86_64RegAllocLinkedSem (LinkedX86Inst wfLinkedInst encodeLinkedInst decodeLinkedAt
  decodeLinkedAt_of_hasBytesAt RALinkedState RAHavoc RALinkedCallee RALinkedPlan RALinkedSlotLoc
  stepRANonCall StepRALinked ExecRALinked wfRALinkedSlotLoc wfRALinkedPlan
  loadSpillInst storeSpillInst subRspInst addRspInst emitMovImmInsts
  loadLocToRegInsts storeRegToLocInsts binOpCoreInsts loadMemCoreInst bswapLoadInsts
  storeMemCoreInst bswapStoreInsts raArgGprs raTestInsts prologueSaveInsts epilogueRestoreInsts
  consumeLinkedInsts validateCallArgLoads validatePrologueArgs validateRALinkedStmt
  validateRALinked readRel32At)
open X86_64CallLinkSem (CursorMatches hasBytesAt hasBytesAt_append consumeBytesAt LinkEntry
  ScalarBinOp LoadWidth)
open X86_64StoreWorldSem (StoreWidth StoreWorldStmt StoreWorldProg)
open NobleMemSem (Mem MemRange)

/-- Instructions in `LinkedX86Inst` that clobber or invalidate flags on real x86-64 hardware.
CRITICAL: `.bswap16Reg r` encodes `rol r16, 8` (`0x66 [0x41] 0xc1 modrm 0x08`), which modifies
CF/OF on x86-64 hardware, and `.callRel32` havocs all flags across the call boundary! -/
def flagClobberingLinked : LinkedX86Inst → Bool
  | .base inst     => flagClobberingRA inst
  | .bswap16Reg _  => true
  | .callRel32 _   => true
  | _              => false

/-- Instructions in `LinkedX86Inst` that define valid architectural condition flags (`cmp`/`test`). -/
def flagDefiningLinked : LinkedX86Inst → Bool
  | .base inst => flagDefiningRA inst
  | _          => false

/-- Instructions in `LinkedX86Inst` that read architectural condition flags (`setcc`/`jcc`). -/
def flagConsumingLinked : LinkedX86Inst → Bool
  | .base inst => flagConsumingRA inst
  | _          => false

/-- Instructions in `LinkedX86Inst` that genuinely preserve architectural flags on x86-64 hardware
(`mov`, `push`, `pop`, `load`/`store`, `bswap32`, `bswap64`, `jmp`, `ret`). -/
def flagPreservingLinked : LinkedX86Inst → Bool
  | inst => !(flagClobberingLinked inst || flagDefiningLinked inst || flagConsumingLinked inst)

/-- Disjoint 4-way partition of `LinkedX86Inst` flag behavior. -/
theorem linked_flag_class_partition (inst : LinkedX86Inst) :
    (flagClobberingLinked inst = true ∧ flagDefiningLinked inst = false ∧
     flagConsumingLinked inst = false ∧ flagPreservingLinked inst = false) ∨
    (flagClobberingLinked inst = false ∧ flagDefiningLinked inst = true ∧
     flagConsumingLinked inst = false ∧ flagPreservingLinked inst = false) ∨
    (flagClobberingLinked inst = false ∧ flagDefiningLinked inst = false ∧
     flagConsumingLinked inst = true ∧ flagPreservingLinked inst = false) ∨
    (flagClobberingLinked inst = false ∧ flagDefiningLinked inst = false ∧
     flagConsumingLinked inst = false ∧ flagPreservingLinked inst = true) := by
  cases inst with
  | base b =>
    rcases ra_flag_class_partition b with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, h2, h3, by simp [flagPreservingLinked, flagClobberingLinked, flagDefiningLinked, flagConsumingLinked, h1, h2, h3]⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3, by simp [flagPreservingLinked, flagClobberingLinked, flagDefiningLinked, flagConsumingLinked, h1, h2, h3]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, by simp [flagPreservingLinked, flagClobberingLinked, flagDefiningLinked, flagConsumingLinked, h1, h2, h3]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, by simp [flagPreservingLinked, flagClobberingLinked, flagDefiningLinked, flagConsumingLinked, h1, h2, h3]⟩))
  | callRel32 _ => exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  | bswap16Reg _ => exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  | loadMemSub _ _ _ _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  | storeMemSub _ _ _ _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  | bswap32Reg _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  | bswap64Reg _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  | loadSpillNeg128 _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  | storeSpillNeg128 _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  | loadSpill32 _ _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
  | storeSpill32 _ _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))

/-- Strict flag-clearing machine state for `X86_64RegAllocLinkedSem`: pairs `RALinkedState` with
`flagsOpt : Option X86Flags` (`none` when undefined or clobbered; `some f` when validly defined). -/
structure StrictRALinkedState where
  base     : RALinkedState
  flagsOpt : Option X86Flags

/-- Strict non-call instruction step:
- Flag-consuming (`setcc`/`jcc`): fails closed (`none`) if `st.flagsOpt = none`; otherwise evaluates
  using the live flags `f` and preserves `some f`.
- Flag-clobbering (`alu*`/`imul`/`shift*`/`inc`/`xorSelf32`/`bswap16Reg`): clears `flagsOpt := none`.
- Flag-defining (`cmp*`/`testSelf`): sets `flagsOpt := some st'.flags`.
- Flag-preserving (`mov`/`push`/`pop`/`load`/`store`/`bswap32`/`bswap64`/`jmp`/`ret`): preserves
  `st.flagsOpt` unchanged (allowing non-adjacent flag-preserving instructions between def and use). -/
def stepRANonCallStrictFlags (readable writable : List MemRange)
    (inst : LinkedX86Inst) (st : StrictRALinkedState) (nextPc : Nat) :
    Option StrictRALinkedState :=
  if flagConsumingLinked inst then
    match st.flagsOpt with
    | none => none
    | some fl =>
      match stepRANonCall readable writable inst { st.base with flags := fl } nextPc with
      | none => none
      | some st' => some ⟨st', some fl⟩
  else if flagClobberingLinked inst then
    match stepRANonCall readable writable inst st.base nextPc with
    | none => none
    | some st' => some ⟨st', none⟩
  else if flagDefiningLinked inst then
    match stepRANonCall readable writable inst st.base nextPc with
    | none => none
    | some st' => some ⟨st', some st'.flags⟩
  else
    match stepRANonCall readable writable inst st.base nextPc with
    | none => none
    | some st' => some ⟨st', st.flagsOpt⟩

/-- Strict flag-clearing linked step relation (`StepRALinkedStrictFlags`): identical to
`StepRALinked` except non-call instructions use `stepRANonCallStrictFlags` and `callRel32`
clears BOTH callee entry flags (`cInit` has `zf0/sf0/of0/cf0 := none`, never inheriting
caller flags!) AND caller return flags (`flagsOpt := none`). -/
inductive StepRALinkedStrictFlags (image : List UInt8) (callees : List RALinkedCallee)
    (readable writable : List MemRange) (havoc : RAHavoc) :
    StrictRALinkedState → StrictRALinkedState → Prop where
  | nonCall (st st' : StrictRALinkedState) (inst : LinkedX86Inst) (nextPc : Nat)
      (hrun : st.base.halted = false)
      (hdec : decodeLinkedAt image st.base.pc = some (inst, nextPc))
      (hstep : stepRANonCallStrictFlags readable writable inst st nextPc = some st') :
      StepRALinkedStrictFlags image callees readable writable havoc st st'
  | callRel32 (st : StrictRALinkedState) (rel32 : BitVec 32) (nextPc targetOff : Nat)
      (lc : RALinkedCallee) (fuel childPeak : Nat) (cPost : X86_64MemSem.MemAbiPostState)
      (hrun : st.base.halted = false)
      (hdec : decodeLinkedAt image st.base.pc = some (.callRel32 rel32, nextPc))
      (halign : (st.base.regs .rsp).toNat % 16 = 0)
      (htgt : applyRel32 nextPc rel32 = some targetOff)
      (hmemLc : lc ∈ callees)
      (hoff : lc.targetOff = targetOff)
      (hbytes : hasBytesAt image targetOff lc.calleeBytes)
      (hchildDisj : X86_64CallLinkSem.StackMemDisjoint (st.base.regs .rsp - 8#64) lc.contract.calleeStackBytes readable writable)
      (hchildPre :
        let childRsp0 := st.base.regs .rsp - 8#64
        let memPushed := X86_64RegAllocSem.writeMem64Le st.base.mem childRsp0 (BitVec.ofNat 64 nextPc)
        lc.contract.precond (st.base.regs .rdi) (st.base.regs .rsi) (st.base.regs .rdx) (st.base.regs .rcx)
          memPushed readable writable)
      (hcallExec :
        let childRsp0 := st.base.regs .rsp - 8#64
        let memPushed := X86_64RegAllocSem.writeMem64Le st.base.mem childRsp0 (BitVec.ofNat 64 nextPc)
        let cInit : X86_64MemSem.MemAbiInitState := {
          rdi := st.base.regs .rdi, rsi := st.base.regs .rsi, rdx := st.base.regs .rdx, rcx := st.base.regs .rcx,
          rax0 := st.base.regs .rax, rbx0 := st.base.regs .rbx, rbp0 := st.base.regs .rbp,
          r8_0 := st.base.regs .r8, r9_0 := st.base.regs .r9, r10_0 := st.base.regs .r10, r11_0 := st.base.regs .r11,
          r12_0 := st.base.regs .r12, r13_0 := st.base.regs .r13,
          r14_0 := st.base.regs .r14, r15_0 := st.base.regs .r15,
          zf0 := none, sf0 := none, of0 := none, cf0 := none,
          rsp0 := childRsp0, retAddr := BitVec.ofNat 64 nextPc,
          mem0 := memPushed, readable := readable }
        lc.execFn lc.calleeBytes writable fuel cInit = some cPost ∧
        lc.peakStackFn lc.calleeBytes writable fuel cInit = some childPeak ∧
        cPost.retPc = BitVec.ofNat 64 nextPc ∧
        cPost.rsp = st.base.regs .rsp) :
      StepRALinkedStrictFlags image callees readable writable havoc st
        ⟨{ regs := X86_64RegAllocLinkedSem.applyCallPostRegs cPost (havoc.callerSaved st.base.callCount)
           flags := havoc.flags st.base.callCount
           mem := fun a =>
             if X86_64RegAllocLinkedSem.inStackRegionB (st.base.regs .rsp - 8#64) lc.contract.calleeStackBytes a
             then havoc.childStack st.base.callCount a
             else cPost.mem a
           pc := nextPc
           halted := false
           retPc := st.base.retPc
           stackDepth := st.base.stackDepth
           peakStack := Nat.max st.base.peakStack (st.base.stackDepth + 8 + childPeak)
           callCount := st.base.callCount + 1 },
         none⟩

/-- A linked callee's concrete `execFn` and `peakStackFn` are independent of caller flags on entry:
entering with cleared `zf0/sf0/of0/cf0 := none` produces the exact same result as entering with
arbitrary concrete caller flags `fl`. Holds trivially for `callees = []` and for any callee
verified under `X86_64MemSem` / strict flag-clearing semantics. -/
def CalleeEntryFlagsInvariant (lc : RALinkedCallee) : Prop :=
  ∀ writable fuel (cInit : X86_64MemSem.MemAbiInitState) (fl : X86Flags),
    lc.execFn lc.calleeBytes writable fuel
      { cInit with zf0 := some fl.zf, sf0 := some fl.sf, of0 := some fl.of_, cf0 := some fl.cf } =
    lc.execFn lc.calleeBytes writable fuel
      { cInit with zf0 := none, sf0 := none, of0 := none, cf0 := none } ∧
    lc.peakStackFn lc.calleeBytes writable fuel
      { cInit with zf0 := some fl.zf, sf0 := some fl.sf, of0 := some fl.of_, cf0 := some fl.cf } =
    lc.peakStackFn lc.calleeBytes writable fuel
      { cInit with zf0 := none, sf0 := none, of0 := none, cf0 := none }

/-- Multi-step strict flag-clearing execution relation for `X86_64RegAllocLinkedSem`. -/
inductive ExecRALinkedStrictFlags (image : List UInt8) (callees : List RALinkedCallee)
    (readable writable : List MemRange) (havoc : RAHavoc) :
    Nat → StrictRALinkedState → StrictRALinkedState → Prop where
  | refl (st : StrictRALinkedState) :
      ExecRALinkedStrictFlags image callees readable writable havoc 0 st st
  | step {n : Nat} {s0 s1 s2 : StrictRALinkedState}
      (h1 : StepRALinkedStrictFlags image callees readable writable havoc s0 s1)
      (hrest : ExecRALinkedStrictFlags image callees readable writable havoc n s1 s2) :
      ExecRALinkedStrictFlags image callees readable writable havoc (n + 1) s0 s2

private theorem stepRANonCall_preserves_flags {readable writable inst st nextPc st'}
    (hpres : flagPreservingLinked inst = true)
    (hstep : stepRANonCall readable writable inst st nextPc = some st') :
    st'.flags = st.flags := by
  cases inst with
  | callRel32 _ => simp [flagPreservingLinked, flagClobberingLinked] at hpres
  | bswap16Reg _ => simp [flagPreservingLinked, flagClobberingLinked] at hpres
  | loadMemSub w dst base idx =>
    unfold stepRANonCall at hstep; dsimp only at hstep
    split at hstep
    · split at hstep
      · cases hstep
      · simp only [Option.some.injEq] at hstep; subst hstep; rfl
    · cases hstep
  | storeMemSub w base idx src =>
    unfold stepRANonCall at hstep; dsimp only at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep; subst hstep; rfl
    · cases hstep
  | bswap32Reg r | bswap64Reg r | loadSpillNeg128 r | loadSpill32 r _ =>
    unfold stepRANonCall at hstep; dsimp only at hstep
    split at hstep
    · cases hstep
    · simp only [Option.some.injEq] at hstep; subst hstep; rfl
  | storeSpillNeg128 _ | storeSpill32 _ _ =>
    unfold stepRANonCall at hstep; simp only [Option.some.injEq] at hstep; subst hstep; rfl
  | base b =>
    cases b with
    | pushReg _ | storeSpill _ _ | ret =>
      unfold stepRANonCall at hstep; simp only [Option.some.injEq] at hstep; subst hstep; rfl
    | popReg _ | movRR _ _ | movImm64 _ _ | movImm32Z _ _ | movImm32S _ _
    | movzxAl _ | loadSpill _ _ | storeMemIdx _ _ _ =>
      unfold stepRANonCall at hstep; dsimp only at hstep
      split at hstep <;> (cases hstep <;> rfl)
    | loadMemIdx _ _ _ =>
      unfold stepRANonCall at hstep; dsimp only at hstep
      split at hstep
      · split at hstep
        · cases hstep
        · simp only [Option.some.injEq] at hstep; subst hstep; rfl
      · cases hstep
    | jmpRel32 _ =>
      unfold stepRANonCall at hstep; dsimp only at hstep
      split at hstep
      · simp only [Option.some.injEq] at hstep; subst hstep; rfl
      · cases hstep
    | _ => simp [flagPreservingLinked, flagClobberingLinked, flagDefiningLinked, flagConsumingLinked,
        flagClobberingRA, flagDefiningRA, flagConsumingRA] at hpres

private theorem stepRANonCall_consuming_preserves_flags {readable writable inst st nextPc st'}
    (hcons : flagConsumingLinked inst = true)
    (hstep : stepRANonCall readable writable inst st nextPc = some st') :
    st'.flags = st.flags := by
  cases inst with
  | base b =>
    cases b with
    | setccAl _ =>
      unfold stepRANonCall at hstep; simp only [Option.some.injEq] at hstep; subst hstep; rfl
    | jccRel32 _ _ =>
      unfold stepRANonCall at hstep; dsimp only at hstep
      split at hstep
      · split at hstep
        · simp only [Option.some.injEq] at hstep; subst hstep; rfl
        · cases hstep
      · simp only [Option.some.injEq] at hstep; subst hstep; rfl
    | _ => simp [flagConsumingLinked, flagConsumingRA] at hcons
  | _ => simp [flagConsumingLinked] at hcons

/-- **Reverse Soundness (Strict → Base, from `flagsOpt := none`)**:
Any `ExecRALinkedStrictFlags` trace whose live `flagsOpt` agrees with `base.flags` (automatically
true starting from `flagsOpt := none`) and whose callees satisfy `CalleeEntryFlagsInvariant` is a
valid `ExecRALinked` trace with identical states! -/
theorem execRALinkedStrictFlags_to_exec {image callees readable writable havoc n s0 s1}
    (hcallees : ∀ lc ∈ callees, CalleeEntryFlagsInvariant lc)
    (hinv : ∀ f, s0.flagsOpt = some f → f = s0.base.flags)
    (hex : ExecRALinkedStrictFlags image callees readable writable havoc n s0 s1) :
    ExecRALinked image callees readable writable havoc n s0.base s1.base := by
  induction hex with
  | refl _ => exact .refl _
  | @step m a b c h1 hrest ih =>
    cases h1 with
    | nonCall _ inst nextPc hrun hdec hstep =>
      unfold stepRANonCallStrictFlags at hstep
      rcases linked_flag_class_partition inst with ⟨hcl, hdef, hcon, hpr⟩ | ⟨hcl, hdef, hcon, hpr⟩ |
        ⟨hcl, hdef, hcon, hpr⟩ | ⟨hcl, hdef, hcon, hpr⟩
      · simp only [hcon, Bool.false_eq_true, ↓reduceIte, hcl] at hstep
        cases hs : stepRANonCall readable writable inst a.base nextPc with
        | none => simp only [hs] at hstep; cases hstep
        | some b' =>
          simp only [hs, Option.some.injEq] at hstep; subst hstep
          exact .step (.nonCall a.base b' inst nextPc hrun hdec hs) (ih (fun _ h => by cases h))
      · simp only [hcon, hcl, Bool.false_eq_true, ↓reduceIte, hdef] at hstep
        cases hs : stepRANonCall readable writable inst a.base nextPc with
        | none => simp only [hs] at hstep; cases hstep
        | some b' =>
          simp only [hs, Option.some.injEq] at hstep; subst hstep
          exact .step (.nonCall a.base b' inst nextPc hrun hdec hs)
            (ih (fun f hf => by simp only [Option.some.injEq] at hf; exact hf.symm))
      · simp only [hcon, ↓reduceIte] at hstep
        cases hfo : a.flagsOpt with
        | none => simp only [hfo] at hstep; cases hstep
        | some fl =>
          simp only [hfo] at hstep
          have hfl : fl = a.base.flags := hinv fl hfo
          have hbe : ({ a.base with flags := fl } : RALinkedState) = a.base := by
            rw [hfl]
          rw [hbe] at hstep
          cases hs : stepRANonCall readable writable inst a.base nextPc with
          | none => simp only [hs] at hstep; cases hstep
          | some b' =>
            simp only [hs, Option.some.injEq] at hstep; subst hstep
            have hfp := stepRANonCall_consuming_preserves_flags hcon hs
            exact .step (.nonCall a.base b' inst nextPc hrun hdec hs)
              (ih (fun f hf => by simp only [Option.some.injEq] at hf; rw [← hf, hfl, hfp]))
      · simp only [hcon, hcl, hdef, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hs : stepRANonCall readable writable inst a.base nextPc with
        | none => simp only [hs] at hstep; cases hstep
        | some b' =>
          simp only [hs, Option.some.injEq] at hstep; subst hstep
          have hfp := stepRANonCall_preserves_flags hpr hs
          exact .step (.nonCall a.base b' inst nextPc hrun hdec hs)
            (ih (fun f hf => by rw [hinv f hf, hfp]))
    | callRel32 rel32 nextPc targetOff lc fuel childPeak cPost hrun hdec halign htgt hmemLc
        hoff hbytes hchildDisj hchildPre hcallExec =>
      rcases hcallExec with ⟨hexec, hpeak, hretPc, hrsp⟩
      let childRsp0 := a.base.regs .rsp - 8#64
      let memPushed := X86_64RegAllocSem.writeMem64Le a.base.mem childRsp0 (BitVec.ofNat 64 nextPc)
      let cInitBase : X86_64MemSem.MemAbiInitState := {
        rdi := a.base.regs .rdi, rsi := a.base.regs .rsi, rdx := a.base.regs .rdx, rcx := a.base.regs .rcx,
        rax0 := a.base.regs .rax, rbx0 := a.base.regs .rbx, rbp0 := a.base.regs .rbp,
        r8_0 := a.base.regs .r8, r9_0 := a.base.regs .r9, r10_0 := a.base.regs .r10, r11_0 := a.base.regs .r11,
        r12_0 := a.base.regs .r12, r13_0 := a.base.regs .r13,
        r14_0 := a.base.regs .r14, r15_0 := a.base.regs .r15,
        zf0 := none, sf0 := none, of0 := none, cf0 := none,
        rsp0 := childRsp0, retAddr := BitVec.ofNat 64 nextPc,
        mem0 := memPushed, readable := readable }
      rcases hcallees lc hmemLc writable fuel cInitBase a.base.flags with ⟨hEqExec, hEqPeak⟩
      let cInitBase' : X86_64MemSem.MemAbiInitState :=
        { cInitBase with
          zf0 := some a.base.flags.zf, sf0 := some a.base.flags.sf,
          of0 := some a.base.flags.of_, cf0 := some a.base.flags.cf }
      have hcallExecBase :
          lc.execFn lc.calleeBytes writable fuel cInitBase' = some cPost ∧
          lc.peakStackFn lc.calleeBytes writable fuel cInitBase' = some childPeak ∧
          cPost.retPc = BitVec.ofNat 64 nextPc ∧
          cPost.rsp = a.base.regs .rsp :=
        ⟨hEqExec.trans hexec, hEqPeak.trans hpeak, hretPc, hrsp⟩
      exact .step (.callRel32 a.base rel32 nextPc targetOff lc fuel childPeak cPost hrun hdec
        halign htgt hmemLc hoff hbytes hchildDisj hchildPre hcallExecBase)
        (ih (fun _ h => by cases h))

/-- Closed 2-state flag-safety CFG invariant for `X86_64RegAllocLinkedSem`. -/
structure FlagSafeCfgLinked (image : List UInt8) (SafePC LivePC : Nat → Prop) : Prop where
  safe_step : ∀ pc, SafePC pc →
    ∃ inst nextPc, decodeLinkedAt image pc = some (inst, nextPc) ∧
      flagConsumingLinked inst = false ∧
      (if flagDefiningLinked inst then LivePC nextPc ∨ SafePC nextPc
       else match inst with
         | .base .ret => True
         | .base (.jmpRel32 rel32) => ∀ tgt, applyRel32 nextPc rel32 = some tgt → SafePC tgt
         | _ => SafePC nextPc)
  live_step : ∀ pc, LivePC pc →
    ∃ inst nextPc, decodeLinkedAt image pc = some (inst, nextPc) ∧
      flagClobberingLinked inst = false ∧
      (match inst with
        | .base .ret => True
        | .base (.jmpRel32 rel32) => ∀ tgt, applyRel32 nextPc rel32 = some tgt → LivePC tgt ∨ SafePC tgt
        | .base (.jccRel32 _ rel32) =>
            (LivePC nextPc ∨ SafePC nextPc) ∧
            (∀ tgt, applyRel32 nextPc rel32 = some tgt → LivePC tgt ∨ SafePC tgt)
        | _ => LivePC nextPc ∨ SafePC nextPc)

private theorem stepRANonCall_pc_linked {readable writable inst st nextPc st'}
    (hstep : stepRANonCall readable writable inst st nextPc = some st') :
    match inst with
    | .base .ret => st'.halted = true
    | .base (.jmpRel32 rel32) => applyRel32 nextPc rel32 = some st'.pc ∧ st'.halted = st.halted
    | .base (.jccRel32 _ rel32) =>
        (st'.pc = nextPc ∨ applyRel32 nextPc rel32 = some st'.pc) ∧ st'.halted = st.halted
    | _ => st'.pc = nextPc ∧ st'.halted = st.halted := by
  cases inst with
  | callRel32 _ => simp [stepRANonCall] at hstep
  | loadMemSub _ _ _ _ =>
    unfold stepRANonCall at hstep; dsimp only at hstep
    split at hstep
    · split at hstep
      · cases hstep
      · simp only [Option.some.injEq] at hstep; subst hstep; exact ⟨rfl, rfl⟩
    · cases hstep
  | storeMemSub _ _ _ _ =>
    unfold stepRANonCall at hstep; dsimp only at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep; subst hstep; exact ⟨rfl, rfl⟩
    · cases hstep
  | bswap16Reg _ | bswap32Reg _ | bswap64Reg _ | loadSpillNeg128 _ | loadSpill32 _ _ =>
    unfold stepRANonCall at hstep; dsimp only at hstep
    split at hstep
    · cases hstep
    · simp only [Option.some.injEq] at hstep; subst hstep; exact ⟨rfl, rfl⟩
  | storeSpillNeg128 _ | storeSpill32 _ _ =>
    unfold stepRANonCall at hstep; simp only [Option.some.injEq] at hstep; subst hstep; exact ⟨rfl, rfl⟩
  | base b =>
    cases b with
    | ret =>
      unfold stepRANonCall at hstep; simp only [Option.some.injEq] at hstep; subst hstep; rfl
    | jmpRel32 rel32 =>
      unfold stepRANonCall at hstep; dsimp only at hstep
      cases ha : applyRel32 nextPc rel32 with
      | none => simp only [ha] at hstep; cases hstep
      | some tgt => simp only [ha, Option.some.injEq] at hstep; subst hstep; exact ⟨ha, rfl⟩
    | jccRel32 cc rel32 =>
      unfold stepRANonCall at hstep; dsimp only at hstep
      split at hstep
      · cases ha : applyRel32 nextPc rel32 with
        | none => simp only [ha] at hstep; cases hstep
        | some tgt => simp only [ha, Option.some.injEq] at hstep; subst hstep; exact ⟨Or.inr ha, rfl⟩
      · simp only [Option.some.injEq] at hstep; subst hstep; exact ⟨Or.inl rfl, rfl⟩
    | pushReg _ | cmpRR _ _ | cmpRI8 _ _ | cmpRI32 _ _ | testSelf _ | setccAl _ | storeSpill _ _ =>
      unfold stepRANonCall at hstep; simp only [Option.some.injEq] at hstep; subst hstep; exact ⟨rfl, rfl⟩
    | aluRI8 _ _ _ | aluRI32 _ _ _ =>
      unfold stepRANonCall at hstep; dsimp only at hstep
      split at hstep
      · split at hstep
        · simp only [Option.some.injEq] at hstep; subst hstep; exact ⟨rfl, rfl⟩
        · split at hstep
          · simp only [Option.some.injEq] at hstep; subst hstep; exact ⟨rfl, rfl⟩
          · cases hstep
      · simp only [Option.some.injEq] at hstep; subst hstep; exact ⟨rfl, rfl⟩
    | loadMemIdx _ _ _ =>
      unfold stepRANonCall at hstep; dsimp only at hstep
      split at hstep
      · split at hstep
        · cases hstep
        · simp only [Option.some.injEq] at hstep; subst hstep; exact ⟨rfl, rfl⟩
      · cases hstep
    | popReg _ | movRR _ _ | movImm64 _ _ | movImm32Z _ _ | movImm32S _ _
    | xorSelf32 _ | aluRR _ _ _ | imulRR _ _ | shiftCl _ _ | shiftImm8 _ _
    | incReg _ | movzxAl _ | loadSpill _ _ | storeMemIdx _ _ _ =>
      unfold stepRANonCall at hstep; dsimp only at hstep
      split at hstep <;> (cases hstep <;> exact ⟨rfl, rfl⟩)

/-- **General Simulation Theorem (`execRALinked_to_strictFlags_of_cfg`)**:
For ANY linked binary admitting `FlagSafeCfgLinked` and flag-oblivious callees
(`CalleeEntryFlagsInvariant`), EVERY `ExecRALinked` trace from `SafePC s0.pc`
lifts to an exact `ExecRALinkedStrictFlags` trace starting from `flagsOpt := none`! -/
theorem execRALinked_to_strictFlags_of_cfg {image callees readable writable havoc SafePC LivePC}
    (hcfg : FlagSafeCfgLinked image SafePC LivePC)
    (hcallees : ∀ lc ∈ callees, CalleeEntryFlagsInvariant lc) :
    ∀ {n s0 s1} (flOpt0 : Option X86Flags),
      ((LivePC s0.pc ∧ flOpt0 = some s0.flags) ∨ SafePC s0.pc) →
      ExecRALinked image callees readable writable havoc n s0 s1 →
      ∃ flOpt1, ExecRALinkedStrictFlags image callees readable writable havoc n ⟨s0, flOpt0⟩ ⟨s1, flOpt1⟩ := by
  intro n s0 s1 flOpt0 hinv hex
  induction hex generalizing flOpt0 with
  | refl st => exact ⟨flOpt0, .refl ⟨st, flOpt0⟩⟩
  | @step m a b c h1 hrest ih =>
    cases h1 with
    | nonCall _ inst nextPc hrun hdec hstep =>
      have hpc := stepRANonCall_pc_linked hstep
      rcases hinv with ⟨hL, hflEq⟩ | hS
      · rcases hcfg.live_step a.pc hL with ⟨inst', nextPc', hdec', hncl, hnext⟩
        rw [hdec] at hdec'; simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
        rcases hdec' with ⟨rfl, rfl⟩
        rcases linked_flag_class_partition inst with ⟨hcl, _, _, _⟩ | ⟨hcl, hdef, hcon, _⟩ |
          ⟨hcl, hdef, hcon, _⟩ | ⟨hcl, hdef, hcon, hpr⟩
        · rw [hcl] at hncl; cases hncl
        · have hstepS : stepRANonCallStrictFlags readable writable inst ⟨a, flOpt0⟩ nextPc =
              some ⟨b, some b.flags⟩ := by
            unfold stepRANonCallStrictFlags
            simp only [hcon, hcl, Bool.false_eq_true, ↓reduceIte, hdef, hstep]
          have hinvB : (LivePC b.pc ∧ some b.flags = some b.flags) ∨ SafePC b.pc := by
            cases inst with
            | base bb =>
              cases bb with
              | cmpRR _ _ | cmpRI8 _ _ | cmpRI32 _ _ | testSelf _ =>
                rcases hpc with ⟨rfl, _⟩
                rcases hnext with hL' | hS'
                · exact Or.inl ⟨hL', rfl⟩
                · exact Or.inr hS'
              | _ => simp [flagDefiningLinked, flagDefiningRA] at hdef
            | _ => simp [flagDefiningLinked] at hdef
          rcases ih (some b.flags) hinvB with ⟨fl1, hex'⟩
          exact ⟨fl1, .step (.nonCall ⟨a, flOpt0⟩ ⟨b, some b.flags⟩ inst nextPc hrun hdec hstepS) hex'⟩
        · have hstepS : stepRANonCallStrictFlags readable writable inst ⟨a, flOpt0⟩ nextPc =
              some ⟨b, some a.flags⟩ := by
            unfold stepRANonCallStrictFlags
            simp only [hcon, ↓reduceIte, hflEq, hstep]
          have hfp := stepRANonCall_consuming_preserves_flags hcon hstep
          have hinvB : (LivePC b.pc ∧ some a.flags = some b.flags) ∨ SafePC b.pc := by
            cases inst with
            | base bb =>
              cases bb with
              | setccAl _ =>
                rcases hpc with ⟨rfl, _⟩
                rcases hnext with hL' | hS'
                · exact Or.inl ⟨hL', congrArg some hfp.symm⟩
                · exact Or.inr hS'
              | jccRel32 _ rel32 =>
                rcases hpc with ⟨rfl | htgt, _⟩
                · rcases hnext.1 with hL' | hS'
                  · exact Or.inl ⟨hL', congrArg some hfp.symm⟩
                  · exact Or.inr hS'
                · rcases hnext.2 b.pc htgt with hL' | hS'
                  · exact Or.inl ⟨hL', congrArg some hfp.symm⟩
                  · exact Or.inr hS'
              | _ => simp [flagConsumingLinked, flagConsumingRA] at hcon
            | _ => simp [flagConsumingLinked] at hcon
          rcases ih (some a.flags) hinvB with ⟨fl1, hex'⟩
          exact ⟨fl1, .step (.nonCall ⟨a, flOpt0⟩ ⟨b, some a.flags⟩ inst nextPc hrun hdec hstepS) hex'⟩
        · have hstepS : stepRANonCallStrictFlags readable writable inst ⟨a, flOpt0⟩ nextPc =
              some ⟨b, flOpt0⟩ := by
            unfold stepRANonCallStrictFlags
            simp only [hcon, hcl, hdef, Bool.false_eq_true, ↓reduceIte, hstep]
          have hfp := stepRANonCall_preserves_flags hpr hstep
          cases inst with
          | base bb =>
            cases bb with
            | ret =>
              cases hrest with
              | refl _ => exact ⟨flOpt0, .step (.nonCall ⟨a, flOpt0⟩ ⟨b, flOpt0⟩ (.base .ret) nextPc hrun hdec hstepS) (.refl _)⟩
              | step h2 _ =>
                cases h2 with
                | nonCall _ _ _ hr2 _ _ => rw [hpc] at hr2; cases hr2
                | callRel32 _ _ _ _ _ _ _ hr2 _ _ _ _ _ _ _ _ _ => rw [hpc] at hr2; cases hr2
            | jmpRel32 rel32 =>
              have hinvB : (LivePC b.pc ∧ flOpt0 = some b.flags) ∨ SafePC b.pc := by
                rcases hnext b.pc hpc.1 with hL' | hS'
                · exact Or.inl ⟨hL', by rw [hflEq, hfp]⟩
                · exact Or.inr hS'
              rcases ih flOpt0 hinvB with ⟨fl1, hex'⟩
              exact ⟨fl1, .step (.nonCall ⟨a, flOpt0⟩ ⟨b, flOpt0⟩ (.base (.jmpRel32 rel32)) nextPc hrun hdec hstepS) hex'⟩
            | jccRel32 _ _ | setccAl _ =>
              simp [flagConsumingLinked, flagConsumingRA] at hcon
            | _ =>
              have hinvB : (LivePC b.pc ∧ flOpt0 = some b.flags) ∨ SafePC b.pc := by
                rcases hpc with ⟨rfl, _⟩
                rcases hnext with hL' | hS'
                · exact Or.inl ⟨hL', by rw [hflEq, hfp]⟩
                · exact Or.inr hS'
              rcases ih flOpt0 hinvB with ⟨fl1, hex'⟩
              exact ⟨fl1, .step (.nonCall ⟨a, flOpt0⟩ ⟨b, flOpt0⟩ _ nextPc hrun hdec hstepS) hex'⟩
          | _ =>
            have hinvB : (LivePC b.pc ∧ flOpt0 = some b.flags) ∨ SafePC b.pc := by
              rcases hpc with ⟨rfl, _⟩
              rcases hnext with hL' | hS'
              · exact Or.inl ⟨hL', by rw [hflEq, hfp]⟩
              · exact Or.inr hS'
            rcases ih flOpt0 hinvB with ⟨fl1, hex'⟩
            exact ⟨fl1, .step (.nonCall ⟨a, flOpt0⟩ ⟨b, flOpt0⟩ _ nextPc hrun hdec hstepS) hex'⟩
      · rcases hcfg.safe_step a.pc hS with ⟨inst', nextPc', hdec', hnc, hnext⟩
        rw [hdec] at hdec'; simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
        rcases hdec' with ⟨rfl, rfl⟩
        rcases linked_flag_class_partition inst with ⟨hcl, hdef, hcon, _⟩ | ⟨hcl, hdef, hcon, _⟩ |
          ⟨_, _, hcon, _⟩ | ⟨hcl, hdef, hcon, _⟩
        · simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hnext
          have hstepS : stepRANonCallStrictFlags readable writable inst ⟨a, flOpt0⟩ nextPc =
              some ⟨b, none⟩ := by
            unfold stepRANonCallStrictFlags
            simp only [hcon, Bool.false_eq_true, ↓reduceIte, hcl, hstep]
          have hpcEq : b.pc = nextPc := by
            cases inst with
            | callRel32 _ => simp [stepRANonCall] at hstep
            | bswap16Reg _ => exact hpc.1
            | base bb =>
              cases bb with
              | ret | jmpRel32 _ | jccRel32 _ _ =>
                simp [flagClobberingLinked, flagClobberingRA] at hcl
              | _ => exact hpc.1
            | _ => simp [flagClobberingLinked] at hcl
          have hSb : SafePC b.pc := by
            rw [hpcEq]
            cases inst with
            | callRel32 _ => exact hnext
            | bswap16Reg _ => exact hnext
            | base bb =>
              cases bb with
              | ret | jmpRel32 _ | jccRel32 _ _ =>
                simp [flagClobberingLinked, flagClobberingRA] at hcl
              | _ => exact hnext
            | _ => simp [flagClobberingLinked] at hcl
          rcases ih none (Or.inr hSb) with ⟨fl1, hex'⟩
          exact ⟨fl1, .step (.nonCall ⟨a, flOpt0⟩ ⟨b, none⟩ inst nextPc hrun hdec hstepS) hex'⟩
        · simp only [hdef, ↓reduceIte] at hnext
          have hstepS : stepRANonCallStrictFlags readable writable inst ⟨a, flOpt0⟩ nextPc =
              some ⟨b, some b.flags⟩ := by
            unfold stepRANonCallStrictFlags
            simp only [hcon, hcl, Bool.false_eq_true, ↓reduceIte, hdef, hstep]
          have hpcEq : b.pc = nextPc := by
            cases inst with
            | base bb =>
              cases bb with
              | cmpRR _ _ | cmpRI8 _ _ | cmpRI32 _ _ | testSelf _ => exact hpc.1
              | _ => simp [flagDefiningLinked, flagDefiningRA] at hdef
            | _ => simp [flagDefiningLinked] at hdef
          have hinvB : (LivePC b.pc ∧ some b.flags = some b.flags) ∨ SafePC b.pc := by
            rw [hpcEq]
            rcases hnext with hL' | hS'
            · exact Or.inl ⟨hL', rfl⟩
            · exact Or.inr hS'
          rcases ih (some b.flags) hinvB with ⟨fl1, hex'⟩
          exact ⟨fl1, .step (.nonCall ⟨a, flOpt0⟩ ⟨b, some b.flags⟩ inst nextPc hrun hdec hstepS) hex'⟩
        · rw [hcon] at hnc; cases hnc
        · simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hnext
          have hstepS : stepRANonCallStrictFlags readable writable inst ⟨a, flOpt0⟩ nextPc =
              some ⟨b, flOpt0⟩ := by
            unfold stepRANonCallStrictFlags
            simp only [hcon, hcl, hdef, Bool.false_eq_true, ↓reduceIte, hstep]
          cases inst with
          | base bb =>
            cases bb with
            | ret =>
              cases hrest with
              | refl _ => exact ⟨flOpt0, .step (.nonCall ⟨a, flOpt0⟩ ⟨b, flOpt0⟩ (.base .ret) nextPc hrun hdec hstepS) (.refl _)⟩
              | step h2 _ =>
                cases h2 with
                | nonCall _ _ _ hr2 _ _ => rw [hpc] at hr2; cases hr2
                | callRel32 _ _ _ _ _ _ _ hr2 _ _ _ _ _ _ _ _ _ => rw [hpc] at hr2; cases hr2
            | jmpRel32 rel32 =>
              rcases ih flOpt0 (Or.inr (hnext b.pc hpc.1)) with ⟨fl1, hex'⟩
              exact ⟨fl1, .step (.nonCall ⟨a, flOpt0⟩ ⟨b, flOpt0⟩ (.base (.jmpRel32 rel32)) nextPc hrun hdec hstepS) hex'⟩
            | jccRel32 _ _ | setccAl _ =>
              simp [flagConsumingLinked, flagConsumingRA] at hcon
            | _ =>
              have hSb : SafePC b.pc := by rw [hpc.1]; exact hnext
              rcases ih flOpt0 (Or.inr hSb) with ⟨fl1, hex'⟩
              exact ⟨fl1, .step (.nonCall ⟨a, flOpt0⟩ ⟨b, flOpt0⟩ _ nextPc hrun hdec hstepS) hex'⟩
          | _ =>
            rcases ih flOpt0 (Or.inr (by rw [hpc.1]; exact hnext)) with ⟨fl1, hex'⟩
            exact ⟨fl1, .step (.nonCall ⟨a, flOpt0⟩ ⟨b, flOpt0⟩ _ nextPc hrun hdec hstepS) hex'⟩
    | callRel32 rel32 nextPc targetOff lc fuel childPeak cPost hrun hdec halign htgt hmemLc
        hoff hbytes hchildDisj hchildPre hcallExec =>
      have hSnext : SafePC nextPc := by
        rcases hinv with ⟨hL, _⟩ | hS
        · rcases hcfg.live_step a.pc hL with ⟨inst', nextPc', hdec', hncl, _⟩
          rw [hdec] at hdec'; simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
          rcases hdec' with ⟨rfl, rfl⟩
          simp [flagClobberingLinked] at hncl
        · rcases hcfg.safe_step a.pc hS with ⟨inst', nextPc', hdec', _, hnext⟩
          rw [hdec] at hdec'; simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
          rcases hdec' with ⟨rfl, rfl⟩
          exact hnext
      rcases hcallExec with ⟨hexec, hpeak, hretPc, hrsp⟩
      let childRsp0 := a.regs .rsp - 8#64
      let memPushed := X86_64RegAllocSem.writeMem64Le a.mem childRsp0 (BitVec.ofNat 64 nextPc)
      let cInitStrict : X86_64MemSem.MemAbiInitState := {
        rdi := a.regs .rdi, rsi := a.regs .rsi, rdx := a.regs .rdx, rcx := a.regs .rcx,
        rax0 := a.regs .rax, rbx0 := a.regs .rbx, rbp0 := a.regs .rbp,
        r8_0 := a.regs .r8, r9_0 := a.regs .r9, r10_0 := a.regs .r10, r11_0 := a.regs .r11,
        r12_0 := a.regs .r12, r13_0 := a.regs .r13,
        r14_0 := a.regs .r14, r15_0 := a.regs .r15,
        zf0 := none, sf0 := none, of0 := none, cf0 := none,
        rsp0 := childRsp0, retAddr := BitVec.ofNat 64 nextPc,
        mem0 := memPushed, readable := readable }
      rcases hcallees lc hmemLc writable fuel cInitStrict a.flags with ⟨hEqExec, hEqPeak⟩
      have hcallExecStrict :
          lc.execFn lc.calleeBytes writable fuel cInitStrict = some cPost ∧
          lc.peakStackFn lc.calleeBytes writable fuel cInitStrict = some childPeak ∧
          cPost.retPc = BitVec.ofNat 64 nextPc ∧
          cPost.rsp = a.regs .rsp :=
        ⟨hEqExec.symm.trans hexec, hEqPeak.symm.trans hpeak, hretPc, hrsp⟩
      rcases ih none (Or.inr hSnext) with ⟨fl1, hex'⟩
      exact ⟨fl1, .step (.callRel32 ⟨a, flOpt0⟩ rel32 nextPc targetOff lc fuel childPeak cPost
        hrun hdec halign htgt hmemLc hoff hbytes hchildDisj hchildPre hcallExecStrict) hex'⟩

/-- Compositional open fragment for `X86_64RegAllocLinkedSem` over byte range `[pcEntry, pcExit)`. -/
structure FlagSafeFragBodyLinked (image : List UInt8) (pcEntry pcExit : Nat)
    (SafePC LivePC : Nat → Prop) : Prop where
  entry_safe : SafePC pcEntry ∨ pcEntry = pcExit
  safe_step : ∀ pc, SafePC pc → pc ≠ pcExit →
    ∃ inst nextPc, decodeLinkedAt image pc = some (inst, nextPc) ∧
      flagConsumingLinked inst = false ∧
      (if flagDefiningLinked inst then LivePC nextPc ∨ SafePC nextPc ∨ nextPc = pcExit
       else match inst with
         | .base .ret => True
         | .base (.jmpRel32 rel32) => ∀ tgt, applyRel32 nextPc rel32 = some tgt → SafePC tgt ∨ tgt = pcExit
         | _ => SafePC nextPc ∨ nextPc = pcExit)
  live_step : ∀ pc, LivePC pc →
    ∃ inst nextPc, decodeLinkedAt image pc = some (inst, nextPc) ∧
      flagClobberingLinked inst = false ∧
      (match inst with
        | .base .ret => True
        | .base (.jmpRel32 rel32) =>
            ∀ tgt, applyRel32 nextPc rel32 = some tgt → LivePC tgt ∨ SafePC tgt ∨ tgt = pcExit
        | .base (.jccRel32 _ rel32) =>
            (LivePC nextPc ∨ SafePC nextPc ∨ nextPc = pcExit) ∧
            (∀ tgt, applyRel32 nextPc rel32 = some tgt → LivePC tgt ∨ SafePC tgt ∨ tgt = pcExit)
        | _ => LivePC nextPc ∨ SafePC nextPc ∨ nextPc = pcExit)

def FlagSafeFragLinked (image : List UInt8) (pcEntry pcExit : Nat) : Prop :=
  ∃ SafePC LivePC, FlagSafeFragBodyLinked image pcEntry pcExit SafePC LivePC

private theorem fragLinked_empty (image : List UInt8) (pc : Nat) :
    FlagSafeFragLinked image pc pc :=
  ⟨fun _ => False, fun _ => False, {
    entry_safe := Or.inr rfl
    safe_step := fun _ h _ => False.elim h
    live_step := fun _ h => False.elim h
  }⟩

private theorem fragLinked_single (image : List UInt8) (pc pc' : Nat) (inst : LinkedX86Inst)
    (hdec : decodeLinkedAt image pc = some (inst, pc'))
    (hnc : flagConsumingLinked inst = false)
    (hnj : ∀ r, inst ≠ .base (.jmpRel32 r))
    (hnr : inst ≠ .base .ret) :
    FlagSafeFragLinked image pc pc' := by
  refine ⟨fun p => p = pc, fun _ => False, {
    entry_safe := Or.inl rfl
    safe_step := ?_
    live_step := fun _ h => False.elim h
  }⟩
  intro p hp _; subst hp
  refine ⟨inst, pc', hdec, hnc, ?_⟩
  cases hdef : flagDefiningLinked inst with
  | true => exact Or.inr (Or.inr rfl)
  | false =>
    cases inst with
    | base b =>
      cases b with
      | ret => exact False.elim (hnr rfl)
      | jmpRel32 r => exact False.elim (hnj r rfl)
      | _ => exact Or.inr rfl
    | _ => exact Or.inr rfl

private theorem fragLinked_seq {image : List UInt8} {pc0 pc1 pc2 : Nat}
    (f1 : FlagSafeFragLinked image pc0 pc1) (f2 : FlagSafeFragLinked image pc1 pc2) :
    FlagSafeFragLinked image pc0 pc2 := by
  rcases f1 with ⟨S1, L1, f1⟩
  rcases f2 with ⟨S2, L2, f2⟩
  refine ⟨fun p => (S1 p ∧ p ≠ pc1) ∨ S2 p, fun p => L1 p ∨ L2 p, {
    entry_safe := ?_
    safe_step := ?_
    live_step := ?_
  }⟩
  · rcases f1.entry_safe with h1 | rfl
    · by_cases h : pc0 = pc1
      · subst h
        rcases f2.entry_safe with h2 | rfl
        · exact Or.inl (Or.inr h2)
        · exact Or.inr rfl
      · exact Or.inl (Or.inl ⟨h1, h⟩)
    · rcases f2.entry_safe with h2 | rfl
      · exact Or.inl (Or.inr h2)
      · exact Or.inr rfl
  · intro p hp hne2
    have lift1 : ∀ q, S1 q ∨ q = pc1 → ((S1 q ∧ q ≠ pc1) ∨ S2 q) ∨ q = pc2 := by
      intro q hq
      by_cases hq1 : q = pc1
      · subst hq1
        rcases f2.entry_safe with h2 | rfl
        · exact Or.inl (Or.inr h2)
        · exact Or.inr rfl
      · rcases hq with hS1 | hEq
        · exact Or.inl (Or.inl ⟨hS1, hq1⟩)
        · exact False.elim (hq1 hEq)
    rcases hp with ⟨h1, hne1⟩ | h2
    · rcases f1.safe_step p h1 hne1 with ⟨inst, nextPc, hd, hnc, hn⟩
      refine ⟨inst, nextPc, hd, hnc, ?_⟩
      cases hdef : flagDefiningLinked inst with
      | true =>
        simp only [hdef, ↓reduceIte] at hn ⊢
        rcases hn with hL | hS | he
        · exact Or.inl (Or.inl hL)
        · exact Or.inr (lift1 nextPc (Or.inl hS))
        · exact Or.inr (lift1 nextPc (Or.inr he))
      | false =>
        simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
        cases inst with
        | base b =>
          cases b with
          | ret => trivial
          | jmpRel32 r => intro tgt ht; exact lift1 tgt (hn tgt ht)
          | _ => exact lift1 nextPc hn
        | _ => exact lift1 nextPc hn
    · rcases f2.safe_step p h2 hne2 with ⟨inst, nextPc, hd, hnc, hn⟩
      refine ⟨inst, nextPc, hd, hnc, ?_⟩
      cases hdef : flagDefiningLinked inst with
      | true =>
        simp only [hdef, ↓reduceIte] at hn ⊢
        rcases hn with hL | hS | he
        · exact Or.inl (Or.inr hL)
        · exact Or.inr (Or.inl (Or.inr hS))
        · exact Or.inr (Or.inr he)
      | false =>
        simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
        cases inst with
        | base b =>
          cases b with
          | ret => trivial
          | jmpRel32 r =>
            intro tgt ht
            rcases hn tgt ht with hS | he
            · exact Or.inl (Or.inr hS)
            · exact Or.inr he
          | _ =>
            rcases hn with hS | he
            · exact Or.inl (Or.inr hS)
            · exact Or.inr he
        | _ =>
          rcases hn with hS | he
          · exact Or.inl (Or.inr hS)
          · exact Or.inr he
  · intro p hp
    have liftL1 : ∀ q, L1 q ∨ S1 q ∨ q = pc1 →
        (L1 q ∨ L2 q) ∨ ((S1 q ∧ q ≠ pc1) ∨ S2 q) ∨ q = pc2 := by
      intro q hq
      rcases hq with hL | hS | he
      · exact Or.inl (Or.inl hL)
      · by_cases hq1 : q = pc1
        · subst hq1
          rcases f2.entry_safe with h2 | rfl
          · exact Or.inr (Or.inl (Or.inr h2))
          · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl (Or.inl ⟨hS, hq1⟩))
      · subst he
        rcases f2.entry_safe with h2 | rfl
        · exact Or.inr (Or.inl (Or.inr h2))
        · exact Or.inr (Or.inr rfl)
    have liftL2 : ∀ q, L2 q ∨ S2 q ∨ q = pc2 →
        (L1 q ∨ L2 q) ∨ ((S1 q ∧ q ≠ pc1) ∨ S2 q) ∨ q = pc2 := by
      intro q hq
      rcases hq with hL | hS | he
      · exact Or.inl (Or.inr hL)
      · exact Or.inr (Or.inl (Or.inr hS))
      · exact Or.inr (Or.inr he)
    rcases hp with h1 | h2
    · rcases f1.live_step p h1 with ⟨inst, nextPc, hd, hncl, hn⟩
      refine ⟨inst, nextPc, hd, hncl, ?_⟩
      cases inst with
      | base b =>
        cases b with
        | ret => trivial
        | jmpRel32 r => intro tgt ht; exact liftL1 tgt (hn tgt ht)
        | jccRel32 _ r => exact ⟨liftL1 nextPc hn.1, fun tgt ht => liftL1 tgt (hn.2 tgt ht)⟩
        | _ => exact liftL1 nextPc hn
      | _ => exact liftL1 nextPc hn
    · rcases f2.live_step p h2 with ⟨inst, nextPc, hd, hncl, hn⟩
      refine ⟨inst, nextPc, hd, hncl, ?_⟩
      cases inst with
      | base b =>
        cases b with
        | ret => trivial
        | jmpRel32 r => intro tgt ht; exact liftL2 tgt (hn tgt ht)
        | jccRel32 _ r => exact ⟨liftL2 nextPc hn.1, fun tgt ht => liftL2 tgt (hn.2 tgt ht)⟩
        | _ => exact liftL2 nextPc hn
      | _ => exact liftL2 nextPc hn

private theorem fragLinked_close {image : List UInt8} {pc0 pc1 : Nat}
    (f1 : FlagSafeFragLinked image pc0 pc1)
    {S2 L2 : Nat → Prop} (h2entry : S2 pc1) (hcfg2 : FlagSafeCfgLinked image S2 L2) :
    ∃ SafePC LivePC, SafePC pc0 ∧ FlagSafeCfgLinked image SafePC LivePC := by
  rcases f1 with ⟨S1, L1, f1⟩
  refine ⟨fun p => (S1 p ∧ p ≠ pc1) ∨ S2 p, fun p => L1 p ∨ L2 p, ?_, ?_⟩
  · rcases f1.entry_safe with h1 | rfl
    · by_cases h : pc0 = pc1
      · subst h; exact Or.inr h2entry
      · exact Or.inl ⟨h1, h⟩
    · exact Or.inr h2entry
  · refine { safe_step := ?_, live_step := ?_ }
    · intro p hp
      have lift1 : ∀ q, S1 q ∨ q = pc1 → (S1 q ∧ q ≠ pc1) ∨ S2 q := by
        intro q hq
        by_cases hq1 : q = pc1
        · subst hq1; exact Or.inr h2entry
        · rcases hq with hS1 | hEq
          · exact Or.inl ⟨hS1, hq1⟩
          · exact False.elim (hq1 hEq)
      rcases hp with ⟨h1, hne1⟩ | h2
      · rcases f1.safe_step p h1 hne1 with ⟨inst, nextPc, hd, hnc, hn⟩
        refine ⟨inst, nextPc, hd, hnc, ?_⟩
        cases hdef : flagDefiningLinked inst with
        | true =>
          simp only [hdef, ↓reduceIte] at hn ⊢
          rcases hn with hL | hS | he
          · exact Or.inl (Or.inl hL)
          · exact Or.inr (lift1 nextPc (Or.inl hS))
          · exact Or.inr (lift1 nextPc (Or.inr he))
        | false =>
          simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
          cases inst with
          | base b =>
            cases b with
            | ret => trivial
            | jmpRel32 r => intro tgt ht; exact lift1 tgt (hn tgt ht)
            | _ => exact lift1 nextPc hn
          | _ => exact lift1 nextPc hn
      · rcases hcfg2.safe_step p h2 with ⟨inst, nextPc, hd, hnc, hn⟩
        refine ⟨inst, nextPc, hd, hnc, ?_⟩
        cases hdef : flagDefiningLinked inst with
        | true =>
          simp only [hdef, ↓reduceIte] at hn ⊢
          rcases hn with hL | hS
          · exact Or.inl (Or.inr hL)
          · exact Or.inr (Or.inr hS)
        | false =>
          simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
          cases inst with
          | base b =>
            cases b with
            | ret => trivial
            | jmpRel32 r => intro tgt ht; exact Or.inr (hn tgt ht)
            | _ => exact Or.inr hn
          | _ => exact Or.inr hn
    · intro p hp
      have liftL1 : ∀ q, L1 q ∨ S1 q ∨ q = pc1 →
          (L1 q ∨ L2 q) ∨ ((S1 q ∧ q ≠ pc1) ∨ S2 q) := by
        intro q hq
        rcases hq with hL | hS | he
        · exact Or.inl (Or.inl hL)
        · by_cases hq1 : q = pc1
          · subst hq1; exact Or.inr (Or.inr h2entry)
          · exact Or.inr (Or.inl ⟨hS, hq1⟩)
        · subst he; exact Or.inr (Or.inr h2entry)
      have liftL2 : ∀ q, L2 q ∨ S2 q →
          (L1 q ∨ L2 q) ∨ ((S1 q ∧ q ≠ pc1) ∨ S2 q) := by
        intro q hq
        rcases hq with hL | hS
        · exact Or.inl (Or.inr hL)
        · exact Or.inr (Or.inr hS)
      rcases hp with h1 | h2
      · rcases f1.live_step p h1 with ⟨inst, nextPc, hd, hncl, hn⟩
        refine ⟨inst, nextPc, hd, hncl, ?_⟩
        cases inst with
        | base b =>
          cases b with
          | ret => trivial
          | jmpRel32 r => intro tgt ht; exact liftL1 tgt (hn tgt ht)
          | jccRel32 _ r => exact ⟨liftL1 nextPc hn.1, fun tgt ht => liftL1 tgt (hn.2 tgt ht)⟩
          | _ => exact liftL1 nextPc hn
        | _ => exact liftL1 nextPc hn
      · rcases hcfg2.live_step p h2 with ⟨inst, nextPc, hd, hncl, hn⟩
        refine ⟨inst, nextPc, hd, hncl, ?_⟩
        cases inst with
        | base b =>
          cases b with
          | ret => trivial
          | jmpRel32 r => intro tgt ht; exact liftL2 tgt (hn tgt ht)
          | jccRel32 _ r => exact ⟨liftL2 nextPc hn.1, fun tgt ht => liftL2 tgt (hn.2 tgt ht)⟩
          | _ => exact liftL2 nextPc hn
        | _ => exact liftL2 nextPc hn

private theorem fragLinked_cmp_setcc {image : List UInt8} {pc0 pc1 pc2 : Nat}
    {lhs rhs : Gpr} {cc : CondCode}
    (h1 : decodeLinkedAt image pc0 = some (.base (.cmpRR lhs rhs), pc1))
    (h2 : decodeLinkedAt image pc1 = some (.base (.setccAl cc), pc2)) :
    FlagSafeFragLinked image pc0 pc2 := by
  refine ⟨fun p => p = pc0, fun p => p = pc1, {
    entry_safe := Or.inl rfl
    safe_step := ?_
    live_step := ?_
  }⟩
  · intro p hp _; subst hp
    refine ⟨.base (.cmpRR lhs rhs), pc1, h1, rfl, ?_⟩
    exact Or.inl rfl
  · intro p hp; subst hp
    exact ⟨.base (.setccAl cc), pc2, h2, rfl, Or.inr (Or.inr rfl)⟩

/-- Predicate for straight-line non-flag-consuming, non-branching `LinkedX86Inst`s. -/
private def isSimpleLinkedInst (i : LinkedX86Inst) : Prop :=
  wfLinkedInst i ∧ flagConsumingLinked i = false ∧
  (∀ r, i ≠ .base (.jmpRel32 r)) ∧ i ≠ .base .ret

private theorem consumeLinkedInsts_append (is1 is2 : List LinkedX86Inst)
    {cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' : Nat}
    (h : consumeLinkedInsts (is1 ++ is2) cur rest pc = .ok cur' rest' pc') :
    ∃ c1 r1 pc1, consumeLinkedInsts is1 cur rest pc = .ok c1 r1 pc1 ∧
      consumeLinkedInsts is2 c1 r1 pc1 = .ok cur' rest' pc' := by
  induction is1 generalizing cur rest pc with
  | nil => exact ⟨cur, rest, pc, rfl, h⟩
  | cons i is ih =>
    simp only [List.cons_append, consumeLinkedInsts] at h ⊢
    cases hc : consumeBytesAt (encodeLinkedInst i) cur rest pc with
    | err => simp only [hc] at h; cases h
    | ok c0 r0 pc0 =>
      simp only [hc] at h
      exact ih h

private theorem fragLinked_consumeSimple (insts : List LinkedX86Inst)
    (hsimple : ∀ i ∈ insts, isSimpleLinkedInst i) :
    ∀ {image cur cur' rest rest' pc pc'},
      CursorMatches image cur rest pc →
      consumeLinkedInsts insts cur rest pc = .ok cur' rest' pc' →
      FlagSafeFragLinked image pc pc' ∧ CursorMatches image cur' rest' pc' := by
  induction insts with
  | nil =>
    intro image cur cur' rest rest' pc pc' hm h
    simp only [consumeLinkedInsts, X86_64CallLinkSem.ScanResPc.ok.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨fragLinked_empty image pc, hm⟩
  | cons i is ih =>
    intro image cur cur' rest rest' pc pc' hm h
    simp only [consumeLinkedInsts] at h
    cases hc : consumeBytesAt (encodeLinkedInst i) cur rest pc with
    | err => simp only [hc] at h; cases h
    | ok c1 r1 pc1 =>
      simp only [hc] at h
      rcases cursor_consumeBytesAt hm hc with ⟨hb, hm1, hpc1, _⟩
      have hi := hsimple i (List.mem_cons_self ..)
      have hdec : decodeLinkedAt image pc = some (i, pc1) := by
        rw [hpc1]; exact decodeLinkedAt_of_hasBytesAt image pc i hi.1 hb
      have f1 := fragLinked_single image pc pc1 i hdec hi.2.1 hi.2.2.1 hi.2.2.2
      rcases ih (fun x hx => hsimple x (List.mem_cons_of_mem i hx)) hm1 h with ⟨f2, hm2⟩
      exact ⟨fragLinked_seq f1 f2, hm2⟩

private theorem wf_loadSpillInst {d : Nat} (dst : Gpr)
    (hd : 8 ≤ d ∧ d ≤ 32768 ∧ d % 8 = 0) :
    isSimpleLinkedInst (loadSpillInst dst d) := by
  unfold loadSpillInst
  split
  · rename_i hle
    have hto : (UInt8.ofNat d).toNat = d := by
      show (BitVec.ofNat 8 d).toNat = d
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 8)]
    refine ⟨?_, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
    simp only [wfLinkedInst, wfInst, hto]; omega
  · split
    · exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
    · rename_i hgt hne
      have hne' : d ≠ 128 := by intro he; subst he; exact hne rfl
      refine ⟨?_, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
      simp only [wfLinkedInst]; omega

private theorem wf_storeSpillInst {d : Nat} (src : Gpr)
    (hd : 8 ≤ d ∧ d ≤ 32768 ∧ d % 8 = 0) :
    isSimpleLinkedInst (storeSpillInst d src) := by
  unfold storeSpillInst
  split
  · rename_i hle
    have hto : (UInt8.ofNat d).toNat = d := by
      show (BitVec.ofNat 8 d).toNat = d
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 8)]
    refine ⟨?_, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
    simp only [wfLinkedInst, wfInst, hto]; omega
  · split
    · exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
    · rename_i hgt hne
      have hne' : d ≠ 128 := by intro he; subst he; exact hne rfl
      refine ⟨?_, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
      simp only [wfLinkedInst]; omega

private theorem wf_emitMovImmInsts (dst : Gpr) (imm : BitVec 64) :
    ∀ i ∈ emitMovImmInsts dst imm, isSimpleLinkedInst i := by
  unfold emitMovImmInsts
  split
  · intro i hi; simp only [List.mem_singleton] at hi; subst hi
    exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
  · split
    · intro i hi; simp only [List.mem_singleton] at hi; subst hi
      exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
    · intro i hi; simp only [List.mem_singleton] at hi; subst hi
      exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩

private theorem wf_loc_of_plan {plan : RALinkedPlan} {prog : StoreWorldProg}
    (hwf : wfRALinkedPlan plan prog = true) {s : Nat} {loc : RALinkedSlotLoc}
    (hloc : plan.loc? s = some loc) :
    wfRALinkedSlotLoc plan.savedRegs plan.frameBytes loc = true := by
  unfold wfRALinkedPlan at hwf
  simp only [Bool.and_eq_true] at hwf
  have hall := List.all_eq_true.mp hwf.1.2
  have hmem : loc ∈ plan.slotLocs := List.mem_of_getElem? hloc
  exact hall loc hmem

private theorem wf_loadLocToRegInsts {plan : RALinkedPlan} {prog : StoreWorldProg}
    (hwf : wfRALinkedPlan plan prog = true) {s : Nat} {loc : RALinkedSlotLoc}
    (hloc : plan.loc? s = some loc) (dst : Gpr) :
    ∀ i ∈ loadLocToRegInsts dst loc, isSimpleLinkedInst i := by
  have hwfl := wf_loc_of_plan hwf hloc
  cases loc with
  | reg r =>
    simp only [loadLocToRegInsts]; split
    · intro i hi; cases hi
    · intro i hi; simp only [List.mem_singleton] at hi; subst hi
      exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
  | spill d =>
    unfold wfRALinkedSlotLoc at hwfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwfl
    intro i hi; simp only [loadLocToRegInsts, List.mem_singleton] at hi; subst hi
    exact wf_loadSpillInst dst ⟨hwfl.1.1.1, hwfl.2, hwfl.1.2⟩
  | const imm => exact wf_emitMovImmInsts dst imm

private theorem wf_storeRegToLocInsts {plan : RALinkedPlan} {prog : StoreWorldProg}
    (hwf : wfRALinkedPlan plan prog = true) {s : Nat} {loc : RALinkedSlotLoc}
    (hloc : plan.loc? s = some loc) (src : Gpr) {insts : List LinkedX86Inst}
    (hst : storeRegToLocInsts src loc = some insts) :
    ∀ i ∈ insts, isSimpleLinkedInst i := by
  have hwfl := wf_loc_of_plan hwf hloc
  cases loc with
  | reg r =>
    unfold storeRegToLocInsts at hst; simp only [Option.some.injEq] at hst; subst hst
    split
    · intro i hi; cases hi
    · intro i hi; simp only [List.mem_singleton] at hi; subst hi
      exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
  | spill d =>
    unfold wfRALinkedSlotLoc at hwfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwfl
    unfold storeRegToLocInsts at hst; simp only [Option.some.injEq] at hst; subst hst
    intro i hi; simp only [List.mem_singleton] at hi; subst hi
    exact wf_storeSpillInst src ⟨hwfl.1.1.1, hwfl.2, hwfl.1.2⟩
  | const _ => cases hst

private theorem fragLinked_cmp_setcc_movzx (cc : CondCode) {image cur cur' rest rest' pc pc'}
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts [.base (.cmpRR .rax .rcx), .base (.setccAl cc), .base (.movzxAl .rax)] cur rest pc =
      .ok cur' rest' pc') :
    FlagSafeFragLinked image pc pc' ∧ CursorMatches image cur' rest' pc' := by
  simp only [consumeLinkedInsts] at hcon
  cases h1 : consumeBytesAt (encodeLinkedInst (.base (.cmpRR .rax .rcx))) cur rest pc with
  | err => simp only [h1] at hcon; cases hcon
  | ok c1 r1 pc1 =>
    simp only [h1] at hcon
    cases h2 : consumeBytesAt (encodeLinkedInst (.base (.setccAl cc))) c1 r1 pc1 with
    | err => simp only [h2] at hcon; cases hcon
    | ok c2 r2 pc2 =>
      simp only [h2] at hcon
      cases h3 : consumeBytesAt (encodeLinkedInst (.base (.movzxAl .rax))) c2 r2 pc2 with
      | err => simp only [h3] at hcon; cases hcon
      | ok c3 r3 pc3 =>
        simp only [h3, X86_64CallLinkSem.ScanResPc.ok.injEq] at hcon
        rcases hcon with ⟨rfl, rfl, rfl⟩
        rcases cursor_consumeBytesAt hm h1 with ⟨hb1, hm1, hpc1, _⟩
        rcases cursor_consumeBytesAt hm1 h2 with ⟨hb2, hm2, hpc2, _⟩
        rcases cursor_consumeBytesAt hm2 h3 with ⟨hb3, hm3, hpc3, _⟩
        have hd1 : decodeLinkedAt image pc = some (.base (.cmpRR .rax .rcx), pc1) := by
          rw [hpc1]; exact decodeLinkedAt_of_hasBytesAt image pc _ trivial hb1
        have hd2 : decodeLinkedAt image pc1 = some (.base (.setccAl cc), pc2) := by
          rw [hpc2]; exact decodeLinkedAt_of_hasBytesAt image pc1 _ trivial hb2
        have hd3 : decodeLinkedAt image pc2 = some (.base (.movzxAl .rax), pc3) := by
          rw [hpc3]; exact decodeLinkedAt_of_hasBytesAt image pc2 _ trivial hb3
        exact ⟨fragLinked_seq (fragLinked_cmp_setcc hd1 hd2)
          (fragLinked_single image pc2 pc3 (.base (.movzxAl .rax)) hd3 rfl
            (fun _ h => by cases h) (fun h => by cases h)), hm3⟩

private theorem fragLinked_binOpCore (op : ScalarBinOp) {image cur cur' rest rest' pc pc'}
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts (binOpCoreInsts op) cur rest pc = .ok cur' rest' pc') :
    FlagSafeFragLinked image pc pc' ∧ CursorMatches image cur' rest' pc' := by
  cases op with
  | add | sub | mul | band | bor | bxor | shl | shr =>
    apply fragLinked_consumeSimple (binOpCoreInsts _) _ hm hcon
    intro i hi; simp only [binOpCoreInsts, List.mem_singleton] at hi; subst hi
    exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
  | eq  => exact fragLinked_cmp_setcc_movzx .eq hm hcon
  | ne  => exact fragLinked_cmp_setcc_movzx .ne hm hcon
  | ult => exact fragLinked_cmp_setcc_movzx .ult hm hcon
  | ule => exact fragLinked_cmp_setcc_movzx .ule hm hcon
  | slt => exact fragLinked_cmp_setcc_movzx .slt hm hcon
  | sle => exact fragLinked_cmp_setcc_movzx .sle hm hcon

private theorem fragLinked_validateCallArgLoads {plan : RALinkedPlan} {prog : StoreWorldProg}
    (hwf : wfRALinkedPlan plan prog = true) (valid : List Nat) :
    ∀ (regs : List Gpr) (args : List Nat) {image cur cur' rest rest' pc pc'},
      CursorMatches image cur rest pc →
      validateCallArgLoads plan valid regs args cur rest pc = .ok cur' rest' pc' →
      FlagSafeFragLinked image pc pc' ∧ CursorMatches image cur' rest' pc'
  | _, [], image, cur, cur', rest, rest', pc, pc', hm, h => by
    simp only [validateCallArgLoads, X86_64CallLinkSem.ScanResPc.ok.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨fragLinked_empty image pc, hm⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, h => by simp [validateCallArgLoads] at h
  | argReg :: rs, argSlot :: ss, image, cur, cur', rest, rest', pc, pc', hm, h => by
    unfold validateCallArgLoads at h
    split at h
    · cases hloc : plan.loc? argSlot with
      | none => simp only [hloc] at h; cases h
      | some loc =>
        simp only [hloc] at h
        cases hc : consumeLinkedInsts (loadLocToRegInsts argReg loc) cur rest pc with
        | err => simp only [hc] at h; cases h
        | ok c1 r1 pc1 =>
          simp only [hc] at h
          rcases fragLinked_consumeSimple _ (wf_loadLocToRegInsts hwf hloc argReg) hm hc with ⟨f1, hm1⟩
          rcases fragLinked_validateCallArgLoads hwf valid rs ss hm1 h with ⟨f2, hm2⟩
          exact ⟨fragLinked_seq f1 f2, hm2⟩
    · cases h

private theorem fragLinked_raTestInsts {plan : RALinkedPlan} {prog : StoreWorldProg}
    (hwf : wfRALinkedPlan plan prog = true) {s : Nat} {locC : RALinkedSlotLoc}
    (hloc : plan.loc? s = some locC) {image cur cur' rest rest' pc pc'}
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts (raTestInsts locC) cur rest pc = .ok cur' rest' pc') :
    ∃ pcTest r, FlagSafeFragLinked image pc pcTest ∧
      decodeLinkedAt image pcTest = some (.base (.testSelf r), pc') ∧
      CursorMatches image cur' rest' pc' := by
  cases locC with
  | reg r =>
    simp only [raTestInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (.base (.testSelf r))) cur rest pc with
    | err => simp only [hc] at hcon; cases hcon
    | ok c1 r1 pc1 =>
      simp only [hc, X86_64CallLinkSem.ScanResPc.ok.injEq] at hcon
      rcases hcon with ⟨rfl, rfl, rfl⟩
      rcases cursor_consumeBytesAt hm hc with ⟨hb, hm1, hpc1, _⟩
      refine ⟨pc, r, fragLinked_empty image pc, ?_, hm1⟩
      rw [hpc1]; exact decodeLinkedAt_of_hasBytesAt image pc _ trivial hb
  | spill d =>
    simp only [raTestInsts] at hcon
    rcases consumeLinkedInsts_append (loadLocToRegInsts .rax (.spill d)) [.base (.testSelf .rax)] hcon
      with ⟨c1, r1, pc1, hpre, htest⟩
    rcases fragLinked_consumeSimple _ (wf_loadLocToRegInsts hwf hloc .rax) hm hpre with ⟨fPre, hm1⟩
    simp only [consumeLinkedInsts] at htest
    cases hc : consumeBytesAt (encodeLinkedInst (.base (.testSelf .rax))) c1 r1 pc1 with
    | err => simp only [hc] at htest; cases htest
    | ok c2 r2 pc2 =>
      simp only [hc, X86_64CallLinkSem.ScanResPc.ok.injEq] at htest
      rcases htest with ⟨rfl, rfl, rfl⟩
      rcases cursor_consumeBytesAt hm1 hc with ⟨hb, hm2, hpc2, _⟩
      refine ⟨pc1, .rax, fPre, ?_, hm2⟩
      rw [hpc2]; exact decodeLinkedAt_of_hasBytesAt image pc1 _ trivial hb
  | const imm =>
    simp only [raTestInsts] at hcon
    rcases consumeLinkedInsts_append (loadLocToRegInsts .rax (.const imm)) [.base (.testSelf .rax)] hcon
      with ⟨c1, r1, pc1, hpre, htest⟩
    rcases fragLinked_consumeSimple _ (wf_loadLocToRegInsts hwf hloc .rax) hm hpre with ⟨fPre, hm1⟩
    simp only [consumeLinkedInsts] at htest
    cases hc : consumeBytesAt (encodeLinkedInst (.base (.testSelf .rax))) c1 r1 pc1 with
    | err => simp only [hc] at htest; cases htest
    | ok c2 r2 pc2 =>
      simp only [hc, X86_64CallLinkSem.ScanResPc.ok.injEq] at htest
      rcases htest with ⟨rfl, rfl, rfl⟩
      rcases cursor_consumeBytesAt hm1 hc with ⟨hb, hm2, hpc2, _⟩
      refine ⟨pc1, .rax, fPre, ?_, hm2⟩
      rw [hpc2]; exact decodeLinkedAt_of_hasBytesAt image pc1 _ trivial hb

private theorem decodeLinked_jcc_of_parts {image : List UInt8} {pc pc2 pc3 : Nat}
    {cc : CondCode} {b0 b1 : UInt8} {rel : BitVec 32}
    (hop : encodeLinkedInst (.base (.jccRel32 cc rel)) = [b0, b1] ++ u32ToLeBytes rel)
    (hb1 : hasBytesAt image pc [b0, b1]) (hpc2 : pc2 = pc + 2)
    (hb2 : hasBytesAt image pc2 (u32ToLeBytes rel)) (hpc3 : pc3 = pc2 + 4) :
    decodeLinkedAt image pc = some (.base (.jccRel32 cc rel), pc3) := by
  have hcomb : hasBytesAt image pc (encodeLinkedInst (.base (.jccRel32 cc rel))) := by
    rw [hop]
    exact hasBytesAt_append.mpr ⟨hb1, by simpa [hpc2] using hb2⟩
  have hlen : (encodeLinkedInst (.base (.jccRel32 cc rel))).length = 6 := by
    rw [hop]; simp only [u32ToLeBytes, List.length_append, List.length_cons, List.length_nil]
  have hpc3' : pc3 = pc + (encodeLinkedInst (.base (.jccRel32 cc rel))).length := by omega
  rw [hpc3']
  exact decodeLinkedAt_of_hasBytesAt image pc _ trivial hcomb

private theorem decodeLinked_jmp_of_parts {image : List UInt8} {pc pc2 pc3 : Nat}
    {rel : BitVec 32}
    (hb1 : hasBytesAt image pc [0xe9]) (hpc2 : pc2 = pc + 1)
    (hb2 : hasBytesAt image pc2 (u32ToLeBytes rel)) (hpc3 : pc3 = pc2 + 4) :
    decodeLinkedAt image pc = some (.base (.jmpRel32 rel), pc3) := by
  have hop : encodeLinkedInst (.base (.jmpRel32 rel)) = [0xe9] ++ u32ToLeBytes rel := rfl
  have hcomb : hasBytesAt image pc (encodeLinkedInst (.base (.jmpRel32 rel))) := by
    rw [hop]
    exact hasBytesAt_append.mpr ⟨hb1, by simpa [hpc2] using hb2⟩
  have hlen : (encodeLinkedInst (.base (.jmpRel32 rel))).length = 5 := by
    rw [hop]; simp only [u32ToLeBytes, List.length_append, List.length_cons, List.length_nil]
  have hpc3' : pc3 = pc + (encodeLinkedInst (.base (.jmpRel32 rel))).length := by omega
  rw [hpc3']
  exact decodeLinkedAt_of_hasBytesAt image pc _ trivial hcomb

private theorem fragLinked_validateStmt {plan : RALinkedPlan} {prog : StoreWorldProg}
    (hwf : wfRALinkedPlan plan prog = true) (linkTable : List LinkEntry) :
    ∀ (stmt : StoreWorldStmt) {image cur cur' rest rest' pc pc' valid valid'},
      CursorMatches image cur rest pc →
      validateRALinkedStmt plan linkTable stmt cur rest pc valid = .ok cur' rest' pc' valid' →
      FlagSafeFragLinked image pc pc' ∧ CursorMatches image cur' rest' pc'
  | .nop, image, cur, cur', rest, rest', pc, pc', valid, valid', hm, hv => by
    simp only [validateRALinkedStmt, X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at hv
    rcases hv with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨fragLinked_empty image pc, hm⟩
  | .setConst dst imm, image, cur, cur', rest, rest', pc, pc', valid, valid', hm, hv => by
    unfold validateRALinkedStmt at hv
    cases hloc : plan.loc? dst with
    | none => simp only [hloc] at hv; cases hv
    | some loc =>
      simp only [hloc] at hv
      cases loc with
      | const imm' =>
        dsimp only at hv
        split at hv
        · simp only [X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at hv
          rcases hv with ⟨rfl, rfl, rfl, _⟩; exact ⟨fragLinked_empty image pc, hm⟩
        · cases hv
      | reg r =>
        cases hc : consumeLinkedInsts (emitMovImmInsts r imm) cur rest pc with
        | err => simp only [hc] at hv; cases hv
        | ok c1 r1 pc1 =>
          simp only [hc, X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at hv
          rcases hv with ⟨rfl, rfl, rfl, _⟩
          exact fragLinked_consumeSimple _ (wf_emitMovImmInsts r imm) hm hc
      | spill d =>
        cases hc : consumeLinkedInsts (emitMovImmInsts .rax imm ++ [storeSpillInst d .rax]) cur rest pc with
        | err => simp only [hc] at hv; cases hv
        | ok c1 r1 pc1 =>
          simp only [hc, X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at hv
          rcases hv with ⟨rfl, rfl, rfl, _⟩
          have hwfl := wf_loc_of_plan hwf hloc
          unfold wfRALinkedSlotLoc at hwfl
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwfl
          apply fragLinked_consumeSimple _ _ hm hc
          intro i hi
          rcases List.mem_append.mp hi with h1 | h2
          · exact wf_emitMovImmInsts .rax imm i h1
          · simp only [List.mem_singleton] at h2; subst h2
            exact wf_storeSpillInst .rax ⟨hwfl.1.1.1, hwfl.2, hwfl.1.2⟩
  | .copy dst src, image, cur, cur', rest, rest', pc, pc', valid, valid', hm, hv => by
    unfold validateRALinkedStmt at hv
    split at hv
    · cases hsrc : plan.loc? src with
      | none => simp only [hsrc] at hv; cases hv
      | some locSrc =>
        cases hdst : plan.loc? dst with
        | none => simp only [hsrc, hdst] at hv; cases hv
        | some locDst =>
          simp only [hsrc, hdst] at hv
          cases locDst with
          | const _ => cases hv
          | reg rDst =>
            cases hc : consumeLinkedInsts (loadLocToRegInsts rDst locSrc) cur rest pc with
            | err => simp only [hc] at hv; cases hv
            | ok c1 r1 pc1 =>
              simp only [hc, X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at hv
              rcases hv with ⟨rfl, rfl, rfl, _⟩
              exact fragLinked_consumeSimple _ (wf_loadLocToRegInsts hwf hsrc rDst) hm hc
          | spill dDst =>
            cases hc : consumeLinkedInsts (loadLocToRegInsts .rax locSrc ++ [storeSpillInst dDst .rax]) cur rest pc with
            | err => simp only [hc] at hv; cases hv
            | ok c1 r1 pc1 =>
              simp only [hc, X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at hv
              rcases hv with ⟨rfl, rfl, rfl, _⟩
              have hwfl := wf_loc_of_plan hwf hdst
              unfold wfRALinkedSlotLoc at hwfl
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwfl
              apply fragLinked_consumeSimple _ _ hm hc
              intro i hi
              rcases List.mem_append.mp hi with h1 | h2
              · exact wf_loadLocToRegInsts hwf hsrc .rax i h1
              · simp only [List.mem_singleton] at h2; subst h2
                exact wf_storeSpillInst .rax ⟨hwfl.1.1.1, hwfl.2, hwfl.1.2⟩
    · cases hv
  | .binOp op dst lhs rhs, image, cur, cur', rest, rest', pc, pc', valid, valid', hm, hv => by
    unfold validateRALinkedStmt at hv
    split at hv
    · cases hl : plan.loc? lhs with
      | none => simp only [hl] at hv; cases hv
      | some locL =>
        cases hr : plan.loc? rhs with
        | none => simp only [hl, hr] at hv; cases hv
        | some locR =>
          cases hd : plan.loc? dst with
          | none => simp only [hl, hr, hd] at hv; cases hv
          | some locD =>
            simp only [hl, hr, hd] at hv
            cases hst : storeRegToLocInsts .rax locD with
            | none => simp only [hst] at hv; cases hv
            | some stInsts =>
              simp only [hst] at hv
              split at hv
              · cases hv
              · rename_i c1 r1 pc1 hcon
                simp only [X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at hv
                rcases hv with ⟨rfl, rfl, rfl, _⟩
                rw [List.append_assoc, List.append_assoc] at hcon
                rcases consumeLinkedInsts_append (loadLocToRegInsts .rax locL) _ hcon with ⟨ca, ra, pca, hca, hrest1⟩
                rcases consumeLinkedInsts_append (loadLocToRegInsts .rcx locR) _ hrest1 with ⟨cb, rb, pcb, hcb, hrest2⟩
                rcases consumeLinkedInsts_append (binOpCoreInsts op) stInsts hrest2 with ⟨cc, rc, pcc, hcc, hcd⟩
                rcases fragLinked_consumeSimple _ (wf_loadLocToRegInsts hwf hl .rax) hm hca with ⟨fa, hma⟩
                rcases fragLinked_consumeSimple _ (wf_loadLocToRegInsts hwf hr .rcx) hma hcb with ⟨fb, hmb⟩
                rcases fragLinked_binOpCore op hmb hcc with ⟨fc, hmc⟩
                rcases fragLinked_consumeSimple _ (wf_storeRegToLocInsts hwf hd .rax hst) hmc hcd with ⟨fd, hmd⟩
                exact ⟨fragLinked_seq fa (fragLinked_seq fb (fragLinked_seq fc fd)), hmd⟩
    · cases hv
  | .load rc lw dst base idx, image, cur, cur', rest, rest', pc, pc', valid, valid', hm, hv => by
    unfold validateRALinkedStmt at hv
    split at hv
    · cases hb : plan.loc? base with
      | none => simp only [hb] at hv; cases hv
      | some locB =>
        cases hi : plan.loc? idx with
        | none => simp only [hb, hi] at hv; cases hv
        | some locI =>
          cases hd : plan.loc? dst with
          | none => simp only [hb, hi, hd] at hv; cases hv
          | some locD =>
            simp only [hb, hi, hd] at hv
            cases hst : storeRegToLocInsts .rax locD with
            | none => simp only [hst] at hv; cases hv
            | some stInsts =>
              simp only [hst] at hv
              split at hv
              · cases hv
              · rename_i c1 r1 pc1 hcon
                simp only [X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at hv
                rcases hv with ⟨rfl, rfl, rfl, _⟩
                apply fragLinked_consumeSimple _ _ hm hcon
                intro ins hins
                simp only [List.mem_append, List.mem_singleton] at hins
                rcases hins with ((h1 | h2) | rfl) | h4
                · exact wf_loadLocToRegInsts hwf hb .rax ins h1
                · exact wf_loadLocToRegInsts hwf hi .rcx ins h2
                · cases lw <;> exact ⟨by simp only [loadMemCoreInst, wfLinkedInst, wfInst]; decide, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
                · exact wf_storeRegToLocInsts hwf hd .rax hst ins h4
    · cases hv
  | .loadBE rc lw dst base idx, image, cur, cur', rest, rest', pc, pc', valid, valid', hm, hv => by
    unfold validateRALinkedStmt at hv
    split at hv
    · cases hb : plan.loc? base with
      | none => simp only [hb] at hv; cases hv
      | some locB =>
        cases hi : plan.loc? idx with
        | none => simp only [hb, hi] at hv; cases hv
        | some locI =>
          cases hd : plan.loc? dst with
          | none => simp only [hb, hi, hd] at hv; cases hv
          | some locD =>
            simp only [hb, hi, hd] at hv
            cases hst : storeRegToLocInsts .rax locD with
            | none => simp only [hst] at hv; cases hv
            | some stInsts =>
              simp only [hst] at hv
              split at hv
              · cases hv
              · rename_i c1 r1 pc1 hcon
                simp only [X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at hv
                rcases hv with ⟨rfl, rfl, rfl, _⟩
                apply fragLinked_consumeSimple _ _ hm hcon
                intro ins hins
                simp only [List.mem_append, List.mem_singleton] at hins
                rcases hins with (((h1 | h2) | rfl) | h3) | h4
                · exact wf_loadLocToRegInsts hwf hb .rax ins h1
                · exact wf_loadLocToRegInsts hwf hi .rcx ins h2
                · cases lw <;> exact ⟨by simp only [loadMemCoreInst, wfLinkedInst, wfInst]; decide, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
                · cases lw with
                  | u8 => cases h3
                  | u16 | u32 | u64 =>
                    simp only [bswapLoadInsts, List.mem_singleton] at h3; subst h3
                    exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
                · exact wf_storeRegToLocInsts hwf hd .rax hst ins h4
    · cases hv
  | .store rc sw base idx val, image, cur, cur', rest, rest', pc, pc', valid, valid', hm, hv => by
    unfold validateRALinkedStmt at hv
    split at hv
    · cases hb : plan.loc? base with
      | none => simp only [hb] at hv; cases hv
      | some locB =>
        cases hi : plan.loc? idx with
        | none => simp only [hb, hi] at hv; cases hv
        | some locI =>
          cases hvl : plan.loc? val with
          | none => simp only [hb, hi, hvl] at hv; cases hv
          | some locV =>
            simp only [hb, hi, hvl] at hv
            split at hv
            · cases hv
            · rename_i c1 r1 pc1 hcon
              simp only [X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at hv
              rcases hv with ⟨rfl, rfl, rfl, _⟩
              apply fragLinked_consumeSimple _ _ hm hcon
              intro ins hins
              simp only [List.mem_append, List.mem_singleton] at hins
              rcases hins with ((h1 | h2) | h3) | rfl
              · exact wf_loadLocToRegInsts hwf hb .rax ins h1
              · exact wf_loadLocToRegInsts hwf hi .rcx ins h2
              · exact wf_loadLocToRegInsts hwf hvl .rdx ins h3
              · cases sw <;> exact ⟨by simp only [storeMemCoreInst, wfLinkedInst, wfInst]; decide, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
    · cases hv
  | .storeBE rc sw base idx val, image, cur, cur', rest, rest', pc, pc', valid, valid', hm, hv => by
    unfold validateRALinkedStmt at hv
    split at hv
    · cases hb : plan.loc? base with
      | none => simp only [hb] at hv; cases hv
      | some locB =>
        cases hi : plan.loc? idx with
        | none => simp only [hb, hi] at hv; cases hv
        | some locI =>
          cases hvl : plan.loc? val with
          | none => simp only [hb, hi, hvl] at hv; cases hv
          | some locV =>
            simp only [hb, hi, hvl] at hv
            split at hv
            · cases hv
            · rename_i c1 r1 pc1 hcon
              simp only [X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at hv
              rcases hv with ⟨rfl, rfl, rfl, _⟩
              apply fragLinked_consumeSimple _ _ hm hcon
              intro ins hins
              simp only [List.mem_append, List.mem_singleton] at hins
              rcases hins with (((h1 | h2) | h3) | h4) | rfl
              · exact wf_loadLocToRegInsts hwf hb .rax ins h1
              · exact wf_loadLocToRegInsts hwf hi .rcx ins h2
              · exact wf_loadLocToRegInsts hwf hvl .rdx ins h3
              · cases sw with
                | u8 => cases h4
                | u16 | u32 | u64 =>
                  simp only [bswapStoreInsts, List.mem_singleton] at h4; subst h4
                  exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
              · cases sw <;> exact ⟨by simp only [storeMemCoreInst, wfLinkedInst, wfInst]; decide, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
    · cases hv
  | .call dst calleeIdx calleeHash args, image, cur, cur', rest, rest', pc, pc', valid, valid', hm, hv
  | .callSW dst calleeIdx calleeHash args, image, cur, cur', rest, rest', pc, pc', valid, valid', hm, hv => by
    unfold validateRALinkedStmt at hv
    cases he : linkTable[calleeIdx]? with
    | none => simp only [he] at hv; cases hv
    | some e =>
      cases hd : plan.loc? dst with
      | none => simp only [he, hd] at hv; cases hv
      | some locD =>
        simp only [he, hd] at hv
        split at hv
        · cases hst : storeRegToLocInsts .rax locD with
          | none => simp only [hst] at hv; cases hv
          | some stInsts =>
            simp only [hst] at hv
            cases hargs : validateCallArgLoads plan valid raArgGprs args cur rest pc with
            | err => simp only [hargs] at hv; cases hv
            | ok c1 r1 pc1 =>
              simp only [hargs] at hv
              split at hv
              · split at hv
                · cases hv
                · rename_i c2 r2 pc2 hcall
                  cases hpost : consumeLinkedInsts stInsts c2 r2 pc2 with
                  | err => simp only [hpost] at hv; cases hv
                  | ok c3 r3 pc3 =>
                    simp only [hpost, X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at hv
                    rcases hv with ⟨rfl, rfl, rfl, _⟩
                    rcases fragLinked_validateCallArgLoads hwf valid raArgGprs args hm hargs with ⟨fArgs, hm1⟩
                    rcases cursor_consumeBytesAt hm1 hcall with ⟨hbCall, hm2, hpc2, _⟩
                    let rel32 : BitVec 32 := BitVec.ofInt 32 ((e.targetOff : Int) - ((pc1 + 5 : Nat) : Int))
                    have hdecCall : decodeLinkedAt image pc1 = some (.callRel32 rel32, pc2) := by
                      rw [hpc2]; exact decodeLinkedAt_of_hasBytesAt image pc1 _ trivial hbCall
                    have fCall := fragLinked_single image pc1 pc2 (.callRel32 rel32) hdecCall rfl
                      (fun _ h => by cases h) (fun h => by cases h)
                    rcases fragLinked_consumeSimple _ (wf_storeRegToLocInsts hwf hd .rax hst) hm2 hpost with ⟨fPost, hm3⟩
                    exact ⟨fragLinked_seq fArgs (fragLinked_seq fCall fPost), hm3⟩
              · cases hv
        · cases hv
  | .ifNz cond thenBody elseBody, image, cur, cur', rest, rest', pc, pc', valid, valid', hm, hv => by
    unfold validateRALinkedStmt at hv
    split at hv
    · cases hc : plan.loc? cond with
      | none => simp only [hc] at hv; cases hv
      | some locC =>
        simp only [hc] at hv
        cases ht : consumeLinkedInsts (raTestInsts locC) cur rest pc with
        | err => simp only [ht] at hv; cases hv
        | ok c1 r1 pc1 =>
          simp only [ht] at hv
          cases hj1 : consumeBytesAt [0x0f, 0x84] c1 r1 pc1 with
          | err => simp only [hj1] at hv; cases hv
          | ok c2 r2 pc2 =>
            simp only [hj1] at hv
            cases hj2 : readRel32At c2 r2 pc2 with
            | err => simp only [hj2] at hv; cases hv
            | ok c3 r3 pcThenStart relToElse =>
              simp only [hj2] at hv
              cases hth : validateRALinkedStmt plan linkTable thenBody c3 r3 pcThenStart valid with
              | err => simp only [hth] at hv; cases hv
              | ok c4 r4 pcThenEnd validT =>
                simp only [hth] at hv
                cases hjp1 : consumeBytesAt [0xe9] c4 r4 pcThenEnd with
                | err => simp only [hjp1] at hv; cases hv
                | ok c5 r5 pc5 =>
                  simp only [hjp1] at hv
                  cases hjp2 : readRel32At c5 r5 pc5 with
                  | err => simp only [hjp2] at hv; cases hv
                  | ok c6 r6 pcElseStart relToJoin =>
                    simp only [hjp2] at hv
                    split at hv
                    · rename_i hrelE
                      simp only [beq_iff_eq] at hrelE
                      cases hel : validateRALinkedStmt plan linkTable elseBody c6 r6 pcElseStart valid with
                      | err => simp only [hel] at hv; cases hv
                      | ok c7 r7 pcJoin validE =>
                        simp only [hel] at hv
                        split at hv
                        · rename_i hrelJ
                          simp only [beq_iff_eq] at hrelJ
                          simp only [X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at hv
                          rcases hv with ⟨rfl, rfl, rfl, _⟩
                          rcases fragLinked_raTestInsts hwf hc hm ht with ⟨pcTest, rT, fPre, hdTest, hm1⟩
                          rcases cursor_consumeBytesAt hm1 hj1 with ⟨hbJ1, hm2, hpc2, _⟩
                          rcases cursor_readRel32At hm2 hj2 with ⟨hbJ2, hm3, hpcThen, _⟩
                          have hdJcc : decodeLinkedAt image pc1 = some (.base (.jccRel32 .eq relToElse), pcThenStart) :=
                            decodeLinked_jcc_of_parts rfl hbJ1 hpc2 hbJ2 hpcThen
                          rcases fragLinked_validateStmt hwf linkTable thenBody hm3 hth with ⟨⟨ST, LT, fThen⟩, hm4⟩
                          rcases cursor_consumeBytesAt hm4 hjp1 with ⟨hbJp1, hm5, hpc5, _⟩
                          rcases cursor_readRel32At hm5 hjp2 with ⟨hbJp2, hm6, hpcElse, _⟩
                          have hdJmp : decodeLinkedAt image pcThenEnd = some (.base (.jmpRel32 relToJoin), pcElseStart) :=
                            decodeLinked_jmp_of_parts hbJp1 hpc5 hbJp2 hpcElse
                          rcases fragLinked_validateStmt hwf linkTable elseBody hm6 hel with ⟨⟨SE, LE, fElse⟩, hm7⟩
                          have fBranch : FlagSafeFragLinked image pcTest pcJoin := by
                            refine ⟨fun p => p = pcTest ∨ (ST p ∧ p ≠ pcThenEnd) ∨ p = pcThenEnd ∨ SE p,
                                    fun p => p = pc1 ∨ LT p ∨ LE p, {
                              entry_safe := Or.inl (Or.inl rfl)
                              safe_step := ?_
                              live_step := ?_
                            }⟩
                            · intro p hp hne
                              have liftT : ∀ q, ST q ∨ q = pcThenEnd →
                                  (q = pcTest ∨ (ST q ∧ q ≠ pcThenEnd) ∨ q = pcThenEnd ∨ SE q) ∨ q = pcJoin := by
                                intro q hq
                                by_cases hqt : q = pcThenEnd
                                · exact Or.inl (Or.inr (Or.inr (Or.inl hqt)))
                                · rcases hq with hS | he
                                  · exact Or.inl (Or.inr (Or.inl ⟨hS, hqt⟩))
                                  · exact False.elim (hqt he)
                              rcases hp with rfl | ⟨hT, hnet⟩ | rfl | hE
                              · refine ⟨.base (.testSelf rT), pc1, hdTest, rfl, ?_⟩
                                simp only [flagDefiningLinked, flagDefiningRA, ↓reduceIte]
                                exact Or.inl (Or.inl trivial)
                              · rcases fThen.safe_step p hT hnet with ⟨inst, nextPc, hd, hnc, hn⟩
                                refine ⟨inst, nextPc, hd, hnc, ?_⟩
                                cases hdef : flagDefiningLinked inst with
                                | true =>
                                  simp only [hdef, ↓reduceIte] at hn ⊢
                                  rcases hn with hL | hS | he
                                  · exact Or.inl (Or.inr (Or.inl hL))
                                  · exact Or.inr (liftT nextPc (Or.inl hS))
                                  · exact Or.inr (liftT nextPc (Or.inr he))
                                | false =>
                                  simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
                                  cases inst with
                                  | base b =>
                                    cases b with
                                    | ret => trivial
                                    | jmpRel32 r => intro tgt ht'; exact liftT tgt (hn tgt ht')
                                    | _ => exact liftT nextPc hn
                                  | _ => exact liftT nextPc hn
                              · refine ⟨.base (.jmpRel32 relToJoin), pcElseStart, hdJmp, rfl, ?_⟩
                                simp only [flagDefiningLinked, flagDefiningRA, Bool.false_eq_true, ↓reduceIte]
                                intro tgt ht'
                                rw [hrelJ] at ht'; simp only [Option.some.injEq] at ht'
                                exact Or.inr ht'.symm
                              · rcases fElse.safe_step p hE hne with ⟨inst, nextPc, hd, hnc, hn⟩
                                refine ⟨inst, nextPc, hd, hnc, ?_⟩
                                cases hdef : flagDefiningLinked inst with
                                | true =>
                                  simp only [hdef, ↓reduceIte] at hn ⊢
                                  rcases hn with hL | hS | he
                                  · exact Or.inl (Or.inr (Or.inr hL))
                                  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hS))))
                                  · exact Or.inr (Or.inr he)
                                | false =>
                                  simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
                                  cases inst with
                                  | base b =>
                                    cases b with
                                    | ret => trivial
                                    | jmpRel32 r =>
                                      intro tgt ht'
                                      rcases hn tgt ht' with hS | he
                                      · exact Or.inl (Or.inr (Or.inr (Or.inr hS)))
                                      · exact Or.inr he
                                    | _ =>
                                      rcases hn with hS | he
                                      · exact Or.inl (Or.inr (Or.inr (Or.inr hS)))
                                      · exact Or.inr he
                                  | _ =>
                                    rcases hn with hS | he
                                    · exact Or.inl (Or.inr (Or.inr (Or.inr hS)))
                                    · exact Or.inr he
                            · intro p hp
                              have liftLT : ∀ q, LT q ∨ ST q ∨ q = pcThenEnd →
                                  (q = pc1 ∨ LT q ∨ LE q) ∨
                                  (q = pcTest ∨ (ST q ∧ q ≠ pcThenEnd) ∨ q = pcThenEnd ∨ SE q) ∨
                                  q = pcJoin := by
                                intro q hq
                                rcases hq with hL | hS | he
                                · exact Or.inl (Or.inr (Or.inl hL))
                                · by_cases hqt : q = pcThenEnd
                                  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hqt))))
                                  · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hS, hqt⟩)))
                                · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl he))))
                              have liftLE : ∀ q, LE q ∨ SE q ∨ q = pcJoin →
                                  (q = pc1 ∨ LT q ∨ LE q) ∨
                                  (q = pcTest ∨ (ST q ∧ q ≠ pcThenEnd) ∨ q = pcThenEnd ∨ SE q) ∨
                                  q = pcJoin := by
                                intro q hq
                                rcases hq with hL | hS | he
                                · exact Or.inl (Or.inr (Or.inr hL))
                                · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hS))))
                                · exact Or.inr (Or.inr he)
                              rcases hp with rfl | hT | hE
                              · refine ⟨.base (.jccRel32 .eq relToElse), pcThenStart, hdJcc, rfl, ?_, ?_⟩
                                · rcases fThen.entry_safe with hS | he
                                  · exact liftLT pcThenStart (Or.inr (Or.inl hS))
                                  · exact liftLT pcThenStart (Or.inr (Or.inr he))
                                · intro tgt ht'
                                  rw [hrelE] at ht'; simp only [Option.some.injEq] at ht'; subst ht'
                                  rcases fElse.entry_safe with hS | he
                                  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hS))))
                                  · exact Or.inr (Or.inr he)
                              · rcases fThen.live_step p hT with ⟨inst, nextPc, hd, hncl, hn⟩
                                refine ⟨inst, nextPc, hd, hncl, ?_⟩
                                cases inst with
                                | base b =>
                                  cases b with
                                  | ret => trivial
                                  | jmpRel32 r => intro tgt ht'; exact liftLT tgt (hn tgt ht')
                                  | jccRel32 _ r => exact ⟨liftLT nextPc hn.1, fun tgt ht' => liftLT tgt (hn.2 tgt ht')⟩
                                  | _ => exact liftLT nextPc hn
                                | _ => exact liftLT nextPc hn
                              · rcases fElse.live_step p hE with ⟨inst, nextPc, hd, hncl, hn⟩
                                refine ⟨inst, nextPc, hd, hncl, ?_⟩
                                cases inst with
                                | base b =>
                                  cases b with
                                  | ret => trivial
                                  | jmpRel32 r => intro tgt ht'; exact liftLE tgt (hn tgt ht')
                                  | jccRel32 _ r => exact ⟨liftLE nextPc hn.1, fun tgt ht' => liftLE tgt (hn.2 tgt ht')⟩
                                  | _ => exact liftLE nextPc hn
                                | _ => exact liftLE nextPc hn
                          exact ⟨fragLinked_seq fPre fBranch, hm7⟩
                        · cases hv
                    · cases hv
    · cases hv
  | .forLoop countSlot iterSlot body, image, cur, cur', rest, rest', pc, pc', valid, valid', hm, hv => by
    unfold validateRALinkedStmt at hv
    split at hv
    · cases hc : plan.loc? countSlot with
      | none => simp only [hc] at hv; cases hv
      | some locCnt =>
        cases hi : plan.loc? iterSlot with
        | none => simp only [hc, hi] at hv; cases hv
        | some locIter =>
          simp only [hc, hi] at hv
          split at hv
          · rename_i initInsts incInsts hinitEq hincEq
            have hinitSimple : ∀ i ∈ initInsts, isSimpleLinkedInst i := by
              have hwfl := wf_loc_of_plan hwf hi
              cases locIter with
              | reg rIter =>
                simp only [Option.some.injEq] at hinitEq; subst hinitEq
                intro i hi'; simp only [List.mem_singleton] at hi'; subst hi'
                exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
              | spill dIter =>
                unfold wfRALinkedSlotLoc at hwfl
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwfl
                simp only [Option.some.injEq] at hinitEq; subst hinitEq
                intro i hi'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
                rcases hi' with rfl | rfl
                · exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
                · exact wf_storeSpillInst .rax ⟨hwfl.1.1.1, hwfl.2, hwfl.1.2⟩
              | const _ => cases hinitEq
            have hincSimple : ∀ i ∈ incInsts, isSimpleLinkedInst i := by
              have hwfl := wf_loc_of_plan hwf hi
              cases locIter with
              | reg rIter =>
                simp only [Option.some.injEq] at hincEq; subst hincEq
                intro i hi'; simp only [List.mem_singleton] at hi'; subst hi'
                exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
              | spill dIter =>
                unfold wfRALinkedSlotLoc at hwfl
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwfl
                simp only [Option.some.injEq] at hincEq; subst hincEq
                intro i hi'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
                rcases hi' with rfl | rfl | rfl
                · exact wf_loadSpillInst .rax ⟨hwfl.1.1.1, hwfl.2, hwfl.1.2⟩
                · exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
                · exact wf_storeSpillInst .rax ⟨hwfl.1.1.1, hwfl.2, hwfl.1.2⟩
              | const _ => cases hincEq
            cases hinit : consumeLinkedInsts initInsts cur rest pc with
            | err => simp only [hinit] at hv; cases hv
            | ok c1 r1 pcHead =>
              simp only [hinit] at hv
              split at hv
              · split at hv
                · cases hv
                · rename_i c2 r2 pc2 hcmpAll
                  cases hjae1 : consumeBytesAt [0x0f, 0x83] c2 r2 pc2 with
                  | err => simp only [hjae1] at hv; cases hv
                  | ok c3 r3 pc3 =>
                    simp only [hjae1] at hv
                    cases hjae2 : readRel32At c3 r3 pc3 with
                    | err => simp only [hjae2] at hv; cases hv
                    | ok c4 r4 pcBodyStart relExit =>
                      simp only [hjae2] at hv
                      split at hv
                      · cases hv
                      · rename_i c5 r5 pcInc validBodyOut hbody
                        split at hv
                        · cases hinc : consumeLinkedInsts incInsts c5 r5 pcInc with
                          | err => simp only [hinc] at hv; cases hv
                          | ok c6 r6 pc6 =>
                            simp only [hinc] at hv
                            cases hjmp1 : consumeBytesAt [0xe9] c6 r6 pc6 with
                            | err => simp only [hjmp1] at hv; cases hv
                            | ok c7 r7 pc7 =>
                              simp only [hjmp1] at hv
                              cases hjmp2 : readRel32At c7 r7 pc7 with
                              | err => simp only [hjmp2] at hv; cases hv
                              | ok c8 r8 pcExit relBack =>
                                simp only [hjmp2] at hv
                                split at hv
                                · rename_i hrels
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hrels
                                  simp only [X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at hv
                                  rcases hv with ⟨rfl, rfl, rfl, _⟩
                                  rcases fragLinked_consumeSimple _ hinitSimple hm hinit with ⟨fInit, hm1⟩
                                  rcases consumeLinkedInsts_append (loadLocToRegInsts .rax locIter ++ loadLocToRegInsts .rcx locCnt)
                                    [.base (.cmpRR .rax .rcx)] hcmpAll with ⟨cCmp, rCmp, pcCmp, hpreCmp, hcmp1⟩
                                  have hpreSimple : ∀ i ∈ loadLocToRegInsts .rax locIter ++ loadLocToRegInsts .rcx locCnt,
                                      isSimpleLinkedInst i := by
                                    intro i hi'
                                    rcases List.mem_append.mp hi' with h1 | h2
                                    · exact wf_loadLocToRegInsts hwf hi .rax i h1
                                    · exact wf_loadLocToRegInsts hwf hc .rcx i h2
                                  rcases fragLinked_consumeSimple _ hpreSimple hm1 hpreCmp with ⟨⟨SH, LH, fHdr⟩, hmCmp⟩
                                  simp only [consumeLinkedInsts] at hcmp1
                                  cases hcmpB : consumeBytesAt (encodeLinkedInst (.base (.cmpRR .rax .rcx))) cCmp rCmp pcCmp with
                                  | err => simp only [hcmpB] at hcmp1; cases hcmp1
                                  | ok c2' r2' pc2' =>
                                    simp only [hcmpB, X86_64CallLinkSem.ScanResPc.ok.injEq] at hcmp1
                                    rcases hcmp1 with ⟨hcEq, hrEq, hpcEq⟩
                                    subst hcEq; subst hrEq; subst hpcEq
                                    rcases cursor_consumeBytesAt hmCmp hcmpB with ⟨hbCmp, hm2, hpc2, _⟩
                                    have hdCmp : decodeLinkedAt image pcCmp = some (.base (.cmpRR .rax .rcx), pc2') := by
                                      rw [hpc2]; exact decodeLinkedAt_of_hasBytesAt image pcCmp _ trivial hbCmp
                                    rcases cursor_consumeBytesAt hm2 hjae1 with ⟨hbJ1, hm3, hpc3, _⟩
                                    rcases cursor_readRel32At hm3 hjae2 with ⟨hbJ2, hm4, hpcBody, _⟩
                                    have hdJae : decodeLinkedAt image pc2' = some (.base (.jccRel32 .uge relExit), pcBodyStart) :=
                                      decodeLinked_jcc_of_parts rfl hbJ1 hpc3 hbJ2 hpcBody
                                    rcases fragLinked_validateStmt hwf linkTable body hm4 hbody with ⟨fBody, hm5⟩
                                    rcases fragLinked_consumeSimple _ hincSimple hm5 hinc with ⟨fInc, hm6⟩
                                    rcases fragLinked_seq fBody fInc with ⟨SBI, LBI, fBodyInc⟩
                                    rcases cursor_consumeBytesAt hm6 hjmp1 with ⟨hbJm1, hm7, hpc7, _⟩
                                    rcases cursor_readRel32At hm7 hjmp2 with ⟨hbJm2, hm8, hpcEx, _⟩
                                    have hdJmp : decodeLinkedAt image pc6 = some (.base (.jmpRel32 relBack), pcExit) :=
                                      decodeLinked_jmp_of_parts hbJm1 hpc7 hbJm2 hpcEx
                                    have fLoop : FlagSafeFragLinked image pcHead pcExit := by
                                      refine ⟨fun p => (SH p ∧ p ≠ pcCmp) ∨ p = pcCmp ∨ (SBI p ∧ p ≠ pc6) ∨ p = pc6,
                                              fun p => LH p ∨ p = pc2' ∨ LBI p, {
                                        entry_safe := ?_
                                        safe_step := ?_
                                        live_step := ?_
                                      }⟩
                                      · rcases fHdr.entry_safe with hH | rfl
                                        · by_cases h : pcHead = pcCmp
                                          · exact Or.inl (Or.inr (Or.inl h))
                                          · exact Or.inl (Or.inl ⟨hH, h⟩)
                                        · exact Or.inl (Or.inr (Or.inl rfl))
                                      · intro p hp _
                                        have liftHdr : ∀ q, SH q ∨ q = pcCmp →
                                            ((SH q ∧ q ≠ pcCmp) ∨ q = pcCmp ∨ (SBI q ∧ q ≠ pc6) ∨ q = pc6) ∨
                                            q = pcExit := by
                                          intro q hq
                                          by_cases hqc : q = pcCmp
                                          · exact Or.inl (Or.inr (Or.inl hqc))
                                          · rcases hq with hS | he
                                            · exact Or.inl (Or.inl ⟨hS, hqc⟩)
                                            · exact False.elim (hqc he)
                                        have liftBI : ∀ q, SBI q ∨ q = pc6 →
                                            ((SH q ∧ q ≠ pcCmp) ∨ q = pcCmp ∨ (SBI q ∧ q ≠ pc6) ∨ q = pc6) ∨
                                            q = pcExit := by
                                          intro q hq
                                          by_cases hq6 : q = pc6
                                          · exact Or.inl (Or.inr (Or.inr (Or.inr hq6)))
                                          · rcases hq with hS | he
                                            · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hS, hq6⟩)))
                                            · exact False.elim (hq6 he)
                                        rcases hp with ⟨hH, hnec⟩ | rfl | ⟨hBI, hne6⟩ | rfl
                                        · rcases fHdr.safe_step p hH hnec with ⟨inst, nextPc, hd, hnc, hn⟩
                                          refine ⟨inst, nextPc, hd, hnc, ?_⟩
                                          cases hdef : flagDefiningLinked inst with
                                          | true =>
                                            simp only [hdef, ↓reduceIte] at hn ⊢
                                            rcases hn with hL | hS | he
                                            · exact Or.inl (Or.inl hL)
                                            · exact Or.inr (liftHdr nextPc (Or.inl hS))
                                            · exact Or.inr (liftHdr nextPc (Or.inr he))
                                          | false =>
                                            simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
                                            cases inst with
                                            | base b =>
                                              cases b with
                                              | ret => trivial
                                              | jmpRel32 r => intro tgt ht'; exact liftHdr tgt (hn tgt ht')
                                              | _ => exact liftHdr nextPc hn
                                            | _ => exact liftHdr nextPc hn
                                        · refine ⟨.base (.cmpRR .rax .rcx), pc2', hdCmp, rfl, ?_⟩
                                          simp only [flagDefiningLinked, flagDefiningRA, ↓reduceIte]
                                          exact Or.inl (Or.inr (Or.inl trivial))
                                        · rcases fBodyInc.safe_step p hBI hne6 with ⟨inst, nextPc, hd, hnc, hn⟩
                                          refine ⟨inst, nextPc, hd, hnc, ?_⟩
                                          cases hdef : flagDefiningLinked inst with
                                          | true =>
                                            simp only [hdef, ↓reduceIte] at hn ⊢
                                            rcases hn with hL | hS | he
                                            · exact Or.inl (Or.inr (Or.inr hL))
                                            · exact Or.inr (liftBI nextPc (Or.inl hS))
                                            · exact Or.inr (liftBI nextPc (Or.inr he))
                                          | false =>
                                            simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
                                            cases inst with
                                            | base b =>
                                              cases b with
                                              | ret => trivial
                                              | jmpRel32 r => intro tgt ht'; exact liftBI tgt (hn tgt ht')
                                              | _ => exact liftBI nextPc hn
                                            | _ => exact liftBI nextPc hn
                                        · refine ⟨.base (.jmpRel32 relBack), pcExit, hdJmp, rfl, ?_⟩
                                          simp only [flagDefiningLinked, flagDefiningRA, Bool.false_eq_true, ↓reduceIte]
                                          intro tgt ht'
                                          rw [hrels.2] at ht'; simp only [Option.some.injEq] at ht'; subst ht'
                                          exact liftHdr pcHead fHdr.entry_safe
                                      · intro p hp
                                        have liftLH : ∀ q, LH q ∨ SH q ∨ q = pcCmp →
                                            (LH q ∨ q = pc2' ∨ LBI q) ∨
                                            ((SH q ∧ q ≠ pcCmp) ∨ q = pcCmp ∨ (SBI q ∧ q ≠ pc6) ∨ q = pc6) ∨
                                            q = pcExit := by
                                          intro q hq
                                          rcases hq with hL | hS | he
                                          · exact Or.inl (Or.inl hL)
                                          · by_cases hqc : q = pcCmp
                                            · exact Or.inr (Or.inl (Or.inr (Or.inl hqc)))
                                            · exact Or.inr (Or.inl (Or.inl ⟨hS, hqc⟩))
                                          · exact Or.inr (Or.inl (Or.inr (Or.inl he)))
                                        have liftLBI : ∀ q, LBI q ∨ SBI q ∨ q = pc6 →
                                            (LH q ∨ q = pc2' ∨ LBI q) ∨
                                            ((SH q ∧ q ≠ pcCmp) ∨ q = pcCmp ∨ (SBI q ∧ q ≠ pc6) ∨ q = pc6) ∨
                                            q = pcExit := by
                                          intro q hq
                                          rcases hq with hL | hS | he
                                          · exact Or.inl (Or.inr (Or.inr hL))
                                          · by_cases hq6 : q = pc6
                                            · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hq6))))
                                            · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hS, hq6⟩))))
                                          · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr he))))
                                        rcases hp with hH | rfl | hBI
                                        · rcases fHdr.live_step p hH with ⟨inst, nextPc, hd, hncl, hn⟩
                                          refine ⟨inst, nextPc, hd, hncl, ?_⟩
                                          cases inst with
                                          | base b =>
                                            cases b with
                                            | ret => trivial
                                            | jmpRel32 r => intro tgt ht'; exact liftLH tgt (hn tgt ht')
                                            | jccRel32 _ r => exact ⟨liftLH nextPc hn.1, fun tgt ht' => liftLH tgt (hn.2 tgt ht')⟩
                                            | _ => exact liftLH nextPc hn
                                          | _ => exact liftLH nextPc hn
                                        · refine ⟨.base (.jccRel32 .uge relExit), pcBodyStart, hdJae, rfl, ?_, ?_⟩
                                          · exact liftLBI pcBodyStart (Or.inr fBodyInc.entry_safe)
                                          · intro tgt ht'
                                            rw [hrels.1] at ht'; simp only [Option.some.injEq] at ht'
                                            exact Or.inr (Or.inr ht'.symm)
                                        · rcases fBodyInc.live_step p hBI with ⟨inst, nextPc, hd, hncl, hn⟩
                                          refine ⟨inst, nextPc, hd, hncl, ?_⟩
                                          cases inst with
                                          | base b =>
                                            cases b with
                                            | ret => trivial
                                            | jmpRel32 r => intro tgt ht'; exact liftLBI tgt (hn tgt ht')
                                            | jccRel32 _ r => exact ⟨liftLBI nextPc hn.1, fun tgt ht' => liftLBI tgt (hn.2 tgt ht')⟩
                                            | _ => exact liftLBI nextPc hn
                                          | _ => exact liftLBI nextPc hn
                                    exact ⟨fragLinked_seq fInit fLoop, hm8⟩
                                · cases hv
                        · cases hv
              · cases hv
          · cases hv
    · cases hv
  | .pair s1 s2, image, cur, cur', rest, rest', pc, pc', valid, valid', hm, hv => by
    unfold validateRALinkedStmt at hv
    cases h1 : validateRALinkedStmt plan linkTable s1 cur rest pc valid with
    | err => simp only [h1] at hv; cases hv
    | ok c1 r1 pc1 v1 =>
      simp only [h1] at hv
      rcases fragLinked_validateStmt hwf linkTable s1 hm h1 with ⟨f1, hm1⟩
      rcases fragLinked_validateStmt hwf linkTable s2 hm1 hv with ⟨f2, hm2⟩
      exact ⟨fragLinked_seq f1 f2, hm2⟩

private theorem fragLinked_validatePrologueArgs {plan : RALinkedPlan} {prog : StoreWorldProg}
    (hwf : wfRALinkedPlan plan prog = true) :
    ∀ (idx : Nat) (regs : List Gpr) {image cur cur' rest rest' pc pc' valid valid'},
      CursorMatches image cur rest pc →
      validatePrologueArgs plan idx regs cur rest pc valid = .ok cur' rest' pc' valid' →
      FlagSafeFragLinked image pc pc' ∧ CursorMatches image cur' rest' pc'
  | _, [], image, cur, cur', rest, rest', pc, pc', _, _, hm, h => by
    simp only [validatePrologueArgs, X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, _⟩; exact ⟨fragLinked_empty image pc, hm⟩
  | idx, argReg :: rs, image, cur, cur', rest, rest', pc, pc', valid, valid', hm, h => by
    unfold validatePrologueArgs at h
    split at h
    · cases hloc : plan.loc? idx with
      | none => simp only [hloc] at h; cases h
      | some loc =>
        simp only [hloc] at h
        cases hst : storeRegToLocInsts argReg loc with
        | none => simp only [hst] at h; cases h
        | some insts =>
          simp only [hst] at h
          cases hc : consumeLinkedInsts insts cur rest pc with
          | err => simp only [hc] at h; cases h
          | ok c1 r1 pc1 =>
            simp only [hc] at h
            rcases fragLinked_consumeSimple _ (wf_storeRegToLocInsts hwf hloc argReg hst) hm hc with ⟨f1, hm1⟩
            rcases fragLinked_validatePrologueArgs hwf (idx + 1) rs hm1 h with ⟨f2, hm2⟩
            exact ⟨fragLinked_seq f1 f2, hm2⟩
    · simp only [X86_64RegAllocLinkedSem.ScanValRes.ok.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, _⟩; exact ⟨fragLinked_empty image pc, hm⟩

private theorem wf_prologueSaveInsts (plan : RALinkedPlan) :
    ∀ i ∈ prologueSaveInsts plan, isSimpleLinkedInst i := by
  intro i hi
  unfold prologueSaveInsts at hi
  rcases List.mem_append.mp hi with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨r, _, rfl⟩
    exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
  · split at h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl
      · exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
      · exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
      · unfold subRspInst; split <;> exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
    · cases h2

private theorem fragLinked_epilogue {plan : RALinkedPlan} {prog : StoreWorldProg}
    (hwf : wfRALinkedPlan plan prog = true) {retLoc : RALinkedSlotLoc}
    (hloc : plan.loc? prog.retSlot = some retLoc)
    {image cur cur' rest rest' pc pc'}
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts (epilogueRestoreInsts plan retLoc) cur rest pc = .ok cur' rest' pc') :
    ∃ SafePC LivePC, SafePC pc ∧ FlagSafeCfgLinked image SafePC LivePC := by
  unfold epilogueRestoreInsts at hcon
  rcases consumeLinkedInsts_append _ [.base .ret] hcon with ⟨cR, rR, pcR, hpre, hret⟩
  have hpreSimple : ∀ i ∈ (loadLocToRegInsts .rax retLoc ++
      (if plan.frameBytes > 0 then [addRspInst plan.frameBytes, .base (.popReg .rbp)] else []) ++
      plan.savedRegs.reverse.map (fun r => LinkedX86Inst.base (.popReg r))),
      isSimpleLinkedInst i := by
    intro i hi
    rcases List.mem_append.mp hi with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact wf_loadLocToRegInsts hwf hloc .rax i h1
      · split at h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl
          · unfold addRspInst; split <;> exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
          · exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
        · cases h2
    · rcases List.mem_map.mp h3 with ⟨r, _, rfl⟩
      exact ⟨trivial, rfl, (fun _ h => by cases h), (fun h => by cases h)⟩
  rcases fragLinked_consumeSimple _ hpreSimple hm hpre with ⟨fPre, hmR⟩
  simp only [consumeLinkedInsts] at hret
  cases hc : consumeBytesAt (encodeLinkedInst (.base .ret)) cR rR pcR with
  | err => simp only [hc] at hret; cases hret
  | ok cEnd rEnd pcEnd =>
    simp only [hc, X86_64CallLinkSem.ScanResPc.ok.injEq] at hret
    rcases hret with ⟨rfl, rfl, rfl⟩
    rcases cursor_consumeBytesAt hmR hc with ⟨hbRet, _, hpcEnd, _⟩
    have hdRet : decodeLinkedAt image pcR = some (.base .ret, pcEnd) := by
      rw [hpcEnd]; exact decodeLinkedAt_of_hasBytesAt image pcR _ trivial hbRet
    have hcfgRet : FlagSafeCfgLinked image (fun p => p = pcR) (fun _ => False) := {
      safe_step := fun p hp => by
        subst hp; exact ⟨.base .ret, pcEnd, hdRet, rfl, trivial⟩
      live_step := fun _ h => False.elim h
    }
    exact fragLinked_close fPre (S2 := fun p => p = pcR) (L2 := fun _ => False) rfl hcfgRet

/-- **Main Structural Invariant (`validateRALinked_flagSafeCfg`)**:
EVERY linked machine-code image accepted by `X86_64RegAllocLinkedSem.validateRALinked` admits a
closed `FlagSafeCfgLinked` covering entry `pc = 0` with zero stale-flag reads. -/
theorem validateRALinked_flagSafeCfg (prog : StoreWorldProg) (plan : RALinkedPlan)
    (callees : List RALinkedCallee) (imageChunks : List (List UInt8))
    (hval : validateRALinked prog plan callees imageChunks = true) :
    ∃ (SafePC LivePC : Nat → Prop), SafePC 0 ∧ FlagSafeCfgLinked imageChunks.flatten SafePC LivePC := by
  unfold validateRALinked at hval
  dsimp only at hval
  split at hval
  · rename_i hmeta
    simp only [Bool.and_eq_true] at hmeta
    have hwf : wfRALinkedPlan plan prog = true := hmeta.1
    cases hpro : consumeLinkedInsts (prologueSaveInsts plan) [] imageChunks 0 with
    | err => simp only [hpro] at hval; exact Bool.noConfusion hval
    | ok c1 r1 pc1 =>
      simp only [hpro] at hval
      cases hargs : validatePrologueArgs plan 0 raArgGprs c1 r1 pc1 [] with
      | err => simp only [hargs] at hval; exact Bool.noConfusion hval
      | ok c2 r2 pc2 valid0 =>
        simp only [hargs] at hval
        cases hbody : validateRALinkedStmt plan (callees.map RALinkedCallee.toLinkEntry) prog.body c2 r2 pc2 valid0 with
        | err => simp only [hbody] at hval; exact Bool.noConfusion hval
        | ok c3 r3 pc3 validEnd =>
          simp only [hbody] at hval
          split at hval
          · cases hretLoc : plan.loc? prog.retSlot with
            | none => simp only [hretLoc] at hval; exact Bool.noConfusion hval
            | some retLoc =>
              simp only [hretLoc] at hval
              cases hepi : consumeLinkedInsts (epilogueRestoreInsts plan retLoc) c3 r3 pc3 with
              | err => simp only [hepi] at hval; exact Bool.noConfusion hval
              | ok c4 r4 pc4 =>
                have hm0 : CursorMatches imageChunks.flatten [] imageChunks 0 :=
                  ⟨by simp only [List.drop_zero, List.nil_append], Nat.zero_le _⟩
                rcases fragLinked_consumeSimple _ (wf_prologueSaveInsts plan) hm0 hpro with ⟨fPro, hm1⟩
                rcases fragLinked_validatePrologueArgs hwf 0 raArgGprs hm1 hargs with ⟨fArgs, hm2⟩
                rcases fragLinked_validateStmt hwf (callees.map RALinkedCallee.toLinkEntry) prog.body hm2 hbody with ⟨fBody, hm3⟩
                rcases fragLinked_epilogue hwf hretLoc hm3 hepi with ⟨SE, LE, hE0, hcfgE⟩
                exact fragLinked_close (fragLinked_seq fPro (fragLinked_seq fArgs fBody)) hE0 hcfgE
          · exact Bool.noConfusion hval
  · exact Bool.noConfusion hval

/-- **Main Soundness Theorem 2 (`validateRALinked_strict_flags_equiv`)**:
For EVERY `(prog, plan, callees, imageChunks)` accepted by `validateRALinked`, ANY `ExecRALinked`
trace from `s0.pc = 0` (with arbitrary initial garbage `s0.flags`) is **IFF-equivalent** to a strict
flag-clearing trace `ExecRALinkedStrictFlags` starting from `flagsOpt := none` (clearing flags on
every ALU/mul/shift/inc/xorSelf32/bswap16Reg/call instruction and failing closed on stale reads)! -/
theorem validateRALinked_strict_flags_equiv (prog : StoreWorldProg) (plan : RALinkedPlan)
    (callees : List RALinkedCallee) (imageChunks : List (List UInt8))
    (hval : validateRALinked prog plan callees imageChunks = true)
    (hcallees : ∀ lc ∈ callees, CalleeEntryFlagsInvariant lc)
    (readable writable : List MemRange) (havoc : RAHavoc)
    (n : Nat) (s0 s1 : RALinkedState) (hpc0 : s0.pc = 0) :
    ExecRALinked imageChunks.flatten callees readable writable havoc n s0 s1 ↔
    ∃ flOpt1, ExecRALinkedStrictFlags imageChunks.flatten callees readable writable havoc n
      ⟨s0, none⟩ ⟨s1, flOpt1⟩ := by
  constructor
  · intro hex
    rcases validateRALinked_flagSafeCfg prog plan callees imageChunks hval with ⟨S, L, h0, hcfg⟩
    exact execRALinked_to_strictFlags_of_cfg hcfg hcallees none (Or.inr (hpc0 ▸ h0)) hex
  · rintro ⟨flOpt1, hexS⟩
    exact execRALinkedStrictFlags_to_exec hcallees (fun _ h => by cases h) hexS

end RegAllocLinked

/-! ============================================================================
    SECTION 3: `X86_64CallLinkSem` & `X86_64StoreWorldSem` — Strict Flag-Clearing
    Equivalence for `validateScalarCallProg`, `validateLinkedBinary`,
    `validateStoreWorldProg`, and `validateStoreWorldLinked`
    ============================================================================ -/

namespace CallLinkAndStoreWorld

open X86_64CallLinkSem (CallFlags CallLinkState CallLinkInstr SlotReg LoadWidth ScalarBinOp
  LinkEntry LinkEnv LinkedCallee CallerSavedHavoc decodeCallLinkAt decodeCallLinkBytes
  hasBytesAt hasBytesAt_append CursorMatches consumeBytesAt ScanResPc
  StepCallLink ExecCallLink ScalarCallStmt ScalarCallProg
  loadSlotBytes storeSlotBytes prologueBytes epilogueBytes binOpCoreBytes loadCoreBytes
  callArgRegs stmtByteLen validateCallArgs validateStmt validateScalarCallProg
  validateCallerPrefix validateLinkedBinary u32le i32le u64le
  leBytesToU32 leBytesToU32_u32le leBytesToU32_i32le_toInt leBytesToU64_u64le)
open X86_64StoreWorldSem (StoreWidth StoreWorldInstr StoreWorldStmt StoreWorldProg
  decodeStoreWorldAt decodeStoreWorldBytes
  StepStoreWorldNonCall StepStoreWorld ExecStoreWorld
  StepStoreWorldLinked ExecStoreWorldLinked
  loadBECoreBytes storeCoreBytes storeBECoreBytes swStmtByteLen
  validateStoreWorldStmt validateStoreWorldProg validateStoreWorldCallerPrefix
  validateStoreWorldLinked)

/-- Instructions in `CallLinkInstr` that clobber/invalidate architectural flags on x86-64 hardware. -/
def flagClobberingCL : CallLinkInstr → Bool
  | .subRspImm32 _ | .addRspImm32 _
  | .addRaxRcx | .subRaxRcx | .imulRaxRcx
  | .andRaxRcx | .orRaxRcx | .xorRaxRcx
  | .shlRaxCl | .shrRaxCl
  | .xorEaxEax | .incRax | .callRel32 _ => true
  | _ => false

/-- Instructions in `CallLinkInstr` that define valid architectural condition flags (`cmp`/`test`). -/
def flagDefiningCL : CallLinkInstr → Bool
  | .cmpRaxRcx | .testRaxRax => true
  | _ => false

/-- Instructions in `CallLinkInstr` that consume architectural condition flags (`set*Al`/`je`/`jae`). -/
def flagConsumingCL : CallLinkInstr → Bool
  | .seteAl | .setneAl | .setbAl | .setbeAl | .setlAl | .setleAl
  | .jeRel32 _ | .jaeRel32 _ => true
  | _ => false

/-- Instructions in `CallLinkInstr` that genuinely preserve architectural flags on x86-64 hardware. -/
def flagPreservingCL : CallLinkInstr → Bool
  | ins => !(flagClobberingCL ins || flagDefiningCL ins || flagConsumingCL ins)

theorem cl_flag_class_partition (ins : CallLinkInstr) :
    (flagClobberingCL ins = true ∧ flagDefiningCL ins = false ∧
     flagConsumingCL ins = false ∧ flagPreservingCL ins = false) ∨
    (flagClobberingCL ins = false ∧ flagDefiningCL ins = true ∧
     flagConsumingCL ins = false ∧ flagPreservingCL ins = false) ∨
    (flagClobberingCL ins = false ∧ flagDefiningCL ins = false ∧
     flagConsumingCL ins = true ∧ flagPreservingCL ins = false) ∨
    (flagClobberingCL ins = false ∧ flagDefiningCL ins = false ∧
     flagConsumingCL ins = false ∧ flagPreservingCL ins = true) := by
  cases ins <;>
    first
    | exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))

/-- Flag classification on `StoreWorldInstr`. Note `bswap16Ax` encodes `0x86 0xe0` (`xchgb %al, %ah`),
which genuinely preserves all flags on x86-64 hardware (unlike `rol r16, 8` in `RegAllocLinked`). -/
def flagClobberingSW : StoreWorldInstr → Bool
  | .base ins => flagClobberingCL ins
  | _         => false

def flagDefiningSW : StoreWorldInstr → Bool
  | .base ins => flagDefiningCL ins
  | _         => false

def flagConsumingSW : StoreWorldInstr → Bool
  | .base ins => flagConsumingCL ins
  | _         => false

def flagPreservingSW : StoreWorldInstr → Bool
  | ins => !(flagClobberingSW ins || flagDefiningSW ins || flagConsumingSW ins)

theorem sw_flag_class_partition (ins : StoreWorldInstr) :
    (flagClobberingSW ins = true ∧ flagDefiningSW ins = false ∧
     flagConsumingSW ins = false ∧ flagPreservingSW ins = false) ∨
    (flagClobberingSW ins = false ∧ flagDefiningSW ins = true ∧
     flagConsumingSW ins = false ∧ flagPreservingSW ins = false) ∨
    (flagClobberingSW ins = false ∧ flagDefiningSW ins = false ∧
     flagConsumingSW ins = true ∧ flagPreservingSW ins = false) ∨
    (flagClobberingSW ins = false ∧ flagDefiningSW ins = false ∧
     flagConsumingSW ins = false ∧ flagPreservingSW ins = true) := by
  cases ins with
  | base b =>
    rcases cl_flag_class_partition b with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ |
      ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩
    · exact Or.inl ⟨h1, h2, h3, by simp [flagPreservingSW, flagClobberingSW, flagDefiningSW, flagConsumingSW, h1, h2, h3]⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3, by simp [flagPreservingSW, flagClobberingSW, flagDefiningSW, flagConsumingSW, h1, h2, h3]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, by simp [flagPreservingSW, flagClobberingSW, flagDefiningSW, flagConsumingSW, h1, h2, h3]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, by simp [flagPreservingSW, flagClobberingSW, flagDefiningSW, flagConsumingSW, h1, h2, h3]⟩))
  | storeMem _ | bswap16Ax | bswap32Eax | bswap64Rax =>
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))

/-- Strict flag-clearing machine state for `CallLink` and `StoreWorld`: pairs `CallLinkState` with
`flagsOpt : Option CallFlags` (`none` initially and after every flag-clobbering instruction;
`some fl` after `cmp`/`test` and across intervening flag-preserving instructions). -/
structure StrictCallLinkState where
  base     : CallLinkState
  flagsOpt : Option CallFlags

/-- Strict flag-validity transition function for `CallLinkInstr`. Returns `none` (fail closed) on
any flag-consuming instruction when `f0 = none`. -/
def strictFlagsTransitionCL (ins : CallLinkInstr) (f0 : Option CallFlags) (st1 : CallLinkState) :
    Option (Option CallFlags) :=
  if flagConsumingCL ins then
    match f0 with
    | none => none
    | some fl => some (some fl)
  else if flagClobberingCL ins then
    some none
  else if flagDefiningCL ins then
    some (some st1.flags)
  else
    some f0

/-- Strict flag-validity transition function for `StoreWorldInstr`. -/
def strictFlagsTransitionSW (ins : StoreWorldInstr) (f0 : Option CallFlags) (st1 : CallLinkState) :
    Option (Option CallFlags) :=
  if flagConsumingSW ins then
    match f0 with
    | none => none
    | some fl => some (some fl)
  else if flagClobberingSW ins then
    some none
  else if flagDefiningSW ins then
    some (some st1.flags)
  else
    some f0

/-- Strict flag-clearing single-step relation for `X86_64CallLinkSem`. -/
inductive StepCallLinkStrictFlags (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) : StrictCallLinkState → StrictCallLinkState → Prop where
  | step {s0 s1 : CallLinkState} {f0 f1 : Option CallFlags} {ins : CallLinkInstr} {len : Nat}
      (hdec : decodeCallLinkAt code s0.pc = some (ins, len))
      (hflUse : flagConsumingCL ins = true → f0 = some s0.flags)
      (hstep : StepCallLink code linkEnv havoc s0 s1)
      (hflNext : strictFlagsTransitionCL ins f0 s1 = some f1) :
      StepCallLinkStrictFlags code linkEnv havoc ⟨s0, f0⟩ ⟨s1, f1⟩

inductive ExecCallLinkStrictFlags (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) : Nat → StrictCallLinkState → StrictCallLinkState → Prop where
  | zero (st : StrictCallLinkState) : ExecCallLinkStrictFlags code linkEnv havoc 0 st st
  | step {n : Nat} {s0 s1 s2 : StrictCallLinkState}
      (h1 : StepCallLinkStrictFlags code linkEnv havoc s0 s1)
      (h2 : ExecCallLinkStrictFlags code linkEnv havoc n s1 s2) :
      ExecCallLinkStrictFlags code linkEnv havoc (n + 1) s0 s2

/-- Strict flag-clearing non-call step relation for `X86_64StoreWorldSem`. -/
inductive StepStoreWorldNonCallStrictFlags (code : List UInt8) :
    StrictCallLinkState → StrictCallLinkState → Prop where
  | step {s0 s1 : CallLinkState} {f0 f1 : Option CallFlags} {ins : StoreWorldInstr} {len : Nat}
      (hdec : decodeStoreWorldAt code s0.pc = some (ins, len))
      (hflUse : flagConsumingSW ins = true → f0 = some s0.flags)
      (hstep : StepStoreWorldNonCall code s0 s1)
      (hflNext : strictFlagsTransitionSW ins f0 s1 = some f1) :
      StepStoreWorldNonCallStrictFlags code ⟨s0, f0⟩ ⟨s1, f1⟩

/-- Strict flag-clearing abstract-call step relation for `X86_64StoreWorldSem`. -/
inductive StepStoreWorldStrictFlags (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) : StrictCallLinkState → StrictCallLinkState → Prop where
  | step {s0 s1 : CallLinkState} {f0 f1 : Option CallFlags} {ins : StoreWorldInstr} {len : Nat}
      (hdec : decodeStoreWorldAt code s0.pc = some (ins, len))
      (hflUse : flagConsumingSW ins = true → f0 = some s0.flags)
      (hstep : StepStoreWorld code linkEnv havoc s0 s1)
      (hflNext : strictFlagsTransitionSW ins f0 s1 = some f1) :
      StepStoreWorldStrictFlags code linkEnv havoc ⟨s0, f0⟩ ⟨s1, f1⟩

inductive ExecStoreWorldStrictFlags (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) : Nat → StrictCallLinkState → StrictCallLinkState → Prop where
  | zero (st : StrictCallLinkState) : ExecStoreWorldStrictFlags code linkEnv havoc 0 st st
  | step {n : Nat} {s0 s1 s2 : StrictCallLinkState}
      (h1 : StepStoreWorldStrictFlags code linkEnv havoc s0 s1)
      (h2 : ExecStoreWorldStrictFlags code linkEnv havoc n s1 s2) :
      ExecStoreWorldStrictFlags code linkEnv havoc (n + 1) s0 s2

/-- A linked `StoreWorld`/`CallLink` callee's concrete `execFn` is independent of caller flags on
entry: entering with cleared `zf0/sf0/of0/cf0 := none` produces the exact same result as entering
with arbitrary concrete caller flags `fl`. -/
def LinkedCalleeEntryFlagsInvariant (lc : LinkedCallee) : Prop :=
  ∀ writable fuel (cInit : X86_64MemSem.MemAbiInitState) (fl : CallFlags),
    lc.execFn lc.calleeBytes writable fuel
      { cInit with zf0 := some fl.zf, sf0 := some fl.sf, of0 := some fl.of, cf0 := some fl.cf } =
    lc.execFn lc.calleeBytes writable fuel
      { cInit with zf0 := none, sf0 := none, of0 := none, cf0 := none }

/-- Strict flag-clearing concrete linked-binary step relation for `X86_64StoreWorldSem`:
non-call instructions step under `StepStoreWorldNonCallStrictFlags`, and `concreteCall` clears
BOTH callee entry flags (`cInit` has `zf0/sf0/of0/cf0 := none`, never inheriting caller flags!)
AND caller return flags (`flagsOpt := none`). -/
inductive StepStoreWorldLinkedStrictFlags (linkedImage : List UInt8) (callees : List LinkedCallee)
    (havoc : Nat → CallerSavedHavoc) : StrictCallLinkState → StrictCallLinkState → Prop where
  | callerInstr {s0 s1 : StrictCallLinkState}
      (h : StepStoreWorldNonCallStrictFlags linkedImage s0 s1) :
      StepStoreWorldLinkedStrictFlags linkedImage callees havoc s0 s1
  | concreteCall {st : StrictCallLinkState} {disp : BitVec 32} {targetOff : Nat}
      {lc : LinkedCallee} {fuel : Nat} {cPost : X86_64MemSem.MemAbiPostState}
      (hrun : st.base.halted = false)
      (hdec : decodeStoreWorldAt linkedImage st.base.pc = some (.base (.callRel32 disp), 5))
      (htarget : (st.base.pc + 5 : Int) + disp.toInt = (targetOff : Int))
      (hmem_lc : lc ∈ callees)
      (hoff_eq : lc.targetOff = targetOff)
      (hbytes : hasBytesAt linkedImage targetOff lc.calleeBytes)
      (halign : st.base.rsp.toNat % 16 = 0)
      (hlim : st.base.stackDepth + 8 + lc.contract.calleeStackBytes ≤ st.base.stackLimit)
      (hpre : lc.contract.precond st.base.rdi st.base.rsi st.base.rdx st.base.rcx
        st.base.mem st.base.readable st.base.writable)
      (hcalleeExec :
        let cInit : X86_64MemSem.MemAbiInitState :=
          { rdi := st.base.rdi, rsi := st.base.rsi, rdx := st.base.rdx, rcx := st.base.rcx,
            rax0 := st.base.rax, r8_0 := st.base.r8, r9_0 := st.base.r9,
            r10_0 := st.base.r10, r11_0 := st.base.r11,
            rbx0 := st.base.rbx, rbp0 := st.base.rbp, r12_0 := st.base.r12,
            r13_0 := st.base.r13, r14_0 := st.base.r14, r15_0 := st.base.r15,
            rsp0 := st.base.rsp - 8#64,
            zf0 := none, sf0 := none, of0 := none, cf0 := none,
            mem0 := st.base.mem, readable := st.base.readable,
            retAddr := BitVec.ofNat 64 (st.base.pc + 5) }
        lc.execFn lc.calleeBytes st.base.writable fuel cInit = some cPost ∧
        cPost.rsp = st.base.rsp ∧
        cPost.retPc = BitVec.ofNat 64 (st.base.pc + 5)) :
      StepStoreWorldLinkedStrictFlags linkedImage callees havoc st
        ⟨let hv := havoc st.base.callCount
         { st.base with
           rax := cPost.rax,
           mem := cPost.mem,
           rbx := cPost.rbx, rbp := cPost.rbp,
           r12 := cPost.r12, r13 := cPost.r13, r14 := cPost.r14, r15 := cPost.r15,
           rcx := hv.rcx, rdx := hv.rdx, rsi := hv.rsi, rdi := hv.rdi,
           r8 := hv.r8, r9 := hv.r9, r10 := hv.r10, r11 := hv.r11,
           flags := hv.flags,
           maxStackUsed := Nat.max st.base.maxStackUsed (st.base.stackDepth + 8 + lc.contract.calleeStackBytes),
           pc := st.base.pc + 5,
           callCount := st.base.callCount + 1 },
         none⟩

inductive ExecStoreWorldLinkedStrictFlags (linkedImage : List UInt8) (callees : List LinkedCallee)
    (havoc : Nat → CallerSavedHavoc) : Nat → StrictCallLinkState → StrictCallLinkState → Prop where
  | zero (st : StrictCallLinkState) : ExecStoreWorldLinkedStrictFlags linkedImage callees havoc 0 st st
  | step {n : Nat} {s0 s1 s2 : StrictCallLinkState}
      (h1 : StepStoreWorldLinkedStrictFlags linkedImage callees havoc s0 s1)
      (h2 : ExecStoreWorldLinkedStrictFlags linkedImage callees havoc n s1 s2) :
      ExecStoreWorldLinkedStrictFlags linkedImage callees havoc (n + 1) s0 s2

/-- Unconditional reverse soundness for all 3 strict relations. -/
theorem execCallLinkStrictFlags_to_exec {code linkEnv havoc n s0 s1}
    (hex : ExecCallLinkStrictFlags code linkEnv havoc n s0 s1) :
    ExecCallLink code linkEnv havoc n s0.base s1.base := by
  induction hex with
  | zero _ => exact .zero _
  | step h1 _ ih => cases h1 with | step _ _ hs _ => exact .step hs ih

theorem execStoreWorldStrictFlags_to_exec {code linkEnv havoc n s0 s1}
    (hex : ExecStoreWorldStrictFlags code linkEnv havoc n s0 s1) :
    ExecStoreWorld code linkEnv havoc n s0.base s1.base := by
  induction hex with
  | zero _ => exact .zero _
  | step h1 _ ih => cases h1 with | step _ _ hs _ => exact .step hs ih

theorem execStoreWorldLinkedStrictFlags_to_exec {linkedImage callees havoc n s0 s1}
    (hcallees : ∀ lc ∈ callees, LinkedCalleeEntryFlagsInvariant lc)
    (hex : ExecStoreWorldLinkedStrictFlags linkedImage callees havoc n s0 s1) :
    ExecStoreWorldLinked linkedImage callees havoc n s0.base s1.base := by
  induction hex with
  | zero _ => exact .zero _
  | @step _ a _ _ h1 _ ih =>
    cases h1 with
    | callerInstr hnc =>
      cases hnc with
      | step _ _ hs _ => exact .step (.callerInstr hs) ih
    | @concreteCall disp targetOff lc fuel cPost hrun hdec htarget hmem_lc hoff_eq hbytes halign hlim hpre hcalleeExec =>
      rcases hcalleeExec with ⟨hexec, hrsp, hret⟩
      let cInitBase : X86_64MemSem.MemAbiInitState :=
        { rdi := a.base.rdi, rsi := a.base.rsi, rdx := a.base.rdx, rcx := a.base.rcx,
          rax0 := a.base.rax, r8_0 := a.base.r8, r9_0 := a.base.r9,
          r10_0 := a.base.r10, r11_0 := a.base.r11,
          rbx0 := a.base.rbx, rbp0 := a.base.rbp, r12_0 := a.base.r12,
          r13_0 := a.base.r13, r14_0 := a.base.r14, r15_0 := a.base.r15,
          rsp0 := a.base.rsp - 8#64,
          zf0 := none, sf0 := none, of0 := none, cf0 := none,
          mem0 := a.base.mem, readable := a.base.readable,
          retAddr := BitVec.ofNat 64 (a.base.pc + 5) }
      have hEqExec := hcallees lc hmem_lc a.base.writable fuel cInitBase a.base.flags
      exact .step
        (.concreteCall hrun hdec htarget hmem_lc hoff_eq hbytes halign hlim hpre
          ⟨hEqExec.trans hexec, hrsp, hret⟩)
        ih

/-! ### Unified 2-State Flag-Safety CFG for `CallLink` and `StoreWorld` -/

/-- Closed 2-state flag-safety CFG invariant for `X86_64CallLinkSem`. -/
structure FlagSafeCfgCL (code : List UInt8) (SafePC LivePC : Nat → Prop) : Prop where
  safe_step : ∀ pc, SafePC pc →
    ∃ ins len, decodeCallLinkAt code pc = some (ins, len) ∧
      flagConsumingCL ins = false ∧
      (if flagDefiningCL ins then LivePC (pc + len) ∨ SafePC (pc + len)
       else match ins with
         | .ret => True
         | .jmpRel32 disp => ∀ tgt : Nat, (pc + 5 : Int) + disp.toInt = (tgt : Int) → SafePC tgt
         | _ => SafePC (pc + len))
  live_step : ∀ pc, LivePC pc →
    ∃ ins len, decodeCallLinkAt code pc = some (ins, len) ∧
      flagClobberingCL ins = false ∧
      (match ins with
        | .ret => True
        | .jmpRel32 disp =>
            ∀ tgt : Nat, (pc + 5 : Int) + disp.toInt = (tgt : Int) → LivePC tgt ∨ SafePC tgt
        | .jeRel32 disp | .jaeRel32 disp =>
            (LivePC (pc + 6) ∨ SafePC (pc + 6)) ∧
            (∀ tgt : Nat, (pc + 6 : Int) + disp.toInt = (tgt : Int) → LivePC tgt ∨ SafePC tgt)
        | _ => LivePC (pc + len) ∨ SafePC (pc + len))

/-- Simultaneous decoder predicate: `StoreWorld` decodes `ins` of length `len`, AND `CallLink`
decodes `b` iff `ins = .base b` (and `none` on StoreWorld-only instructions). -/
def decodeBothAt (code : List UInt8) (pc : Nat) (ins : StoreWorldInstr) (len : Nat) : Prop :=
  decodeStoreWorldAt code pc = some (ins, len) ∧
  match ins with
  | .base b => decodeCallLinkAt code pc = some (b, len)
  | _       => decodeCallLinkAt code pc = none

/-- Closed 2-state flag-safety CFG invariant for `X86_64StoreWorldSem` (and `X86_64CallLinkSem`). -/
structure FlagSafeCfgSW (code : List UInt8) (SafePC LivePC : Nat → Prop) : Prop where
  safe_step : ∀ pc, SafePC pc →
    ∃ ins len, decodeBothAt code pc ins len ∧
      flagConsumingSW ins = false ∧
      (if flagDefiningSW ins then LivePC (pc + len) ∨ SafePC (pc + len)
       else match ins with
         | .base .ret => True
         | .base (.jmpRel32 disp) => ∀ tgt : Nat, (pc + 5 : Int) + disp.toInt = (tgt : Int) → SafePC tgt
         | _ => SafePC (pc + len))
  live_step : ∀ pc, LivePC pc →
    ∃ ins len, decodeBothAt code pc ins len ∧
      flagClobberingSW ins = false ∧
      (match ins with
        | .base .ret => True
        | .base (.jmpRel32 disp) =>
            ∀ tgt : Nat, (pc + 5 : Int) + disp.toInt = (tgt : Int) → LivePC tgt ∨ SafePC tgt
        | .base (.jeRel32 disp) | .base (.jaeRel32 disp) =>
            (LivePC (pc + 6) ∨ SafePC (pc + 6)) ∧
            (∀ tgt : Nat, (pc + 6 : Int) + disp.toInt = (tgt : Int) → LivePC tgt ∨ SafePC tgt)
        | _ => LivePC (pc + len) ∨ SafePC (pc + len))

private theorem stepCallLink_not_halted {code linkEnv havoc a b}
    (h : StepCallLink code linkEnv havoc a b) : a.halted = false := by
  cases h <;> assumption

private theorem stepSWNonCall_not_halted {code a b}
    (h : StepStoreWorldNonCall code a b) : a.halted = false := by
  cases h <;> assumption

/-- General simulation for `ExecCallLink` under `FlagSafeCfgCL`. -/
theorem execCallLink_to_strictFlags_of_cfg {code linkEnv havoc SafePC LivePC}
    (hcfg : FlagSafeCfgCL code SafePC LivePC) :
    ∀ {n s0 s1} (flOpt0 : Option CallFlags),
      ((LivePC s0.pc ∧ flOpt0 = some s0.flags) ∨ SafePC s0.pc) →
      ExecCallLink code linkEnv havoc n s0 s1 →
      ∃ flOpt1, ExecCallLinkStrictFlags code linkEnv havoc n ⟨s0, flOpt0⟩ ⟨s1, flOpt1⟩ := by
  intro n s0 s1 flOpt0 hinv hex
  induction hex generalizing flOpt0 with
  | zero st => exact ⟨flOpt0, .zero ⟨st, flOpt0⟩⟩
  | @step m a b c h1 hrest ih =>
    have hstep_info : ∃ ins len, decodeCallLinkAt code a.pc = some (ins, len) ∧
        (flagPreservingCL ins = true → b.flags = a.flags) ∧
        (flagConsumingCL ins = true → b.flags = a.flags) ∧
        (match ins with
          | .ret => b.halted = true
          | .jmpRel32 disp => (a.pc + 5 : Int) + disp.toInt = (b.pc : Int)
          | .jeRel32 disp | .jaeRel32 disp =>
              b.pc = a.pc + 6 ∨ (a.pc + 6 : Int) + disp.toInt = (b.pc : Int)
          | _ => b.pc = a.pc + len) := by
      cases h1 with
      | pushRbx _ hd _ => exact ⟨_, _, hd, fun _ => rfl, fun _ => rfl, rfl⟩
      | popRbx _ hd _ _ _ => exact ⟨_, _, hd, fun _ => rfl, fun _ => rfl, rfl⟩
      | subRspImm32 _ hd _ => exact ⟨_, _, hd, fun _ => rfl, fun _ => rfl, rfl⟩
      | addRspImm32 _ hd _ _ => exact ⟨_, _, hd, fun _ => rfl, fun _ => rfl, rfl⟩
      | loadSlot _ hd _ =>
        exact ⟨_, _, hd, fun _ => by cases ‹SlotReg› <;> rfl, fun _ => by cases ‹SlotReg› <;> rfl, rfl⟩
      | storeSlot _ hd _ => exact ⟨_, _, hd, fun _ => rfl, fun _ => rfl, rfl⟩
      | movabsRax _ hd => exact ⟨_, _, hd, fun _ => rfl, fun _ => rfl, rfl⟩
      | addRaxRcx _ hd | subRaxRcx _ hd | imulRaxRcx _ hd | andRaxRcx _ hd | orRaxRcx _ hd
      | xorRaxRcx _ hd | shlRaxCl _ hd | shrRaxCl _ hd
      | seteAl _ hd | setneAl _ hd | setbAl _ hd | setbeAl _ hd | setlAl _ hd | setleAl _ hd
      | movzxRaxAl _ hd | loadMem _ hd _ | xorEaxEax _ hd | incRax _ hd =>
        exact ⟨_, _, hd, fun _ => rfl, fun _ => rfl, rfl⟩
      | cmpRaxRcx _ hd | testRaxRax _ hd =>
        exact ⟨_, _, hd, fun h => by simp [flagPreservingCL, flagDefiningCL] at h,
          fun h => by simp [flagConsumingCL] at h, rfl⟩
      | jeRel32 _ hd ht =>
        refine ⟨_, _, hd, fun _ => rfl, fun _ => rfl, ?_⟩
        split at ht
        · exact Or.inr ht
        · exact Or.inl ht
      | jaeRel32 _ hd ht =>
        refine ⟨_, _, hd, fun _ => rfl, fun _ => rfl, ?_⟩
        split at ht
        · exact Or.inr ht
        · exact Or.inl ht
      | jmpRel32 _ hd ht => exact ⟨_, _, hd, fun _ => rfl, fun _ => rfl, ht⟩
      | callRel32 _ hd _ _ _ _ _ =>
        exact ⟨_, _, hd, fun h => by simp [flagPreservingCL, flagClobberingCL] at h,
          fun h => by simp [flagConsumingCL] at h, rfl⟩
      | ret _ hd _ _ _ => exact ⟨_, _, hd, fun _ => rfl, fun _ => rfl, rfl⟩
    rcases hstep_info with ⟨ins, len, hdec, hpresF, hconsF, hpc⟩
    have hhalt_stop : b.halted = true → m = 0 ∧ b = c := by
      intro hh
      cases hrest with
      | zero _ => exact ⟨rfl, rfl⟩
      | step h2 _ => have hr2 := stepCallLink_not_halted h2; rw [hh] at hr2; cases hr2
    rcases hinv with ⟨hL, hflEq⟩ | hS
    · rcases hcfg.live_step a.pc hL with ⟨ins', len', hdec', hncl, hnext⟩
      rw [hdec] at hdec'; simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
      rcases hdec' with ⟨rfl, rfl⟩
      rcases cl_flag_class_partition ins with ⟨hcl, _, _, _⟩ | ⟨hcl, hdef, hcon, _⟩ |
        ⟨hcl, hdef, hcon, _⟩ | ⟨hcl, hdef, hcon, hpr⟩
      · rw [hcl] at hncl; cases hncl
      · have htr : strictFlagsTransitionCL ins flOpt0 b = some (some b.flags) := by
          unfold strictFlagsTransitionCL; simp only [hcon, hcl, Bool.false_eq_true, ↓reduceIte, hdef]
        have hinvB : (LivePC b.pc ∧ some b.flags = some b.flags) ∨ SafePC b.pc := by
          cases ins with
          | cmpRaxRcx | testRaxRax =>
            rw [hpc]; rcases hnext with hL' | hS'
            · exact Or.inl ⟨hL', rfl⟩
            · exact Or.inr hS'
          | _ => simp [flagDefiningCL] at hdef
        rcases ih (some b.flags) hinvB with ⟨fl1, hex'⟩
        exact ⟨fl1, .step (.step hdec (fun h => by rw [hcon] at h; cases h) h1 htr) hex'⟩
      · have htr : strictFlagsTransitionCL ins flOpt0 b = some (some a.flags) := by
          unfold strictFlagsTransitionCL; simp only [hcon, ↓reduceIte, hflEq]
        have hfp : b.flags = a.flags := hconsF hcon
        have hinvB : (LivePC b.pc ∧ some a.flags = some b.flags) ∨ SafePC b.pc := by
          cases ins with
          | seteAl | setneAl | setbAl | setbeAl | setlAl | setleAl =>
            rw [hpc]; rcases hnext with hL' | hS'
            · exact Or.inl ⟨hL', congrArg some hfp.symm⟩
            · exact Or.inr hS'
          | jeRel32 disp | jaeRel32 disp =>
            rcases hpc with hfall | hbr
            · rw [hfall]; rcases hnext.1 with hL' | hS'
              · exact Or.inl ⟨hL', congrArg some hfp.symm⟩
              · exact Or.inr hS'
            · rcases hnext.2 b.pc hbr with hL' | hS'
              · exact Or.inl ⟨hL', congrArg some hfp.symm⟩
              · exact Or.inr hS'
          | _ => simp [flagConsumingCL] at hcon
        rcases ih (some a.flags) hinvB with ⟨fl1, hex'⟩
        exact ⟨fl1, .step (.step hdec (fun _ => hflEq) h1 htr) hex'⟩
      · have htr : strictFlagsTransitionCL ins flOpt0 b = some flOpt0 := by
          unfold strictFlagsTransitionCL; simp only [hcon, hcl, hdef, Bool.false_eq_true, ↓reduceIte]
        have hfp : b.flags = a.flags := hpresF hpr
        cases ins with
        | ret =>
          rcases hhalt_stop hpc with ⟨rfl, rfl⟩
          exact ⟨flOpt0, .step (.step hdec (fun h => by rw [hcon] at h; cases h) h1 htr) (.zero _)⟩
        | jmpRel32 disp =>
          have hinvB : (LivePC b.pc ∧ flOpt0 = some b.flags) ∨ SafePC b.pc := by
            rcases hnext b.pc hpc with hL' | hS'
            · exact Or.inl ⟨hL', by rw [hflEq, hfp]⟩
            · exact Or.inr hS'
          rcases ih flOpt0 hinvB with ⟨fl1, hex'⟩
          exact ⟨fl1, .step (.step hdec (fun h => by rw [hcon] at h; cases h) h1 htr) hex'⟩
        | jeRel32 _ | jaeRel32 _ => simp [flagConsumingCL] at hcon
        | _ =>
          have hinvB : (LivePC b.pc ∧ flOpt0 = some b.flags) ∨ SafePC b.pc := by
            rw [hpc]; rcases hnext with hL' | hS'
            · exact Or.inl ⟨hL', by rw [hflEq, hfp]⟩
            · exact Or.inr hS'
          rcases ih flOpt0 hinvB with ⟨fl1, hex'⟩
          exact ⟨fl1, .step (.step hdec (fun h => by rw [hcon] at h; cases h) h1 htr) hex'⟩
    · rcases hcfg.safe_step a.pc hS with ⟨ins', len', hdec', hnc, hnext⟩
      rw [hdec] at hdec'; simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
      rcases hdec' with ⟨rfl, rfl⟩
      rcases cl_flag_class_partition ins with ⟨hcl, hdef, hcon, _⟩ | ⟨hcl, hdef, hcon, _⟩ |
        ⟨_, _, hcon, _⟩ | ⟨hcl, hdef, hcon, _⟩
      · simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hnext
        have htr : strictFlagsTransitionCL ins flOpt0 b = some none := by
          unfold strictFlagsTransitionCL; simp only [hcon, Bool.false_eq_true, ↓reduceIte, hcl]
        have hSb : SafePC b.pc := by
          cases ins with
          | ret | jmpRel32 _ | jeRel32 _ | jaeRel32 _ => simp [flagClobberingCL] at hcl
          | _ => rw [hpc]; exact hnext
        rcases ih none (Or.inr hSb) with ⟨fl1, hex'⟩
        exact ⟨fl1, .step (.step hdec (fun h => by rw [hcon] at h; cases h) h1 htr) hex'⟩
      · simp only [hdef, ↓reduceIte] at hnext
        have htr : strictFlagsTransitionCL ins flOpt0 b = some (some b.flags) := by
          unfold strictFlagsTransitionCL; simp only [hcon, hcl, Bool.false_eq_true, ↓reduceIte, hdef]
        have hinvB : (LivePC b.pc ∧ some b.flags = some b.flags) ∨ SafePC b.pc := by
          cases ins with
          | cmpRaxRcx | testRaxRax =>
            rw [hpc]; rcases hnext with hL' | hS'
            · exact Or.inl ⟨hL', rfl⟩
            · exact Or.inr hS'
          | _ => simp [flagDefiningCL] at hdef
        rcases ih (some b.flags) hinvB with ⟨fl1, hex'⟩
        exact ⟨fl1, .step (.step hdec (fun h => by rw [hcon] at h; cases h) h1 htr) hex'⟩
      · rw [hcon] at hnc; cases hnc
      · simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hnext
        have htr : strictFlagsTransitionCL ins flOpt0 b = some flOpt0 := by
          unfold strictFlagsTransitionCL; simp only [hcon, hcl, hdef, Bool.false_eq_true, ↓reduceIte]
        cases ins with
        | ret =>
          rcases hhalt_stop hpc with ⟨rfl, rfl⟩
          exact ⟨flOpt0, .step (.step hdec (fun h => by rw [hcon] at h; cases h) h1 htr) (.zero _)⟩
        | jmpRel32 disp =>
          rcases ih flOpt0 (Or.inr (hnext b.pc hpc)) with ⟨fl1, hex'⟩
          exact ⟨fl1, .step (.step hdec (fun h => by rw [hcon] at h; cases h) h1 htr) hex'⟩
        | jeRel32 _ | jaeRel32 _ => simp [flagConsumingCL] at hcon
        | _ =>
          rcases ih flOpt0 (Or.inr (by rw [hpc]; exact hnext)) with ⟨fl1, hex'⟩
          exact ⟨fl1, .step (.step hdec (fun h => by rw [hcon] at h; cases h) h1 htr) hex'⟩

/-- Non-dependent step-PC relation for `StoreWorld` / `CallLink`. -/
def swStepPcRel (a b : CallLinkState) (ins : StoreWorldInstr) (len : Nat) : Prop :=
  match ins with
  | .base .ret => b.halted = true
  | .base (.jmpRel32 disp) => (a.pc + 5 : Int) + disp.toInt = (b.pc : Int)
  | .base (.jeRel32 disp) | .base (.jaeRel32 disp) =>
      b.pc = a.pc + 6 ∨ (a.pc + 6 : Int) + disp.toInt = (b.pc : Int)
  | _ => b.pc = a.pc + len

/-- Generic step-info extractor for `StepStoreWorldNonCall`. -/
theorem stepSWNonCall_info {code a b} (h : StepStoreWorldNonCall code a b) :
    ∃ ins len, decodeStoreWorldAt code a.pc = some (ins, len) ∧
      (flagPreservingSW ins = true → b.flags = a.flags) ∧
      (flagConsumingSW ins = true → b.flags = a.flags) ∧
      swStepPcRel a b ins len := by
  cases h with
  | pushRbx _ hd _ | popRbx _ hd _ _ _ | subRspImm32 _ hd _ | addRspImm32 _ hd _ _
  | storeSlot _ hd _ | movabsRax _ hd | addRaxRcx _ hd | subRaxRcx _ hd | imulRaxRcx _ hd
  | andRaxRcx _ hd | orRaxRcx _ hd | xorRaxRcx _ hd | shlRaxCl _ hd | shrRaxCl _ hd
  | seteAl _ hd | setneAl _ hd | setbAl _ hd | setbeAl _ hd | setlAl _ hd
  | setleAl _ hd | movzxRaxAl _ hd | loadMem _ hd _ | storeMem _ hd _
  | bswap16Ax _ hd | bswap32Eax _ hd | bswap64Rax _ hd
  | xorEaxEax _ hd | incRax _ hd =>
    exact ⟨_, _, hd, fun _ => rfl, fun _ => rfl, rfl⟩
  | cmpRaxRcx _ hd | testRaxRax _ hd =>
    exact ⟨_, _, hd, fun h => by simp [flagPreservingSW, flagDefiningSW, flagDefiningCL] at h,
      fun h => by simp [flagConsumingSW, flagConsumingCL] at h, rfl⟩
  | loadSlot _ hd _ =>
    exact ⟨_, _, hd, fun _ => by cases ‹SlotReg› <;> rfl, fun _ => by cases ‹SlotReg› <;> rfl, rfl⟩
  | jeRel32 _ hd ht =>
    refine ⟨_, _, hd, fun _ => rfl, fun _ => rfl, ?_⟩
    unfold swStepPcRel
    split at ht
    · exact Or.inr ht
    · exact Or.inl (by dsimp only; omega)
  | jaeRel32 _ hd ht =>
    refine ⟨_, _, hd, fun _ => rfl, fun _ => rfl, ?_⟩
    unfold swStepPcRel
    split at ht
    · exact Or.inr ht
    · exact Or.inl (by dsimp only; omega)
  | jmpRel32 _ hd ht => exact ⟨_, _, hd, fun _ => rfl, fun _ => rfl, ht⟩
  | ret _ hd _ _ _ => exact ⟨_, _, hd, fun _ => rfl, fun _ => rfl, rfl⟩

/-- Single-step strict-flag lifting for any `StoreWorld` step (shared between abstract & linked). -/
private theorem lift_stepSW_of_cfg {code : List UInt8} {SafePC LivePC : Nat → Prop} {a b : CallLinkState}
    (hcfg : FlagSafeCfgSW code SafePC LivePC)
    {ins len}
    (hdec : decodeStoreWorldAt code a.pc = some (ins, len))
    (hpresF : flagPreservingSW ins = true → b.flags = a.flags)
    (hconsF : flagConsumingSW ins = true → b.flags = a.flags)
    (hpc : swStepPcRel a b ins len)
    (flOpt0 : Option CallFlags)
    (hinv : (LivePC a.pc ∧ flOpt0 = some a.flags) ∨ SafePC a.pc) :
    ∃ flOpt1,
      (flagConsumingSW ins = true → flOpt0 = some a.flags) ∧
      strictFlagsTransitionSW ins flOpt0 b = some flOpt1 ∧
      (b.halted = true ∨ (LivePC b.pc ∧ flOpt1 = some b.flags) ∨ SafePC b.pc) := by
  rcases hinv with ⟨hL, hflEq⟩ | hS
  · rcases hcfg.live_step a.pc hL with ⟨ins', len', hdec', hncl, hnext⟩
    have hdec1 := hdec'.1
    rw [hdec] at hdec1; simp only [Option.some.injEq, Prod.mk.injEq] at hdec1
    rcases hdec1 with ⟨rfl, rfl⟩
    rcases sw_flag_class_partition ins with ⟨hcl, _, _, _⟩ | ⟨hcl, hdef, hcon, _⟩ |
      ⟨hcl, hdef, hcon, _⟩ | ⟨hcl, hdef, hcon, hpr⟩
    · rw [hcl] at hncl; cases hncl
    · refine ⟨some b.flags, (fun h => by rw [hcon] at h; cases h), ?_, ?_⟩
      · unfold strictFlagsTransitionSW; simp only [hcon, hcl, Bool.false_eq_true, ↓reduceIte, hdef]
      · right
        cases ins with
        | base bb =>
          cases bb with
          | cmpRaxRcx | testRaxRax =>
            rw [hpc]; rcases hnext with hL' | hS'
            · exact Or.inl ⟨hL', rfl⟩
            · exact Or.inr hS'
          | _ => simp [flagDefiningSW, flagDefiningCL] at hdef
        | _ => simp [flagDefiningSW] at hdef
    · refine ⟨some a.flags, (fun _ => hflEq), ?_, ?_⟩
      · unfold strictFlagsTransitionSW; simp only [hcon, ↓reduceIte, hflEq]
      · right
        have hfp : b.flags = a.flags := hconsF hcon
        cases ins with
        | base bb =>
          cases bb with
          | seteAl | setneAl | setbAl | setbeAl | setlAl | setleAl =>
            rw [hpc]; rcases hnext with hL' | hS'
            · exact Or.inl ⟨hL', congrArg some hfp.symm⟩
            · exact Or.inr hS'
          | jeRel32 disp | jaeRel32 disp =>
            rcases hpc with hfall | hbr
            · rw [hfall]; rcases hnext.1 with hL' | hS'
              · exact Or.inl ⟨hL', congrArg some hfp.symm⟩
              · exact Or.inr hS'
            · rcases hnext.2 b.pc hbr with hL' | hS'
              · exact Or.inl ⟨hL', congrArg some hfp.symm⟩
              · exact Or.inr hS'
          | _ => simp [flagConsumingSW, flagConsumingCL] at hcon
        | _ => simp [flagConsumingSW] at hcon
    · refine ⟨flOpt0, (fun h => by rw [hcon] at h; cases h), ?_, ?_⟩
      · unfold strictFlagsTransitionSW; simp only [hcon, hcl, hdef, Bool.false_eq_true, ↓reduceIte]
      · have hfp : b.flags = a.flags := hpresF hpr
        cases ins with
        | base bb =>
          cases bb with
          | ret => exact Or.inl hpc
          | jmpRel32 disp =>
            right; rcases hnext b.pc hpc with hL' | hS'
            · exact Or.inl ⟨hL', by rw [hflEq, hfp]⟩
            · exact Or.inr hS'
          | jeRel32 _ | jaeRel32 _ => simp [flagConsumingSW, flagConsumingCL] at hcon
          | _ =>
            right; rw [hpc]; rcases hnext with hL' | hS'
            · exact Or.inl ⟨hL', by rw [hflEq, hfp]⟩
            · exact Or.inr hS'
        | _ =>
          right; rw [hpc]; rcases hnext with hL' | hS'
          · exact Or.inl ⟨hL', by rw [hflEq, hfp]⟩
          · exact Or.inr hS'
  · rcases hcfg.safe_step a.pc hS with ⟨ins', len', hdec', hnc, hnext⟩
    have hdec1 := hdec'.1
    rw [hdec] at hdec1; simp only [Option.some.injEq, Prod.mk.injEq] at hdec1
    rcases hdec1 with ⟨rfl, rfl⟩
    rcases sw_flag_class_partition ins with ⟨hcl, hdef, hcon, _⟩ | ⟨hcl, hdef, hcon, _⟩ |
      ⟨_, _, hcon, _⟩ | ⟨hcl, hdef, hcon, _⟩
    · simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hnext
      refine ⟨none, (fun h => by rw [hcon] at h; cases h), ?_, ?_⟩
      · unfold strictFlagsTransitionSW; simp only [hcon, Bool.false_eq_true, ↓reduceIte, hcl]
      · right; right
        cases ins with
        | base bb =>
          cases bb with
          | ret | jmpRel32 _ | jeRel32 _ | jaeRel32 _ => simp [flagClobberingSW, flagClobberingCL] at hcl
          | _ => rw [hpc]; exact hnext
        | _ => simp [flagClobberingSW] at hcl
    · simp only [hdef, ↓reduceIte] at hnext
      refine ⟨some b.flags, (fun h => by rw [hcon] at h; cases h), ?_, ?_⟩
      · unfold strictFlagsTransitionSW; simp only [hcon, hcl, Bool.false_eq_true, ↓reduceIte, hdef]
      · right
        cases ins with
        | base bb =>
          cases bb with
          | cmpRaxRcx | testRaxRax =>
            rw [hpc]; rcases hnext with hL' | hS'
            · exact Or.inl ⟨hL', rfl⟩
            · exact Or.inr hS'
          | _ => simp [flagDefiningSW, flagDefiningCL] at hdef
        | _ => simp [flagDefiningSW] at hdef
    · rw [hcon] at hnc; cases hnc
    · simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hnext
      refine ⟨flOpt0, (fun h => by rw [hcon] at h; cases h), ?_, ?_⟩
      · unfold strictFlagsTransitionSW; simp only [hcon, hcl, hdef, Bool.false_eq_true, ↓reduceIte]
      · cases ins with
        | base bb =>
          cases bb with
          | ret => exact Or.inl hpc
          | jmpRel32 disp => exact Or.inr (Or.inr (hnext b.pc hpc))
          | jeRel32 _ | jaeRel32 _ => simp [flagConsumingSW, flagConsumingCL] at hcon
          | _ => exact Or.inr (Or.inr (by rw [hpc]; exact hnext))
        | _ => exact Or.inr (Or.inr (by rw [hpc]; exact hnext))

theorem execStoreWorld_to_strictFlags_of_cfg {code linkEnv havoc SafePC LivePC}
    (hcfg : FlagSafeCfgSW code SafePC LivePC) :
    ∀ {n s0 s1} (flOpt0 : Option CallFlags),
      ((LivePC s0.pc ∧ flOpt0 = some s0.flags) ∨ SafePC s0.pc) →
      ExecStoreWorld code linkEnv havoc n s0 s1 →
      ∃ flOpt1, ExecStoreWorldStrictFlags code linkEnv havoc n ⟨s0, flOpt0⟩ ⟨s1, flOpt1⟩ := by
  intro n s0 s1 flOpt0 hinv hex
  induction hex generalizing flOpt0 with
  | zero st => exact ⟨flOpt0, .zero ⟨st, flOpt0⟩⟩
  | @step m a b c h1 hrest ih =>
    have hinfo : ∃ ins len, decodeStoreWorldAt code a.pc = some (ins, len) ∧
        (flagPreservingSW ins = true → b.flags = a.flags) ∧
        (flagConsumingSW ins = true → b.flags = a.flags) ∧
        swStepPcRel a b ins len := by
      cases h1 with
      | nonCall hnc => exact stepSWNonCall_info hnc
      | callRel32 _ hd _ _ _ _ _ =>
        exact ⟨_, _, hd, fun h => by simp [flagPreservingSW, flagClobberingSW, flagClobberingCL] at h,
          fun h => by simp [flagConsumingSW, flagConsumingCL] at h, rfl⟩
    rcases hinfo with ⟨ins, len, hdec, hpr, hco, hpc⟩
    rcases lift_stepSW_of_cfg hcfg hdec hpr hco hpc flOpt0 hinv with ⟨fl1, huse, htr, hhalted | hinvB⟩
    · cases hrest with
      | zero _ => exact ⟨fl1, .step (.step hdec huse h1 htr) (.zero _)⟩
      | step h2 _ =>
        cases h2 with
        | nonCall hnc2 => have hr2 := stepSWNonCall_not_halted hnc2; rw [hhalted] at hr2; cases hr2
        | callRel32 hr2 _ _ _ _ _ _ => rw [hhalted] at hr2; cases hr2
    · rcases ih fl1 hinvB with ⟨fl2, hex'⟩
      exact ⟨fl2, .step (.step hdec huse h1 htr) hex'⟩

theorem execStoreWorldLinked_to_strictFlags_of_cfg {linkedImage callees havoc SafePC LivePC}
    (hcfg : FlagSafeCfgSW linkedImage SafePC LivePC)
    (hcallees : ∀ lc ∈ callees, LinkedCalleeEntryFlagsInvariant lc) :
    ∀ {n s0 s1} (flOpt0 : Option CallFlags),
      ((LivePC s0.pc ∧ flOpt0 = some s0.flags) ∨ SafePC s0.pc) →
      ExecStoreWorldLinked linkedImage callees havoc n s0 s1 →
      ∃ flOpt1, ExecStoreWorldLinkedStrictFlags linkedImage callees havoc n ⟨s0, flOpt0⟩ ⟨s1, flOpt1⟩ := by
  intro n s0 s1 flOpt0 hinv hex
  induction hex generalizing flOpt0 with
  | zero st => exact ⟨flOpt0, .zero ⟨st, flOpt0⟩⟩
  | @step m a b c h1 hrest ih =>
    cases h1 with
    | callerInstr hnc =>
      rcases stepSWNonCall_info hnc with ⟨ins, len, hdec, hpr, hco, hpc⟩
      rcases lift_stepSW_of_cfg hcfg hdec hpr hco hpc flOpt0 hinv with ⟨fl1, huse, htr, hhalted | hinvB⟩
      · cases hrest with
        | zero _ => exact ⟨fl1, .step (.callerInstr (.step hdec huse hnc htr)) (.zero _)⟩
        | step h2 _ =>
          cases h2 with
          | callerInstr hnc2 => have hr2 := stepSWNonCall_not_halted hnc2; rw [hhalted] at hr2; cases hr2
          | concreteCall hr2 _ _ _ _ _ _ _ _ _ => rw [hhalted] at hr2; cases hr2
      · rcases ih fl1 hinvB with ⟨fl2, hex'⟩
        exact ⟨fl2, .step (.callerInstr (.step hdec huse hnc htr)) hex'⟩
    | @concreteCall disp targetOff lc fuel cPost hrun hdec htarget hmem_lc hoff_eq hbytes halign hlim hpre hcalleeExec =>
      have hSnext : SafePC (a.pc + 5) := by
        rcases hinv with ⟨hL, _⟩ | hS
        · rcases hcfg.live_step a.pc hL with ⟨ins', len', ⟨hd', _⟩, hncl, _⟩
          rw [hdec] at hd'; simp only [Option.some.injEq, Prod.mk.injEq] at hd'
          rcases hd' with ⟨rfl, rfl⟩
          simp [flagClobberingSW, flagClobberingCL] at hncl
        · rcases hcfg.safe_step a.pc hS with ⟨ins', len', ⟨hd', _⟩, _, hnext⟩
          rw [hdec] at hd'; simp only [Option.some.injEq, Prod.mk.injEq] at hd'
          rcases hd' with ⟨rfl, rfl⟩
          exact hnext
      rcases hcalleeExec with ⟨hexec, hrsp, hret⟩
      let cInitStrict : X86_64MemSem.MemAbiInitState :=
        { rdi := a.rdi, rsi := a.rsi, rdx := a.rdx, rcx := a.rcx,
          rax0 := a.rax, r8_0 := a.r8, r9_0 := a.r9, r10_0 := a.r10, r11_0 := a.r11,
          rbx0 := a.rbx, rbp0 := a.rbp, r12_0 := a.r12, r13_0 := a.r13,
          r14_0 := a.r14, r15_0 := a.r15, rsp0 := a.rsp - 8#64,
          zf0 := none, sf0 := none, of0 := none, cf0 := none,
          mem0 := a.mem, readable := a.readable, retAddr := BitVec.ofNat 64 (a.pc + 5) }
      have hEqExec := hcallees lc hmem_lc a.writable fuel cInitStrict a.flags
      rcases ih none (Or.inr hSnext) with ⟨fl2, hex'⟩
      exact ⟨fl2, .step
        (.concreteCall (st := ⟨a, flOpt0⟩) hrun hdec htarget hmem_lc hoff_eq hbytes halign hlim hpre
          ⟨hEqExec.symm.trans hexec, hrsp, hret⟩)
        hex'⟩

/-! ### Compositional Open Fragments & Validator Proofs for `CallLink` and `StoreWorld` -/

/-- Open fragment for `StoreWorld` (and simultaneously `CallLink` via `decodeBothAt`) over `[pcEntry, pcExit)`. -/
structure FlagSafeFragBodySW (code : List UInt8) (pcEntry pcExit : Nat)
    (SafePC LivePC : Nat → Prop) : Prop where
  entry_safe : SafePC pcEntry ∨ pcEntry = pcExit
  safe_step : ∀ pc, SafePC pc → pc ≠ pcExit →
    ∃ ins len, decodeBothAt code pc ins len ∧
      flagConsumingSW ins = false ∧
      (if flagDefiningSW ins then LivePC (pc + len) ∨ SafePC (pc + len) ∨ pc + len = pcExit
       else match ins with
         | .base .ret => True
         | .base (.jmpRel32 disp) =>
             ∀ tgt : Nat, (pc + 5 : Int) + disp.toInt = (tgt : Int) → SafePC tgt ∨ tgt = pcExit
         | _ => SafePC (pc + len) ∨ pc + len = pcExit)
  live_step : ∀ pc, LivePC pc →
    ∃ ins len, decodeBothAt code pc ins len ∧
      flagClobberingSW ins = false ∧
      (match ins with
        | .base .ret => True
        | .base (.jmpRel32 disp) =>
            ∀ tgt : Nat, (pc + 5 : Int) + disp.toInt = (tgt : Int) → LivePC tgt ∨ SafePC tgt ∨ tgt = pcExit
        | .base (.jeRel32 disp) | .base (.jaeRel32 disp) =>
            (LivePC (pc + 6) ∨ SafePC (pc + 6) ∨ pc + 6 = pcExit) ∧
            (∀ tgt : Nat, (pc + 6 : Int) + disp.toInt = (tgt : Int) → LivePC tgt ∨ SafePC tgt ∨ tgt = pcExit)
        | _ => LivePC (pc + len) ∨ SafePC (pc + len) ∨ pc + len = pcExit)

def FlagSafeFragSW (code : List UInt8) (pcEntry pcExit : Nat) : Prop :=
  ∃ SafePC LivePC, FlagSafeFragBodySW code pcEntry pcExit SafePC LivePC

private theorem fragSW_empty (code : List UInt8) (pc : Nat) : FlagSafeFragSW code pc pc :=
  ⟨fun _ => False, fun _ => False, {
    entry_safe := Or.inr rfl
    safe_step := fun _ h _ => False.elim h
    live_step := fun _ h => False.elim h
  }⟩

private theorem fragSW_single (code : List UInt8) (pc len : Nat) (ins : StoreWorldInstr)
    (hdec : decodeBothAt code pc ins len)
    (hnc : flagConsumingSW ins = false)
    (hnj : ∀ d, ins ≠ .base (.jmpRel32 d)) (hnr : ins ≠ .base .ret) :
    FlagSafeFragSW code pc (pc + len) := by
  refine ⟨fun p => p = pc, fun _ => False, {
    entry_safe := Or.inl rfl
    safe_step := ?_
    live_step := fun _ h => False.elim h
  }⟩
  intro p hp _; subst hp
  refine ⟨ins, len, hdec, hnc, ?_⟩
  cases hdef : flagDefiningSW ins with
  | true => exact Or.inr (Or.inr rfl)
  | false =>
    cases ins with
    | base b =>
      cases b with
      | ret => exact False.elim (hnr rfl)
      | jmpRel32 d => exact False.elim (hnj d rfl)
      | _ => exact Or.inr rfl
    | _ => exact Or.inr rfl

private theorem fragSW_seq {code : List UInt8} {pc0 pc1 pc2 : Nat}
    (f1 : FlagSafeFragSW code pc0 pc1) (f2 : FlagSafeFragSW code pc1 pc2) :
    FlagSafeFragSW code pc0 pc2 := by
  rcases f1 with ⟨S1, L1, f1⟩
  rcases f2 with ⟨S2, L2, f2⟩
  refine ⟨fun p => (S1 p ∧ p ≠ pc1) ∨ S2 p, fun p => L1 p ∨ L2 p, {
    entry_safe := ?_
    safe_step := ?_
    live_step := ?_
  }⟩
  · rcases f1.entry_safe with h1 | rfl
    · by_cases h : pc0 = pc1
      · subst h
        rcases f2.entry_safe with h2 | rfl
        · exact Or.inl (Or.inr h2)
        · exact Or.inr rfl
      · exact Or.inl (Or.inl ⟨h1, h⟩)
    · rcases f2.entry_safe with h2 | rfl
      · exact Or.inl (Or.inr h2)
      · exact Or.inr rfl
  · intro p hp hne2
    have lift1 : ∀ q, S1 q ∨ q = pc1 → ((S1 q ∧ q ≠ pc1) ∨ S2 q) ∨ q = pc2 := by
      intro q hq
      by_cases hq1 : q = pc1
      · subst hq1
        rcases f2.entry_safe with h2 | rfl
        · exact Or.inl (Or.inr h2)
        · exact Or.inr rfl
      · rcases hq with hS1 | hEq
        · exact Or.inl (Or.inl ⟨hS1, hq1⟩)
        · exact False.elim (hq1 hEq)
    rcases hp with ⟨h1, hne1⟩ | h2
    · rcases f1.safe_step p h1 hne1 with ⟨ins, len, hd, hnc, hn⟩
      refine ⟨ins, len, hd, hnc, ?_⟩
      cases hdef : flagDefiningSW ins with
      | true =>
        simp only [hdef, ↓reduceIte] at hn ⊢
        rcases hn with hL | hS | he
        · exact Or.inl (Or.inl hL)
        · exact Or.inr (lift1 (p + len) (Or.inl hS))
        · exact Or.inr (lift1 (p + len) (Or.inr he))
      | false =>
        simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
        cases ins with
        | base b =>
          cases b with
          | ret => trivial
          | jmpRel32 d => intro tgt ht; exact lift1 tgt (hn tgt ht)
          | _ => exact lift1 (p + len) hn
        | _ => exact lift1 (p + len) hn
    · rcases f2.safe_step p h2 hne2 with ⟨ins, len, hd, hnc, hn⟩
      refine ⟨ins, len, hd, hnc, ?_⟩
      cases hdef : flagDefiningSW ins with
      | true =>
        simp only [hdef, ↓reduceIte] at hn ⊢
        rcases hn with hL | hS | he
        · exact Or.inl (Or.inr hL)
        · exact Or.inr (Or.inl (Or.inr hS))
        · exact Or.inr (Or.inr he)
      | false =>
        simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
        cases ins with
        | base b =>
          cases b with
          | ret => trivial
          | jmpRel32 d =>
            intro tgt ht
            rcases hn tgt ht with hS | he
            · exact Or.inl (Or.inr hS)
            · exact Or.inr he
          | _ =>
            rcases hn with hS | he
            · exact Or.inl (Or.inr hS)
            · exact Or.inr he
        | _ =>
          rcases hn with hS | he
          · exact Or.inl (Or.inr hS)
          · exact Or.inr he
  · intro p hp
    have liftL1 : ∀ q, L1 q ∨ S1 q ∨ q = pc1 →
        (L1 q ∨ L2 q) ∨ ((S1 q ∧ q ≠ pc1) ∨ S2 q) ∨ q = pc2 := by
      intro q hq
      rcases hq with hL | hS | he
      · exact Or.inl (Or.inl hL)
      · by_cases hq1 : q = pc1
        · subst hq1; rcases f2.entry_safe with h2 | rfl
          · exact Or.inr (Or.inl (Or.inr h2))
          · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl (Or.inl ⟨hS, hq1⟩))
      · subst he; rcases f2.entry_safe with h2 | rfl
        · exact Or.inr (Or.inl (Or.inr h2))
        · exact Or.inr (Or.inr rfl)
    have liftL2 : ∀ q, L2 q ∨ S2 q ∨ q = pc2 →
        (L1 q ∨ L2 q) ∨ ((S1 q ∧ q ≠ pc1) ∨ S2 q) ∨ q = pc2 := by
      intro q hq
      rcases hq with hL | hS | he
      · exact Or.inl (Or.inr hL)
      · exact Or.inr (Or.inl (Or.inr hS))
      · exact Or.inr (Or.inr he)
    rcases hp with h1 | h2
    · rcases f1.live_step p h1 with ⟨ins, len, hd, hncl, hn⟩
      refine ⟨ins, len, hd, hncl, ?_⟩
      cases ins with
      | base b =>
        cases b with
        | ret => trivial
        | jmpRel32 d => intro tgt ht; exact liftL1 tgt (hn tgt ht)
        | jeRel32 d | jaeRel32 d => exact ⟨liftL1 (p + 6) hn.1, fun tgt ht => liftL1 tgt (hn.2 tgt ht)⟩
        | _ => exact liftL1 (p + len) hn
      | _ => exact liftL1 (p + len) hn
    · rcases f2.live_step p h2 with ⟨ins, len, hd, hncl, hn⟩
      refine ⟨ins, len, hd, hncl, ?_⟩
      cases ins with
      | base b =>
        cases b with
        | ret => trivial
        | jmpRel32 d => intro tgt ht; exact liftL2 tgt (hn tgt ht)
        | jeRel32 d | jaeRel32 d => exact ⟨liftL2 (p + 6) hn.1, fun tgt ht => liftL2 tgt (hn.2 tgt ht)⟩
        | _ => exact liftL2 (p + len) hn
      | _ => exact liftL2 (p + len) hn

private theorem fragSW_close {code : List UInt8} {pc0 pc1 : Nat}
    (f1 : FlagSafeFragSW code pc0 pc1)
    {S2 L2 : Nat → Prop} (h2entry : S2 pc1) (hcfg2 : FlagSafeCfgSW code S2 L2) :
    ∃ SafePC LivePC, SafePC pc0 ∧ FlagSafeCfgSW code SafePC LivePC := by
  rcases f1 with ⟨S1, L1, f1⟩
  refine ⟨fun p => (S1 p ∧ p ≠ pc1) ∨ S2 p, fun p => L1 p ∨ L2 p, ?_, ?_⟩
  · rcases f1.entry_safe with h1 | rfl
    · by_cases h : pc0 = pc1
      · subst h; exact Or.inr h2entry
      · exact Or.inl ⟨h1, h⟩
    · exact Or.inr h2entry
  · refine { safe_step := ?_, live_step := ?_ }
    · intro p hp
      have lift1 : ∀ q, S1 q ∨ q = pc1 → (S1 q ∧ q ≠ pc1) ∨ S2 q := by
        intro q hq
        by_cases hq1 : q = pc1
        · subst hq1; exact Or.inr h2entry
        · rcases hq with hS1 | hEq
          · exact Or.inl ⟨hS1, hq1⟩
          · exact False.elim (hq1 hEq)
      rcases hp with ⟨h1, hne1⟩ | h2
      · rcases f1.safe_step p h1 hne1 with ⟨ins, len, hd, hnc, hn⟩
        refine ⟨ins, len, hd, hnc, ?_⟩
        cases hdef : flagDefiningSW ins with
        | true =>
          simp only [hdef, ↓reduceIte] at hn ⊢
          rcases hn with hL | hS | he
          · exact Or.inl (Or.inl hL)
          · exact Or.inr (lift1 (p + len) (Or.inl hS))
          · exact Or.inr (lift1 (p + len) (Or.inr he))
        | false =>
          simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
          cases ins with
          | base b =>
            cases b with
            | ret => trivial
            | jmpRel32 d => intro tgt ht; exact lift1 tgt (hn tgt ht)
            | _ => exact lift1 (p + len) hn
          | _ => exact lift1 (p + len) hn
      · rcases hcfg2.safe_step p h2 with ⟨ins, len, hd, hnc, hn⟩
        refine ⟨ins, len, hd, hnc, ?_⟩
        cases hdef : flagDefiningSW ins with
        | true =>
          simp only [hdef, ↓reduceIte] at hn ⊢
          rcases hn with hL | hS
          · exact Or.inl (Or.inr hL)
          · exact Or.inr (Or.inr hS)
        | false =>
          simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
          cases ins with
          | base b =>
            cases b with
            | ret => trivial
            | jmpRel32 d => intro tgt ht; exact Or.inr (hn tgt ht)
            | _ => exact Or.inr hn
          | _ => exact Or.inr hn
    · intro p hp
      have liftL1 : ∀ q, L1 q ∨ S1 q ∨ q = pc1 →
          (L1 q ∨ L2 q) ∨ ((S1 q ∧ q ≠ pc1) ∨ S2 q) := by
        intro q hq
        rcases hq with hL | hS | he
        · exact Or.inl (Or.inl hL)
        · by_cases hq1 : q = pc1
          · subst hq1; exact Or.inr (Or.inr h2entry)
          · exact Or.inr (Or.inl ⟨hS, hq1⟩)
        · subst he; exact Or.inr (Or.inr h2entry)
      have liftL2 : ∀ q, L2 q ∨ S2 q →
          (L1 q ∨ L2 q) ∨ ((S1 q ∧ q ≠ pc1) ∨ S2 q) := by
        intro q hq
        rcases hq with hL | hS
        · exact Or.inl (Or.inr hL)
        · exact Or.inr (Or.inr hS)
      rcases hp with h1 | h2
      · rcases f1.live_step p h1 with ⟨ins, len, hd, hncl, hn⟩
        refine ⟨ins, len, hd, hncl, ?_⟩
        cases ins with
        | base b =>
          cases b with
          | ret => trivial
          | jmpRel32 d => intro tgt ht; exact liftL1 tgt (hn tgt ht)
          | jeRel32 d | jaeRel32 d => exact ⟨liftL1 (p + 6) hn.1, fun tgt ht => liftL1 tgt (hn.2 tgt ht)⟩
          | _ => exact liftL1 (p + len) hn
        | _ => exact liftL1 (p + len) hn
      · rcases hcfg2.live_step p h2 with ⟨ins, len, hd, hncl, hn⟩
        refine ⟨ins, len, hd, hncl, ?_⟩
        cases ins with
        | base b =>
          cases b with
          | ret => trivial
          | jmpRel32 d => intro tgt ht; exact liftL2 tgt (hn tgt ht)
          | jeRel32 d | jaeRel32 d => exact ⟨liftL2 (p + 6) hn.1, fun tgt ht => liftL2 tgt (hn.2 tgt ht)⟩
          | _ => exact liftL2 (p + len) hn
        | _ => exact liftL2 (p + len) hn

/-- Byte-level decode helpers for `StoreWorld` (and `CallLink`). -/
private theorem hasBytesAt_split {code : List UInt8} {pc : Nat} {bs1 bs2 : List UInt8}
    (h : hasBytesAt code pc (bs1 ++ bs2)) :
    hasBytesAt code pc bs1 ∧ hasBytesAt code (pc + bs1.length) bs2 :=
  hasBytesAt_append.mp h

private theorem fragSW_loadSlot {code : List UInt8} {pc s : Nat} {r : SlotReg}
    (hb : hasBytesAt code pc (loadSlotBytes r s)) :
    FlagSafeFragSW code pc (pc + 8) := by
  have hd : ∃ d, decodeBothAt code pc (.base (.loadSlot r d)) 8 := by
    unfold hasBytesAt loadSlotBytes u32le at hb
    cases r <;> (simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hb, List.cons_append, List.nil_append]; exact ⟨_, rfl, rfl⟩)
  rcases hd with ⟨d, hd⟩
  exact fragSW_single code pc 8 (.base (.loadSlot r d)) hd rfl
    (fun _ h => by cases h) (fun h => by cases h)

private theorem fragSW_storeSlot {code : List UInt8} {pc s : Nat} {r : SlotReg}
    (hb : hasBytesAt code pc (storeSlotBytes r s)) :
    FlagSafeFragSW code pc (pc + 8) := by
  have hd : ∃ d, decodeBothAt code pc (.base (.storeSlot r d)) 8 := by
    unfold hasBytesAt storeSlotBytes u32le at hb
    cases r <;> (simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hb, List.cons_append, List.nil_append]; exact ⟨_, rfl, rfl⟩)
  rcases hd with ⟨d, hd⟩
  exact fragSW_single code pc 8 (.base (.storeSlot r d)) hd rfl
    (fun _ h => by cases h) (fun h => by cases h)

private theorem fragSW_prologue {code : List UInt8} {pc frameBytes : Nat}
    (hb : hasBytesAt code pc (prologueBytes frameBytes)) :
    FlagSafeFragSW code pc (pc + (prologueBytes frameBytes).length) := by
  have hlen : (prologueBytes frameBytes).length = 40 := by
    simp only [prologueBytes, storeSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
  rw [hlen]
  unfold prologueBytes at hb
  have hpush : hasBytesAt code pc [0x53] := by
    have := hasBytesAt_split (bs1 := [0x53]) (bs2 := [0x48, 0x81, 0xec] ++ u32le frameBytes ++
      storeSlotBytes .rdi 0 ++ storeSlotBytes .rsi 1 ++ storeSlotBytes .rdx 2 ++ storeSlotBytes .rcx 3)
      (by simpa [List.append_assoc] using hb)
    exact this.1
  have hrest1 : hasBytesAt code (pc + 1) ([0x48, 0x81, 0xec] ++ u32le frameBytes ++
      storeSlotBytes .rdi 0 ++ storeSlotBytes .rsi 1 ++ storeSlotBytes .rdx 2 ++ storeSlotBytes .rcx 3) := by
    have := hasBytesAt_split (bs1 := [0x53]) (bs2 := [0x48, 0x81, 0xec] ++ u32le frameBytes ++
      storeSlotBytes .rdi 0 ++ storeSlotBytes .rsi 1 ++ storeSlotBytes .rdx 2 ++ storeSlotBytes .rcx 3)
      (by simpa [List.append_assoc] using hb)
    exact this.2
  have hsub_and := hasBytesAt_split (bs1 := [0x48, 0x81, 0xec] ++ u32le frameBytes)
    (bs2 := storeSlotBytes .rdi 0 ++ storeSlotBytes .rsi 1 ++ storeSlotBytes .rdx 2 ++ storeSlotBytes .rcx 3)
    (by simpa [List.append_assoc] using hrest1)
  have hst0_and := hasBytesAt_split (bs1 := storeSlotBytes .rdi 0)
    (bs2 := storeSlotBytes .rsi 1 ++ storeSlotBytes .rdx 2 ++ storeSlotBytes .rcx 3)
    (by simpa [List.append_assoc] using hsub_and.2)
  have hst1_and := hasBytesAt_split (bs1 := storeSlotBytes .rsi 1)
    (bs2 := storeSlotBytes .rdx 2 ++ storeSlotBytes .rcx 3)
    (by simpa [List.append_assoc] using hst0_and.2)
  have hst2_and := hasBytesAt_split (bs1 := storeSlotBytes .rdx 2)
    (bs2 := storeSlotBytes .rcx 3) hst1_and.2
  have hdPush : decodeBothAt code pc (.base .pushRbx) 1 := by
    unfold hasBytesAt at hpush; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hpush]; exact ⟨rfl, rfl⟩
  have hdSub : ∃ imm, decodeBothAt code (pc + 1) (.base (.subRspImm32 imm)) 7 := by
    have hs := hsub_and.1; unfold hasBytesAt u32le at hs
    simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs, List.cons_append, List.nil_append]; exact ⟨_, rfl, rfl⟩
  rcases hdSub with ⟨imm, hdSub⟩
  have f0 := fragSW_single code pc 1 (.base .pushRbx) hdPush rfl (fun _ h => by cases h) (fun h => by cases h)
  have f1 := fragSW_single code (pc + 1) 7 (.base (.subRspImm32 imm)) hdSub rfl (fun _ h => by cases h) (fun h => by cases h)
  have hlenSub : ([0x48, 0x81, 0xec] ++ u32le frameBytes).length = 7 := by
    simp only [u32le, List.length_append, List.length_cons, List.length_nil]
  have hlenSt : ∀ r s, (storeSlotBytes r s).length = 8 := fun r s => by
    cases r <;> simp only [storeSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
  have f2 := fragSW_storeSlot (by simpa only [hlenSub, Nat.add_assoc] using hst0_and.1)
  have f3 := fragSW_storeSlot (by simpa only [hlenSub, hlenSt, Nat.add_assoc] using hst1_and.1)
  have f4 := fragSW_storeSlot (by simpa only [hlenSub, hlenSt, Nat.add_assoc] using hst2_and.1)
  have f5 := fragSW_storeSlot (by simpa only [hlenSub, hlenSt, Nat.add_assoc] using hst2_and.2)
  have fall := fragSW_seq f0 (fragSW_seq f1 (fragSW_seq f2 (fragSW_seq f3 (fragSW_seq f4 f5))))
  simpa only [Nat.add_assoc] using fall

private theorem fragSW_epilogue {code : List UInt8} {pc retSlot frameBytes : Nat}
    (hb : hasBytesAt code pc (epilogueBytes retSlot frameBytes)) :
    ∃ SafePC LivePC, SafePC pc ∧ FlagSafeCfgSW code SafePC LivePC := by
  unfold epilogueBytes at hb
  have h1 := hasBytesAt_split (bs1 := loadSlotBytes .rax retSlot)
    (bs2 := [0x48, 0x81, 0xc4] ++ u32le frameBytes ++ [0x5b, 0xc3]) (by simpa [List.append_assoc] using hb)
  have hlenLd : (loadSlotBytes .rax retSlot).length = 8 := by
    simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
  have h2 := hasBytesAt_split (bs1 := [0x48, 0x81, 0xc4] ++ u32le frameBytes)
    (bs2 := [0x5b, 0xc3]) (by simpa [hlenLd, List.append_assoc] using h1.2)
  have hlenAdd : ([0x48, 0x81, 0xc4] ++ u32le frameBytes).length = 7 := by
    simp only [u32le, List.length_append, List.length_cons, List.length_nil]
  have h3 := hasBytesAt_split (bs1 := [0x5b]) (bs2 := [0xc3]) (by simpa [hlenAdd, Nat.add_assoc] using h2.2)
  have fLd := fragSW_loadSlot h1.1
  have hdAdd : ∃ imm, decodeBothAt code (pc + 8) (.base (.addRspImm32 imm)) 7 := by
    have hs := h2.1; unfold hasBytesAt u32le at hs
    simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs, List.cons_append, List.nil_append]; exact ⟨_, rfl, rfl⟩
  rcases hdAdd with ⟨imm, hdAdd⟩
  have fAdd := fragSW_single code (pc + 8) 7 (.base (.addRspImm32 imm)) hdAdd rfl
    (fun _ h => by cases h) (fun h => by cases h)
  have hdPop : decodeBothAt code (pc + 15) (.base .popRbx) 1 := by
    have hs := h3.1; unfold hasBytesAt at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩
  have fPop := fragSW_single code (pc + 15) 1 (.base .popRbx) hdPop rfl
    (fun _ h => by cases h) (fun h => by cases h)
  have hdRet : decodeBothAt code (pc + 16) (.base .ret) 1 := by
    have hs := h3.2; unfold hasBytesAt at hs
    simp only [List.length_singleton, Nat.add_assoc] at hs
    simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩
  have hcfgRet : FlagSafeCfgSW code (fun p => p = pc + 16) (fun _ => False) := {
    safe_step := fun p hp => by subst hp; exact ⟨.base .ret, 1, hdRet, rfl, trivial⟩
    live_step := fun _ h => False.elim h
  }
  have fPre : FlagSafeFragSW code pc (pc + 16) := by
    simpa only [Nat.add_assoc] using fragSW_seq fLd (fragSW_seq fAdd fPop)
  exact fragSW_close fPre (S2 := fun p => p = pc + 16) (L2 := fun _ => False) rfl hcfgRet

private theorem fragSW_cmp_setcc {code : List UInt8} {pc : Nat} {ins : CallLinkInstr}
    (h1 : decodeBothAt code pc (.base .cmpRaxRcx) 3)
    (h2 : decodeBothAt code (pc + 3) (.base ins) 3)
    (hncl : flagClobberingCL ins = false)
    (hnoJ : ∀ d, ins ≠ .jmpRel32 d) (hnoJe : ∀ d, ins ≠ .jeRel32 d)
    (hnoJae : ∀ d, ins ≠ .jaeRel32 d) (hnoRet : ins ≠ .ret) :
    FlagSafeFragSW code pc (pc + 6) := by
  refine ⟨fun p => p = pc, fun p => p = pc + 3, {
    entry_safe := Or.inl rfl
    safe_step := ?_
    live_step := ?_
  }⟩
  · intro p hp _; subst hp
    exact ⟨.base .cmpRaxRcx, 3, h1, rfl, Or.inl rfl⟩
  · intro p hp; subst hp
    refine ⟨.base ins, 3, h2, hncl, ?_⟩
    cases ins with
    | ret => exact False.elim (hnoRet rfl)
    | jmpRel32 d => exact False.elim (hnoJ d rfl)
    | jeRel32 d => exact False.elim (hnoJe d rfl)
    | jaeRel32 d => exact False.elim (hnoJae d rfl)
    | _ => exact Or.inr (Or.inr (by omega))

private theorem fragSW_binOpCore (op : ScalarBinOp) {code : List UInt8} {pc : Nat}
    (hb : hasBytesAt code pc (binOpCoreBytes op)) :
    FlagSafeFragSW code pc (pc + (binOpCoreBytes op).length) := by
  cases op with
  | add | sub | mul | band | bor | bxor | shl | shr =>
    unfold binOpCoreBytes hasBytesAt at hb
    first
    | exact fragSW_single code pc 3 (.base .addRaxRcx) (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hb]; exact ⟨rfl, rfl⟩) rfl (fun _ h => by cases h) (fun h => by cases h)
    | exact fragSW_single code pc 3 (.base .subRaxRcx) (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hb]; exact ⟨rfl, rfl⟩) rfl (fun _ h => by cases h) (fun h => by cases h)
    | exact fragSW_single code pc 4 (.base .imulRaxRcx) (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hb]; exact ⟨rfl, rfl⟩) rfl (fun _ h => by cases h) (fun h => by cases h)
    | exact fragSW_single code pc 3 (.base .andRaxRcx) (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hb]; exact ⟨rfl, rfl⟩) rfl (fun _ h => by cases h) (fun h => by cases h)
    | exact fragSW_single code pc 3 (.base .orRaxRcx) (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hb]; exact ⟨rfl, rfl⟩) rfl (fun _ h => by cases h) (fun h => by cases h)
    | exact fragSW_single code pc 3 (.base .xorRaxRcx) (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hb]; exact ⟨rfl, rfl⟩) rfl (fun _ h => by cases h) (fun h => by cases h)
    | exact fragSW_single code pc 3 (.base .shlRaxCl) (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hb]; exact ⟨rfl, rfl⟩) rfl (fun _ h => by cases h) (fun h => by cases h)
    | exact fragSW_single code pc 3 (.base .shrRaxCl) (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hb]; exact ⟨rfl, rfl⟩) rfl (fun _ h => by cases h) (fun h => by cases h)
  | eq | ne | ult | ule | slt | sle =>
    unfold binOpCoreBytes at hb ⊢
    have h1 := hasBytesAt_split (bs1 := [0x48, 0x39, 0xc8]) (bs2 := _) (by exact hb)
    have h2 := hasBytesAt_split (bs1 := [0x0f, _, 0xc0]) (bs2 := [0x48, 0x0f, 0xb6, 0xc0]) (by simpa using h1.2)
    have hd1 : decodeBothAt code pc (.base .cmpRaxRcx) 3 := by
      have hs := h1.1; unfold hasBytesAt at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩
    have hd3 : decodeBothAt code (pc + 6) (.base .movzxRaxAl) 4 := by
      have hs := h2.2; unfold hasBytesAt at hs
      simp only [List.length_cons, List.length_nil, Nat.add_assoc] at hs
      simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩
    have f3 := fragSW_single code (pc + 6) 4 (.base .movzxRaxAl) hd3 rfl
      (fun _ h => by cases h) (fun h => by cases h)
    have hd2 : ∃ ins, decodeBothAt code (pc + 3) (.base ins) 3 ∧
        flagClobberingCL ins = false ∧ (∀ d, ins ≠ .jmpRel32 d) ∧
        (∀ d, ins ≠ .jeRel32 d) ∧ (∀ d, ins ≠ .jaeRel32 d) ∧ ins ≠ .ret := by
      have hs := h2.1; unfold hasBytesAt at hs
      first
      | exact ⟨.seteAl, (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩), rfl, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
      | exact ⟨.setneAl, (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩), rfl, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
      | exact ⟨.setbAl, (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩), rfl, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
      | exact ⟨.setbeAl, (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩), rfl, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
      | exact ⟨.setlAl, (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩), rfl, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
      | exact ⟨.setleAl, (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩), rfl, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
    rcases hd2 with ⟨ins, hd2, h1', h2', h3', h4', h5'⟩
    have hseq := fragSW_seq (fragSW_cmp_setcc hd1 hd2 h1' h2' h3' h4' h5') f3
    have hlen10 : pc + 6 + 4 = pc + 10 := by omega
    rw [hlen10] at hseq; exact hseq

private theorem fragSW_loadCore (lw : LoadWidth) {code : List UInt8} {pc : Nat}
    (hb : hasBytesAt code pc (loadCoreBytes lw)) :
    FlagSafeFragSW code pc (pc + (loadCoreBytes lw).length) := by
  cases lw <;> (
    unfold loadCoreBytes hasBytesAt at hb
    exact fragSW_single code pc _ (.base (.loadMem _))
      (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hb]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h))

private theorem fragSW_loadBECore (lw : LoadWidth) {code : List UInt8} {pc : Nat}
    (hb : hasBytesAt code pc (loadBECoreBytes lw)) :
    FlagSafeFragSW code pc (pc + (loadBECoreBytes lw).length) := by
  cases lw with
  | u8 =>
    unfold loadBECoreBytes hasBytesAt at hb
    exact fragSW_single code pc 5 (.base (.loadMem .u8))
      (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hb]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h)
  | u16 =>
    have h := hasBytesAt_split (bs1 := [0x48, 0x0f, 0xb7, 0x04, 0x0f]) (bs2 := [0x86, 0xe0]) hb
    have f1 := fragSW_single code pc 5 (.base (.loadMem .u16))
      (by have hs := h.1; unfold hasBytesAt at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h)
    have f2 := fragSW_single code (pc + 5) 2 .bswap16Ax
      (by have hs := h.2; unfold hasBytesAt at hs; simp only [List.length_cons, List.length_nil] at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h)
    simpa only [loadBECoreBytes, List.length_cons, List.length_nil, Nat.add_assoc] using fragSW_seq f1 f2
  | u32 =>
    have h := hasBytesAt_split (bs1 := [0x8b, 0x04, 0x0f]) (bs2 := [0x0f, 0xc8]) hb
    have f1 := fragSW_single code pc 3 (.base (.loadMem .u32))
      (by have hs := h.1; unfold hasBytesAt at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h)
    have f2 := fragSW_single code (pc + 3) 2 .bswap32Eax
      (by have hs := h.2; unfold hasBytesAt at hs; simp only [List.length_cons, List.length_nil] at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h)
    simpa only [loadBECoreBytes, List.length_cons, List.length_nil, Nat.add_assoc] using fragSW_seq f1 f2
  | u64 =>
    have h := hasBytesAt_split (bs1 := [0x48, 0x8b, 0x04, 0x0f]) (bs2 := [0x48, 0x0f, 0xc8]) hb
    have f1 := fragSW_single code pc 4 (.base (.loadMem .u64))
      (by have hs := h.1; unfold hasBytesAt at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h)
    have f2 := fragSW_single code (pc + 4) 3 .bswap64Rax
      (by have hs := h.2; unfold hasBytesAt at hs; simp only [List.length_cons, List.length_nil] at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h)
    simpa only [loadBECoreBytes, List.length_cons, List.length_nil, Nat.add_assoc] using fragSW_seq f1 f2

private theorem fragSW_storeCore (sw : StoreWidth) {code : List UInt8} {pc : Nat}
    (hb : hasBytesAt code pc (storeCoreBytes sw)) :
    FlagSafeFragSW code pc (pc + (storeCoreBytes sw).length) := by
  cases sw <;> (
    unfold storeCoreBytes hasBytesAt at hb
    exact fragSW_single code pc _ (.storeMem _)
      (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hb]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h))

private theorem fragSW_storeBECore (sw : StoreWidth) {code : List UInt8} {pc : Nat}
    (hb : hasBytesAt code pc (storeBECoreBytes sw)) :
    FlagSafeFragSW code pc (pc + (storeBECoreBytes sw).length) := by
  cases sw with
  | u8 =>
    unfold storeBECoreBytes hasBytesAt at hb
    exact fragSW_single code pc 3 (.storeMem .u8)
      (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hb]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h)
  | u16 =>
    have h := hasBytesAt_split (bs1 := [0x86, 0xe0]) (bs2 := [0x66, 0x89, 0x04, 0x0f]) hb
    have f1 := fragSW_single code pc 2 .bswap16Ax
      (by have hs := h.1; unfold hasBytesAt at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h)
    have f2 := fragSW_single code (pc + 2) 4 (.storeMem .u16)
      (by have hs := h.2; unfold hasBytesAt at hs; simp only [List.length_cons, List.length_nil] at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h)
    simpa only [storeBECoreBytes, List.length_cons, List.length_nil, Nat.add_assoc] using fragSW_seq f1 f2
  | u32 =>
    have h := hasBytesAt_split (bs1 := [0x0f, 0xc8]) (bs2 := [0x89, 0x04, 0x0f]) hb
    have f1 := fragSW_single code pc 2 .bswap32Eax
      (by have hs := h.1; unfold hasBytesAt at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h)
    have f2 := fragSW_single code (pc + 2) 3 (.storeMem .u32)
      (by have hs := h.2; unfold hasBytesAt at hs; simp only [List.length_cons, List.length_nil] at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h)
    simpa only [storeBECoreBytes, List.length_cons, List.length_nil, Nat.add_assoc] using fragSW_seq f1 f2
  | u64 =>
    have h := hasBytesAt_split (bs1 := [0x48, 0x0f, 0xc8]) (bs2 := [0x48, 0x89, 0x04, 0x0f]) hb
    have f1 := fragSW_single code pc 3 .bswap64Rax
      (by have hs := h.1; unfold hasBytesAt at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h)
    have f2 := fragSW_single code (pc + 3) 4 (.storeMem .u64)
      (by have hs := h.2; unfold hasBytesAt at hs; simp only [List.length_cons, List.length_nil] at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩)
      rfl (fun _ h => by cases h) (fun h => by cases h)
    simpa only [storeBECoreBytes, List.length_cons, List.length_nil, Nat.add_assoc] using fragSW_seq f1 f2

private theorem fragSW_validateCallArgs (numSlots : Nat) :
    ∀ (regs : List SlotReg) (args : List Nat) {code cur cur' rest rest' pc pc'},
      CursorMatches code cur rest pc →
      validateCallArgs numSlots regs args cur rest pc = .ok cur' rest' pc' →
      FlagSafeFragSW code pc pc' ∧ CursorMatches code cur' rest' pc'
  | _, [], code, cur, cur', rest, rest', pc, pc', hm, h => by
    simp only [validateCallArgs, ScanResPc.ok.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨fragSW_empty code pc, hm⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, h => by simp [validateCallArgs] at h
  | r :: rs, s :: ss, code, cur, cur', rest, rest', pc, pc', hm, h => by
    unfold validateCallArgs at h
    split at h
    · cases hc : consumeBytesAt (loadSlotBytes r s) cur rest pc with
      | err => simp only [hc] at h; cases h
      | ok c1 r1 pc1 =>
        simp only [hc] at h
        rcases cursor_consumeBytesAt hm hc with ⟨hb, hm1, hpc1, _⟩
        have hlen : (loadSlotBytes r s).length = 8 := by
          cases r <;> simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
        have f1 : FlagSafeFragSW code pc pc1 := by rw [hpc1, hlen]; exact fragSW_loadSlot hb
        rcases fragSW_validateCallArgs numSlots rs ss hm1 h with ⟨f2, hm2⟩
        exact ⟨fragSW_seq f1 f2, hm2⟩
    · cases h

private theorem fragSW_validateStmt (numSlots : Nat) (linkTable : List LinkEntry) :
    ∀ (stmt : StoreWorldStmt) {code cur cur' rest rest' pc pc'},
      CursorMatches code cur rest pc →
      validateStoreWorldStmt numSlots linkTable stmt cur rest pc = .ok cur' rest' pc' →
      FlagSafeFragSW code pc pc' ∧ CursorMatches code cur' rest' pc'
  | .nop, code, cur, cur', rest, rest', pc, pc', hm, hv => by
    simp only [validateStoreWorldStmt, ScanResPc.ok.injEq] at hv
    rcases hv with ⟨rfl, rfl, rfl⟩; exact ⟨fragSW_empty code pc, hm⟩
  | .setConst dst imm, code, cur, cur', rest, rest', pc, pc', hm, hv => by
    unfold validateStoreWorldStmt at hv
    split at hv
    · rcases cursor_consumeBytesAt hm hv with ⟨hb, hm1, hpc1, _⟩
      have h1 := hasBytesAt_split (bs1 := [0x48, 0xb8] ++ u64le imm) (bs2 := storeSlotBytes .rax dst)
        (by simpa [List.append_assoc] using hb)
      have hlen1 : ([0x48, 0xb8] ++ u64le imm).length = 10 := by
        simp only [u64le, List.length_append, List.length_cons, List.length_nil]
      have hlen2 : (storeSlotBytes .rax dst).length = 8 := by
        simp only [storeSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have hd1 : ∃ v, decodeBothAt code pc (.base (.movabsRax v)) 10 := by
        have hs := h1.1; unfold hasBytesAt u64le at hs
        simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs, List.cons_append, List.nil_append]; exact ⟨_, rfl, rfl⟩
      rcases hd1 with ⟨v, hd1⟩
      have f1 := fragSW_single code pc 10 (.base (.movabsRax v)) hd1 rfl (fun _ h => by cases h) (fun h => by cases h)
      have f2 := fragSW_storeSlot (by simpa only [hlen1] using h1.2)
      have htot : pc' = pc + 10 + 8 := by rw [hpc1]; simp only [List.length_append, hlen1, hlen2]
      exact ⟨htot ▸ fragSW_seq f1 f2, hm1⟩
    · cases hv
  | .copy dst src, code, cur, cur', rest, rest', pc, pc', hm, hv => by
    unfold validateStoreWorldStmt at hv
    split at hv
    · rcases cursor_consumeBytesAt hm hv with ⟨hb, hm1, hpc1, _⟩
      have h1 := hasBytesAt_split hb
      have hlenL : (loadSlotBytes .rax src).length = 8 := by
        simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have hlenS : (storeSlotBytes .rax dst).length = 8 := by
        simp only [storeSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have f1 := fragSW_loadSlot h1.1
      have f2 := fragSW_storeSlot (by simpa only [hlenL] using h1.2)
      have htot : pc' = pc + 8 + 8 := by rw [hpc1]; simp only [List.length_append, hlenL, hlenS]
      exact ⟨htot ▸ fragSW_seq f1 f2, hm1⟩
    · cases hv
  | .binOp op dst lhs rhs, code, cur, cur', rest, rest', pc, pc', hm, hv => by
    unfold validateStoreWorldStmt at hv
    split at hv
    · rcases cursor_consumeBytesAt hm hv with ⟨hb, hm1, hpc1, _⟩
      have h1 := hasBytesAt_split (bs1 := loadSlotBytes .rax lhs) (bs2 := _) (by simpa [List.append_assoc] using hb)
      have hlenA : (loadSlotBytes .rax lhs).length = 8 := by
        simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have h2 := hasBytesAt_split (bs1 := loadSlotBytes .rcx rhs) (bs2 := _) (by simpa [hlenA, List.append_assoc] using h1.2)
      have hlenC : (loadSlotBytes .rcx rhs).length = 8 := by
        simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have h3 := hasBytesAt_split (bs1 := binOpCoreBytes op) (bs2 := storeSlotBytes .rax dst)
        (by simpa [hlenC, Nat.add_assoc] using h2.2)
      have hlenS : (storeSlotBytes .rax dst).length = 8 := by
        simp only [storeSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have f1 := fragSW_loadSlot h1.1
      have f2 := fragSW_loadSlot h2.1
      have f3 := fragSW_binOpCore op h3.1
      have f4 := fragSW_storeSlot h3.2
      have htot : pc' = pc + 8 + 8 + (binOpCoreBytes op).length + 8 := by
        rw [hpc1]; simp only [List.length_append, hlenA, hlenC, hlenS]; omega
      exact ⟨htot ▸ fragSW_seq f1 (fragSW_seq f2 (fragSW_seq f3 f4)), hm1⟩
    · cases hv
  | .load _ lw dst base idx, code, cur, cur', rest, rest', pc, pc', hm, hv => by
    unfold validateStoreWorldStmt at hv
    split at hv
    · rcases cursor_consumeBytesAt hm hv with ⟨hb, hm1, hpc1, _⟩
      have h1 := hasBytesAt_split (bs1 := loadSlotBytes .rdi base) (bs2 := _) (by simpa [List.append_assoc] using hb)
      have hlen1 : (loadSlotBytes .rdi base).length = 8 := by
        simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have h2 := hasBytesAt_split (bs1 := loadSlotBytes .rcx idx) (bs2 := _) (by simpa [hlen1, List.append_assoc] using h1.2)
      have hlen2 : (loadSlotBytes .rcx idx).length = 8 := by
        simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have h3 := hasBytesAt_split (bs1 := loadCoreBytes lw) (bs2 := storeSlotBytes .rax dst)
        (by simpa [hlen2, Nat.add_assoc] using h2.2)
      have hlenS : (storeSlotBytes .rax dst).length = 8 := by
        simp only [storeSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have htot : pc' = pc + 8 + 8 + (loadCoreBytes lw).length + 8 := by
        rw [hpc1]; simp only [List.length_append, hlen1, hlen2, hlenS]; omega
      exact ⟨htot ▸ fragSW_seq (fragSW_loadSlot h1.1) (fragSW_seq (fragSW_loadSlot h2.1)
        (fragSW_seq (fragSW_loadCore lw h3.1) (fragSW_storeSlot h3.2))), hm1⟩
    · cases hv
  | .loadBE _ lw dst base idx, code, cur, cur', rest, rest', pc, pc', hm, hv => by
    unfold validateStoreWorldStmt at hv
    split at hv
    · rcases cursor_consumeBytesAt hm hv with ⟨hb, hm1, hpc1, _⟩
      have h1 := hasBytesAt_split (bs1 := loadSlotBytes .rdi base) (bs2 := _) (by simpa [List.append_assoc] using hb)
      have hlen1 : (loadSlotBytes .rdi base).length = 8 := by
        simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have h2 := hasBytesAt_split (bs1 := loadSlotBytes .rcx idx) (bs2 := _) (by simpa [hlen1, List.append_assoc] using h1.2)
      have hlen2 : (loadSlotBytes .rcx idx).length = 8 := by
        simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have h3 := hasBytesAt_split (bs1 := loadBECoreBytes lw) (bs2 := storeSlotBytes .rax dst)
        (by simpa [hlen2, Nat.add_assoc] using h2.2)
      have hlenS : (storeSlotBytes .rax dst).length = 8 := by
        simp only [storeSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have htot : pc' = pc + 8 + 8 + (loadBECoreBytes lw).length + 8 := by
        rw [hpc1]; simp only [List.length_append, hlen1, hlen2, hlenS]; omega
      exact ⟨htot ▸ fragSW_seq (fragSW_loadSlot h1.1) (fragSW_seq (fragSW_loadSlot h2.1)
        (fragSW_seq (fragSW_loadBECore lw h3.1) (fragSW_storeSlot h3.2))), hm1⟩
    · cases hv
  | .store _ sw base idx val, code, cur, cur', rest, rest', pc, pc', hm, hv => by
    unfold validateStoreWorldStmt at hv
    split at hv
    · rcases cursor_consumeBytesAt hm hv with ⟨hb, hm1, hpc1, _⟩
      have h1 := hasBytesAt_split (bs1 := loadSlotBytes .rdi base) (bs2 := _) (by simpa [List.append_assoc] using hb)
      have hlen1 : (loadSlotBytes .rdi base).length = 8 := by
        simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have h2 := hasBytesAt_split (bs1 := loadSlotBytes .rcx idx) (bs2 := _) (by simpa [hlen1, List.append_assoc] using h1.2)
      have hlen2 : (loadSlotBytes .rcx idx).length = 8 := by
        simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have h3 := hasBytesAt_split (bs1 := loadSlotBytes .rax val) (bs2 := storeCoreBytes sw)
        (by simpa [hlen2, Nat.add_assoc] using h2.2)
      have hlen3 : (loadSlotBytes .rax val).length = 8 := by
        simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have htot : pc' = pc + 8 + 8 + 8 + (storeCoreBytes sw).length := by
        rw [hpc1]; simp only [List.length_append, hlen1, hlen2, hlen3]; omega
      exact ⟨htot ▸ fragSW_seq (fragSW_loadSlot h1.1) (fragSW_seq (fragSW_loadSlot h2.1)
        (fragSW_seq (fragSW_loadSlot h3.1) (by simpa only [hlen3] using fragSW_storeCore sw h3.2))), hm1⟩
    · cases hv
  | .storeBE _ sw base idx val, code, cur, cur', rest, rest', pc, pc', hm, hv => by
    unfold validateStoreWorldStmt at hv
    split at hv
    · rcases cursor_consumeBytesAt hm hv with ⟨hb, hm1, hpc1, _⟩
      have h1 := hasBytesAt_split (bs1 := loadSlotBytes .rdi base) (bs2 := _) (by simpa [List.append_assoc] using hb)
      have hlen1 : (loadSlotBytes .rdi base).length = 8 := by
        simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have h2 := hasBytesAt_split (bs1 := loadSlotBytes .rcx idx) (bs2 := _) (by simpa [hlen1, List.append_assoc] using h1.2)
      have hlen2 : (loadSlotBytes .rcx idx).length = 8 := by
        simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have h3 := hasBytesAt_split (bs1 := loadSlotBytes .rax val) (bs2 := storeBECoreBytes sw)
        (by simpa [hlen2, Nat.add_assoc] using h2.2)
      have hlen3 : (loadSlotBytes .rax val).length = 8 := by
        simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
      have htot : pc' = pc + 8 + 8 + 8 + (storeBECoreBytes sw).length := by
        rw [hpc1]; simp only [List.length_append, hlen1, hlen2, hlen3]; omega
      exact ⟨htot ▸ fragSW_seq (fragSW_loadSlot h1.1) (fragSW_seq (fragSW_loadSlot h2.1)
        (fragSW_seq (fragSW_loadSlot h3.1) (by simpa only [hlen3] using fragSW_storeBECore sw h3.2))), hm1⟩
    · cases hv
  | .call dst calleeIdx calleeHash args, code, cur, cur', rest, rest', pc, pc', hm, hv
  | .callSW dst calleeIdx calleeHash args, code, cur, cur', rest, rest', pc, pc', hm, hv => by
    unfold validateStoreWorldStmt at hv
    split at hv
    · cases he : linkTable[calleeIdx]? with
      | none => simp only [he] at hv; cases hv
      | some e =>
        simp only [he] at hv
        split at hv
        · cases hargs : validateCallArgs numSlots callArgRegs args cur rest pc with
          | err => simp only [hargs] at hv; cases hv
          | ok c1 r1 pc1 =>
            simp only [hargs] at hv
            split at hv
            · rcases fragSW_validateCallArgs numSlots callArgRegs args hm hargs with ⟨fArgs, hm1⟩
              rcases cursor_consumeBytesAt hm1 hv with ⟨hb, hm2, hpc2, _⟩
              let disp : Int := (e.targetOff : Int) - ((pc1 + 5 : Nat) : Int)
              have h1 := hasBytesAt_split (bs1 := [0xe8] ++ i32le disp) (bs2 := storeSlotBytes .rax dst)
                (by simpa only [disp, List.append_assoc] using hb)
              have hlen1 : ([0xe8] ++ i32le disp).length = 5 := by
                simp only [i32le, u32le, List.length_append, List.length_cons, List.length_nil]
              have hlen2 : (storeSlotBytes .rax dst).length = 8 := by
                simp only [storeSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
              have hdCall : ∃ d, decodeBothAt code pc1 (.base (.callRel32 d)) 5 := by
                have hs := h1.1; unfold hasBytesAt i32le u32le at hs
                simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs, List.cons_append, List.nil_append]; exact ⟨_, rfl, rfl⟩
              rcases hdCall with ⟨d, hdCall⟩
              have fCall := fragSW_single code pc1 5 (.base (.callRel32 d)) hdCall rfl
                (fun _ h => by cases h) (fun h => by cases h)
              have fSt := fragSW_storeSlot (by simpa only [hlen1] using h1.2)
              have htot : pc' = pc1 + 5 + 8 := by
                rw [hpc2]; simp only [List.length_append, i32le, u32le, hlen2, List.length_cons, List.length_nil]
              exact ⟨htot ▸ fragSW_seq fArgs (fragSW_seq fCall fSt), hm2⟩
            · cases hv
        · cases hv
    · cases hv
  | .ifNz cond thenBody elseBody, code, cur, cur', rest, rest', pc, pc', hm, hv => by
    unfold validateStoreWorldStmt at hv
    split at hv
    · dsimp only at hv
      split at hv
      · rename_i hbounds
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
        split at hv
        · rename_i c1 r1 pc1 hpre
          cases hth : validateStoreWorldStmt numSlots linkTable thenBody c1 r1 pc1 with
          | err => simp only [hth] at hv; cases hv
          | ok c2 r2 pc2 =>
            simp only [hth] at hv
            split at hv
            · rename_i hpc2Eq
              simp only [beq_iff_eq] at hpc2Eq
              split at hv
              · rename_i c3 r3 pc3 hjmp
                cases hel : validateStoreWorldStmt numSlots linkTable elseBody c3 r3 pc3 with
                | err => simp only [hel] at hv; cases hv
                | ok c4 r4 pc4 =>
                  simp only [hel] at hv
                  split at hv
                  · rename_i hpc4Eq
                    simp only [beq_iff_eq] at hpc4Eq
                    simp only [ScanResPc.ok.injEq] at hv
                    rcases hv with ⟨rfl, rfl, rfl⟩
                    rcases cursor_consumeBytesAt hm hpre with ⟨hbPre, hm1, hpc1, _⟩
                    have hpre1 := hasBytesAt_split (bs1 := loadSlotBytes .rax cond)
                      (bs2 := [0x48, 0x85, 0xc0] ++ ([0x0f, 0x84] ++ i32le (swStmtByteLen thenBody + 5 : Nat)))
                      (by simpa [List.append_assoc] using hbPre)
                    have hlenLd : (loadSlotBytes .rax cond).length = 8 := by
                      simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
                    have hpre2 := hasBytesAt_split (bs1 := [0x48, 0x85, 0xc0])
                      (bs2 := [0x0f, 0x84] ++ i32le (swStmtByteLen thenBody + 5 : Nat))
                      (by simpa [hlenLd] using hpre1.2)
                    have hpc1Eq : pc1 = pc + 8 + 3 + 6 := by
                      rw [hpc1]; simp only [loadSlotBytes, i32le, u32le, List.length_append, List.length_cons, List.length_nil]
                    have hdTest : decodeBothAt code (pc + 8) (.base .testRaxRax) 3 := by
                      have hs := hpre2.1; unfold hasBytesAt at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩
                    have hdJe : ∃ d : BitVec 32, decodeBothAt code (pc + 8 + 3) (.base (.jeRel32 d)) 6 ∧
                        d.toInt = ((swStmtByteLen thenBody + 5 : Nat) : Int) := by
                      have hs := hpre2.2; unfold hasBytesAt at hs
                      simp only [List.length_cons, List.length_nil] at hs
                      unfold i32le u32le at hs
                      refine ⟨_, (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs, List.cons_append, List.nil_append]; exact ⟨rfl, rfl⟩), ?_⟩
                      have hti := leBytesToU32_i32le_toInt ((swStmtByteLen thenBody + 5 : Nat) : Int) (by omega) (by omega)
                      simpa [i32le, u32le] using hti
                    rcases hdJe with ⟨dJe, hdJe, hdJeInt⟩
                    rcases fragSW_validateStmt numSlots linkTable thenBody hm1 hth with ⟨⟨ST, LT, fThen⟩, hm2⟩
                    rcases cursor_consumeBytesAt hm2 hjmp with ⟨hbJmp, hm3, hpc3, _⟩
                    have hpc3Eq : pc3 = pc2 + 5 := by
                      rw [hpc3]; simp only [i32le, u32le, List.length_append, List.length_cons, List.length_nil]
                    have hdJmp : ∃ d : BitVec 32, decodeBothAt code pc2 (.base (.jmpRel32 d)) 5 ∧
                        d.toInt = ((swStmtByteLen elseBody : Nat) : Int) := by
                      unfold hasBytesAt i32le u32le at hbJmp
                      refine ⟨_, (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hbJmp, List.cons_append, List.nil_append]; exact ⟨rfl, rfl⟩), ?_⟩
                      have hti := leBytesToU32_i32le_toInt ((swStmtByteLen elseBody : Nat) : Int) (by omega) (by omega)
                      simpa [i32le, u32le] using hti
                    rcases hdJmp with ⟨dJmp, hdJmp, hdJmpInt⟩
                    rcases fragSW_validateStmt numSlots linkTable elseBody hm3 hel with ⟨⟨SE, LE, fElse⟩, hm4⟩
                    have fLd := fragSW_loadSlot hpre1.1
                    have fBr : FlagSafeFragSW code (pc + 8) pc4 := by
                      refine ⟨fun p => p = pc + 8 ∨ (ST p ∧ p ≠ pc2) ∨ p = pc2 ∨ SE p,
                              fun p => p = pc + 8 + 3 ∨ LT p ∨ LE p, {
                        entry_safe := Or.inl (Or.inl rfl)
                        safe_step := ?_
                        live_step := ?_
                      }⟩
                      · intro p hp hne
                        have liftT : ∀ q, ST q ∨ q = pc2 →
                            (q = pc + 8 ∨ (ST q ∧ q ≠ pc2) ∨ q = pc2 ∨ SE q) ∨ q = pc4 := by
                          intro q hq
                          by_cases hq2 : q = pc2
                          · exact Or.inl (Or.inr (Or.inr (Or.inl hq2)))
                          · rcases hq with hS | he
                            · exact Or.inl (Or.inr (Or.inl ⟨hS, hq2⟩))
                            · exact False.elim (hq2 he)
                        rcases hp with rfl | ⟨hT, hne2⟩ | rfl | hE
                        · refine ⟨.base .testRaxRax, 3, hdTest, rfl, ?_⟩
                          simp only [flagDefiningSW, flagDefiningCL, ↓reduceIte]
                          exact Or.inl (Or.inl trivial)
                        · rcases fThen.safe_step p hT hne2 with ⟨ins, len, hd, hnc, hn⟩
                          refine ⟨ins, len, hd, hnc, ?_⟩
                          cases hdef : flagDefiningSW ins with
                          | true =>
                            simp only [hdef, ↓reduceIte] at hn ⊢
                            rcases hn with hL | hS | he
                            · exact Or.inl (Or.inr (Or.inl hL))
                            · exact Or.inr (liftT (p + len) (Or.inl hS))
                            · exact Or.inr (liftT (p + len) (Or.inr he))
                          | false =>
                            simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
                            cases ins with
                            | base b =>
                              cases b with
                              | ret => trivial
                              | jmpRel32 d => intro tgt ht; exact liftT tgt (hn tgt ht)
                              | _ => exact liftT (p + len) hn
                            | _ => exact liftT (p + len) hn
                        · refine ⟨.base (.jmpRel32 dJmp), 5, hdJmp, rfl, ?_⟩
                          simp only [flagDefiningSW, flagDefiningCL, Bool.false_eq_true, ↓reduceIte]
                          intro tgt ht
                          have : tgt = pc4 := by omega
                          exact Or.inr this
                        · rcases fElse.safe_step p hE hne with ⟨ins, len, hd, hnc, hn⟩
                          refine ⟨ins, len, hd, hnc, ?_⟩
                          cases hdef : flagDefiningSW ins with
                          | true =>
                            simp only [hdef, ↓reduceIte] at hn ⊢
                            rcases hn with hL | hS | he
                            · exact Or.inl (Or.inr (Or.inr hL))
                            · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hS))))
                            · exact Or.inr (Or.inr he)
                          | false =>
                            simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
                            cases ins with
                            | base b =>
                              cases b with
                              | ret => trivial
                              | jmpRel32 d =>
                                intro tgt ht; rcases hn tgt ht with hS | he
                                · exact Or.inl (Or.inr (Or.inr (Or.inr hS)))
                                · exact Or.inr he
                              | _ =>
                                rcases hn with hS | he
                                · exact Or.inl (Or.inr (Or.inr (Or.inr hS)))
                                · exact Or.inr he
                            | _ =>
                              rcases hn with hS | he
                              · exact Or.inl (Or.inr (Or.inr (Or.inr hS)))
                              · exact Or.inr he
                      · intro p hp
                        have liftLT : ∀ q, LT q ∨ ST q ∨ q = pc2 →
                            (q = pc + 8 + 3 ∨ LT q ∨ LE q) ∨
                            (q = pc + 8 ∨ (ST q ∧ q ≠ pc2) ∨ q = pc2 ∨ SE q) ∨ q = pc4 := by
                          intro q hq
                          rcases hq with hL | hS | he
                          · exact Or.inl (Or.inr (Or.inl hL))
                          · by_cases hq2 : q = pc2
                            · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hq2))))
                            · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hS, hq2⟩)))
                          · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl he))))
                        have liftLE : ∀ q, LE q ∨ SE q ∨ q = pc4 →
                            (q = pc + 8 + 3 ∨ LT q ∨ LE q) ∨
                            (q = pc + 8 ∨ (ST q ∧ q ≠ pc2) ∨ q = pc2 ∨ SE q) ∨ q = pc4 := by
                          intro q hq
                          rcases hq with hL | hS | he
                          · exact Or.inl (Or.inr (Or.inr hL))
                          · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hS))))
                          · exact Or.inr (Or.inr he)
                        rcases hp with rfl | hT | hE
                        · refine ⟨.base (.jeRel32 dJe), 6, hdJe, rfl, ?_, ?_⟩
                          · rw [← hpc1Eq]; exact liftLT pc1 (Or.inr fThen.entry_safe)
                          · intro tgt ht
                            have htEq : tgt = pc3 := by omega
                            subst htEq
                            rcases fElse.entry_safe with hS | he
                            · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hS))))
                            · exact Or.inr (Or.inr he)
                        · rcases fThen.live_step p hT with ⟨ins, len, hd, hncl, hn⟩
                          refine ⟨ins, len, hd, hncl, ?_⟩
                          cases ins with
                          | base b =>
                            cases b with
                            | ret => trivial
                            | jmpRel32 d => intro tgt ht; exact liftLT tgt (hn tgt ht)
                            | jeRel32 d | jaeRel32 d => exact ⟨liftLT (p + 6) hn.1, fun tgt ht => liftLT tgt (hn.2 tgt ht)⟩
                            | _ => exact liftLT (p + len) hn
                          | _ => exact liftLT (p + len) hn
                        · rcases fElse.live_step p hE with ⟨ins, len, hd, hncl, hn⟩
                          refine ⟨ins, len, hd, hncl, ?_⟩
                          cases ins with
                          | base b =>
                            cases b with
                            | ret => trivial
                            | jmpRel32 d => intro tgt ht; exact liftLE tgt (hn tgt ht)
                            | jeRel32 d | jaeRel32 d => exact ⟨liftLE (p + 6) hn.1, fun tgt ht => liftLE tgt (hn.2 tgt ht)⟩
                            | _ => exact liftLE (p + len) hn
                          | _ => exact liftLE (p + len) hn
                    exact ⟨fragSW_seq fLd fBr, hm4⟩
                  · cases hv
              · cases hv
            · cases hv
        · cases hv
      · cases hv
    · cases hv
  | .forLoop countSlot iterSlot body, code, cur, cur', rest, rest', pc, pc', hm, hv => by
    unfold validateStoreWorldStmt at hv
    split at hv
    · dsimp only at hv
      split at hv
      · rename_i hbd
        split at hv
        · rename_i c1 r1 pc1 hhdr
          cases hbody : validateStoreWorldStmt numSlots linkTable body c1 r1 pc1 with
          | err => simp only [hbody] at hv; cases hv
          | ok c2 r2 pc2 =>
            simp only [hbody] at hv
            split at hv
            · rename_i hpc2Eq
              simp only [beq_iff_eq] at hpc2Eq
              rcases cursor_consumeBytesAt hm hhdr with ⟨hbHdr, hm1, hpc1, _⟩
              rcases fragSW_validateStmt numSlots linkTable body hm1 hbody with ⟨fBody, hm2⟩
              rcases cursor_consumeBytesAt hm2 hv with ⟨hbLatch, hm3, hpc3, _⟩
              have hlenLdI : (loadSlotBytes .rax iterSlot).length = 8 := by
                simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
              have hlenLdC : (loadSlotBytes .rcx countSlot).length = 8 := by
                simp only [loadSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
              have hlenStI : (storeSlotBytes .rax iterSlot).length = 8 := by
                simp only [storeSlotBytes, u32le, List.length_append, List.length_cons, List.length_nil]
              have hh1 := hasBytesAt_split (bs1 := [0x31, 0xc0]) (bs2 := _) (by simpa [List.append_assoc] using hbHdr)
              have hh2 := hasBytesAt_split (bs1 := storeSlotBytes .rax iterSlot) (bs2 := _)
                (by simpa [List.append_assoc] using hh1.2)
              have hh3 := hasBytesAt_split (bs1 := loadSlotBytes .rax iterSlot) (bs2 := _)
                (by simpa [hlenStI, List.append_assoc] using hh2.2)
              have hh4 := hasBytesAt_split (bs1 := loadSlotBytes .rcx countSlot) (bs2 := _)
                (by simpa [hlenLdI, List.append_assoc] using hh3.2)
              have hh5 := hasBytesAt_split (bs1 := [0x48, 0x39, 0xc8])
                (bs2 := [0x0f, 0x83] ++ i32le (swStmtByteLen body + 24 : Nat))
                (by simpa [hlenLdC, List.append_assoc] using hh4.2)
              have hl1 := hasBytesAt_split (bs1 := loadSlotBytes .rax iterSlot) (bs2 := _)
                (by simpa [List.append_assoc] using hbLatch)
              have hl2 := hasBytesAt_split (bs1 := [0x48, 0xff, 0xc0]) (bs2 := _)
                (by simpa [hlenLdI, List.append_assoc] using hl1.2)
              have hl3 := hasBytesAt_split (bs1 := storeSlotBytes .rax iterSlot)
                (bs2 := [0xe9] ++ i32le (-((swStmtByteLen body + 49 : Nat) : Int)))
                (by simpa [List.append_assoc] using hl2.2)
              have hpc1Eq : pc1 = pc + 2 + 8 + 8 + 8 + 3 + 6 := by
                rw [hpc1]; simp only [loadSlotBytes, storeSlotBytes, i32le, u32le, List.length_append, List.length_cons, List.length_nil]
              have hpc3Eq : pc' = pc2 + 8 + 3 + 8 + 5 := by
                rw [hpc3]; simp only [loadSlotBytes, storeSlotBytes, i32le, u32le, List.length_append, List.length_cons, List.length_nil]
              have hdXor : decodeBothAt code pc (.base .xorEaxEax) 2 := by
                have hs := hh1.1; unfold hasBytesAt at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩
              have hdCmp : decodeBothAt code (pc + 2 + 8 + 8 + 8) (.base .cmpRaxRcx) 3 := by
                have hs := hh5.1; unfold hasBytesAt at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩
              have hdJae : ∃ d : BitVec 32, decodeBothAt code (pc + 2 + 8 + 8 + 8 + 3) (.base (.jaeRel32 d)) 6 ∧
                  d.toInt = ((swStmtByteLen body + 24 : Nat) : Int) := by
                have hs := hh5.2; unfold hasBytesAt at hs
                simp only [List.length_cons, List.length_nil] at hs
                unfold i32le u32le at hs
                refine ⟨_, (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs, List.cons_append, List.nil_append]; exact ⟨rfl, rfl⟩), ?_⟩
                have hti := leBytesToU32_i32le_toInt ((swStmtByteLen body + 24 : Nat) : Int) (by omega) (by omega)
                simpa [i32le, u32le] using hti
              rcases hdJae with ⟨dJae, hdJae, hdJaeInt⟩
              have hdInc : decodeBothAt code (pc2 + 8) (.base .incRax) 3 := by
                have hs := hl2.1; unfold hasBytesAt at hs; simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs]; exact ⟨rfl, rfl⟩
              have hdJmp : ∃ d : BitVec 32, decodeBothAt code (pc2 + 8 + 3 + 8) (.base (.jmpRel32 d)) 5 ∧
                  d.toInt = -((swStmtByteLen body + 49 : Nat) : Int) := by
                have hs := hl3.2; unfold hasBytesAt at hs
                simp only [hlenStI] at hs
                unfold i32le u32le at hs
                refine ⟨_, (by simp only [decodeBothAt, decodeStoreWorldAt, decodeCallLinkAt, hs, List.cons_append, List.nil_append]; exact ⟨rfl, rfl⟩), ?_⟩
                have hti := leBytesToU32_i32le_toInt (-((swStmtByteLen body + 49 : Nat) : Int)) (by omega) (by omega)
                simpa [i32le, u32le] using hti
              rcases hdJmp with ⟨dJmp, hdJmp, hdJmpInt⟩
              have fInit : FlagSafeFragSW code pc (pc + 2 + 8) :=
                fragSW_seq (fragSW_single code pc 2 (.base .xorEaxEax) hdXor rfl (fun _ h => by cases h) (fun h => by cases h))
                  (fragSW_storeSlot hh2.1)
              rcases fragSW_seq (fragSW_loadSlot hh3.1) (fragSW_loadSlot hh4.1) with ⟨SH, LH, fHdr⟩
              have fInc : FlagSafeFragSW code pc2 (pc2 + 8 + 3 + 8) :=
                fragSW_seq (fragSW_loadSlot hl1.1)
                  (fragSW_seq (fragSW_single code (pc2 + 8) 3 (.base .incRax) hdInc rfl (fun _ h => by cases h) (fun h => by cases h))
                    (fragSW_storeSlot (by simpa only [List.length_cons, List.length_nil] using hl3.1)))
              rcases fragSW_seq fBody fInc with ⟨SBI, LBI, fBodyInc⟩
              let pcHead := pc + 2 + 8
              let pcCmp := pc + 2 + 8 + 8 + 8
              let pcJae := pc + 2 + 8 + 8 + 8 + 3
              let pcJmp := pc2 + 8 + 3 + 8
              have fLoop : FlagSafeFragSW code pcHead pc' := by
                refine ⟨fun p => (SH p ∧ p ≠ pcCmp) ∨ p = pcCmp ∨ (SBI p ∧ p ≠ pcJmp) ∨ p = pcJmp,
                        fun p => LH p ∨ p = pcJae ∨ LBI p, {
                  entry_safe := ?_
                  safe_step := ?_
                  live_step := ?_
                }⟩
                · rcases fHdr.entry_safe with hH | he
                  · by_cases h : pcHead = pcCmp
                    · exact Or.inl (Or.inr (Or.inl h))
                    · exact Or.inl (Or.inl ⟨hH, h⟩)
                  · exact Or.inl (Or.inr (Or.inl he))
                · intro p hp _
                  have liftHdr : ∀ q, SH q ∨ q = pcCmp →
                      ((SH q ∧ q ≠ pcCmp) ∨ q = pcCmp ∨ (SBI q ∧ q ≠ pcJmp) ∨ q = pcJmp) ∨ q = pc' := by
                    intro q hq
                    by_cases hqc : q = pcCmp
                    · exact Or.inl (Or.inr (Or.inl hqc))
                    · rcases hq with hS | he
                      · exact Or.inl (Or.inl ⟨hS, hqc⟩)
                      · exact False.elim (hqc he)
                  have liftBI : ∀ q, SBI q ∨ q = pcJmp →
                      ((SH q ∧ q ≠ pcCmp) ∨ q = pcCmp ∨ (SBI q ∧ q ≠ pcJmp) ∨ q = pcJmp) ∨ q = pc' := by
                    intro q hq
                    by_cases hqj : q = pcJmp
                    · exact Or.inl (Or.inr (Or.inr (Or.inr hqj)))
                    · rcases hq with hS | he
                      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hS, hqj⟩)))
                      · exact False.elim (hqj he)
                  rcases hp with ⟨hH, hnec⟩ | rfl | ⟨hBI, hnej⟩ | rfl
                  · rcases fHdr.safe_step p hH hnec with ⟨ins, len, hd, hnc, hn⟩
                    refine ⟨ins, len, hd, hnc, ?_⟩
                    cases hdef : flagDefiningSW ins with
                    | true =>
                      simp only [hdef, ↓reduceIte] at hn ⊢
                      rcases hn with hL | hS | he
                      · exact Or.inl (Or.inl hL)
                      · exact Or.inr (liftHdr (p + len) (Or.inl hS))
                      · exact Or.inr (liftHdr (p + len) (Or.inr he))
                    | false =>
                      simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
                      cases ins with
                      | base b =>
                        cases b with
                        | ret => trivial
                        | jmpRel32 d => intro tgt ht; exact liftHdr tgt (hn tgt ht)
                        | _ => exact liftHdr (p + len) hn
                      | _ => exact liftHdr (p + len) hn
                  · refine ⟨.base .cmpRaxRcx, 3, hdCmp, rfl, ?_⟩
                    simp only [flagDefiningSW, flagDefiningCL, ↓reduceIte]
                    exact Or.inl (Or.inr (Or.inl rfl))
                  · rcases fBodyInc.safe_step p hBI hnej with ⟨ins, len, hd, hnc, hn⟩
                    refine ⟨ins, len, hd, hnc, ?_⟩
                    cases hdef : flagDefiningSW ins with
                    | true =>
                      simp only [hdef, ↓reduceIte] at hn ⊢
                      rcases hn with hL | hS | he
                      · exact Or.inl (Or.inr (Or.inr hL))
                      · exact Or.inr (liftBI (p + len) (Or.inl hS))
                      · exact Or.inr (liftBI (p + len) (Or.inr he))
                    | false =>
                      simp only [hdef, Bool.false_eq_true, ↓reduceIte] at hn ⊢
                      cases ins with
                      | base b =>
                        cases b with
                        | ret => trivial
                        | jmpRel32 d => intro tgt ht; exact liftBI tgt (hn tgt ht)
                        | _ => exact liftBI (p + len) hn
                      | _ => exact liftBI (p + len) hn
                  · refine ⟨.base (.jmpRel32 dJmp), 5, hdJmp, rfl, ?_⟩
                    simp only [flagDefiningSW, flagDefiningCL, Bool.false_eq_true, ↓reduceIte]
                    intro tgt ht
                    have : tgt = pcHead := by omega
                    subst this; exact liftHdr pcHead fHdr.entry_safe
                · intro p hp
                  have liftLH : ∀ q, LH q ∨ SH q ∨ q = pcCmp →
                      (LH q ∨ q = pcJae ∨ LBI q) ∨
                      ((SH q ∧ q ≠ pcCmp) ∨ q = pcCmp ∨ (SBI q ∧ q ≠ pcJmp) ∨ q = pcJmp) ∨ q = pc' := by
                    intro q hq
                    rcases hq with hL | hS | he
                    · exact Or.inl (Or.inl hL)
                    · by_cases hqc : q = pcCmp
                      · exact Or.inr (Or.inl (Or.inr (Or.inl hqc)))
                      · exact Or.inr (Or.inl (Or.inl ⟨hS, hqc⟩))
                    · exact Or.inr (Or.inl (Or.inr (Or.inl he)))
                  have liftLBI : ∀ q, LBI q ∨ SBI q ∨ q = pcJmp →
                      (LH q ∨ q = pcJae ∨ LBI q) ∨
                      ((SH q ∧ q ≠ pcCmp) ∨ q = pcCmp ∨ (SBI q ∧ q ≠ pcJmp) ∨ q = pcJmp) ∨ q = pc' := by
                    intro q hq
                    rcases hq with hL | hS | he
                    · exact Or.inl (Or.inr (Or.inr hL))
                    · by_cases hqj : q = pcJmp
                      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hqj))))
                      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hS, hqj⟩))))
                    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr he))))
                  rcases hp with hH | rfl | hBI
                  · rcases fHdr.live_step p hH with ⟨ins, len, hd, hncl, hn⟩
                    refine ⟨ins, len, hd, hncl, ?_⟩
                    cases ins with
                    | base b =>
                      cases b with
                      | ret => trivial
                      | jmpRel32 d => intro tgt ht; exact liftLH tgt (hn tgt ht)
                      | jeRel32 d | jaeRel32 d => exact ⟨liftLH (p + 6) hn.1, fun tgt ht => liftLH tgt (hn.2 tgt ht)⟩
                      | _ => exact liftLH (p + len) hn
                    | _ => exact liftLH (p + len) hn
                  · refine ⟨.base (.jaeRel32 dJae), 6, hdJae, rfl, ?_, ?_⟩
                    · rw [← hpc1Eq]; exact liftLBI pc1 (Or.inr fBodyInc.entry_safe)
                    · intro tgt ht
                      have : tgt = pc' := by omega
                      exact Or.inr (Or.inr this)
                  · rcases fBodyInc.live_step p hBI with ⟨ins, len, hd, hncl, hn⟩
                    refine ⟨ins, len, hd, hncl, ?_⟩
                    cases ins with
                    | base b =>
                      cases b with
                      | ret => trivial
                      | jmpRel32 d => intro tgt ht; exact liftLBI tgt (hn tgt ht)
                      | jeRel32 d | jaeRel32 d => exact ⟨liftLBI (p + 6) hn.1, fun tgt ht => liftLBI tgt (hn.2 tgt ht)⟩
                      | _ => exact liftLBI (p + len) hn
                    | _ => exact liftLBI (p + len) hn
              exact ⟨fragSW_seq fInit fLoop, hm3⟩
            · cases hv
        · cases hv
      · cases hv
    · cases hv
  | .pair s1 s2, code, cur, cur', rest, rest', pc, pc', hm, hv => by
    unfold validateStoreWorldStmt at hv
    cases h1 : validateStoreWorldStmt numSlots linkTable s1 cur rest pc with
    | err => simp only [h1] at hv; cases hv
    | ok c1 r1 pc1 =>
      simp only [h1] at hv
      rcases fragSW_validateStmt numSlots linkTable s1 hm h1 with ⟨f1, hm1⟩
      rcases fragSW_validateStmt numSlots linkTable s2 hm1 hv with ⟨f2, hm2⟩
      exact ⟨fragSW_seq f1 f2, hm2⟩

private theorem validateSWCallerPrefix_flagSafeCfg {prog : StoreWorldProg} {linkTable : List LinkEntry}
    {codeChunks : List (List UInt8)} {c3 r3 pc3}
    (hpref : validateStoreWorldCallerPrefix prog linkTable codeChunks = .ok c3 r3 pc3) :
    ∃ SafePC LivePC, SafePC 0 ∧ FlagSafeCfgSW codeChunks.flatten SafePC LivePC := by
  unfold validateStoreWorldCallerPrefix at hpref
  split at hpref
  · cases hpro : consumeBytesAt (prologueBytes prog.frameBytes) [] codeChunks 0 with
    | err => simp only [hpro] at hpref; cases hpref
    | ok c1 r1 pc1 =>
      simp only [hpro] at hpref
      cases hbody : validateStoreWorldStmt prog.numSlots linkTable prog.body c1 r1 pc1 with
      | err => simp only [hbody] at hpref; cases hpref
      | ok c2 r2 pc2 =>
        simp only [hbody] at hpref
        have hm0 : CursorMatches codeChunks.flatten [] codeChunks 0 :=
          ⟨by simp only [List.drop_zero, List.nil_append], Nat.zero_le _⟩
        rcases cursor_consumeBytesAt hm0 hpro with ⟨hbPro, hm1, hpc1, _⟩
        have fPro : FlagSafeFragSW codeChunks.flatten 0 pc1 := by
          rw [hpc1, Nat.zero_add]; exact fragSW_prologue hbPro
        rcases fragSW_validateStmt prog.numSlots linkTable prog.body hm1 hbody with ⟨fBody, hm2⟩
        rcases cursor_consumeBytesAt hm2 hpref with ⟨hbEpi, _, _, _⟩
        rcases fragSW_epilogue hbEpi with ⟨SE, LE, hE0, hcfgE⟩
        exact fragSW_close (fragSW_seq fPro fBody) hE0 hcfgE
  · cases hpref

theorem validateStoreWorldProg_flagSafeCfg (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (codeChunks : List (List UInt8))
    (hval : validateStoreWorldProg prog linkTable codeChunks = true) :
    ∃ SafePC LivePC, SafePC 0 ∧ FlagSafeCfgSW codeChunks.flatten SafePC LivePC := by
  unfold validateStoreWorldProg at hval
  split at hval
  · rename_i hmeta
    cases hpro : consumeBytesAt (prologueBytes prog.frameBytes) [] codeChunks 0 with
    | err => simp only [hpro] at hval; exact Bool.noConfusion hval
    | ok c1 r1 pc1 =>
      simp only [hpro] at hval
      cases hbody : validateStoreWorldStmt prog.numSlots linkTable prog.body c1 r1 pc1 with
      | err => simp only [hbody] at hval; exact Bool.noConfusion hval
      | ok c2 r2 pc2 =>
        simp only [hbody] at hval
        cases hepi : consumeBytesAt (epilogueBytes prog.retSlot prog.frameBytes) c2 r2 pc2 with
        | err => simp only [hepi] at hval; exact Bool.noConfusion hval
        | ok c3 r3 pc3 =>
          have hpref : validateStoreWorldCallerPrefix prog linkTable codeChunks = .ok c3 r3 pc3 := by
            unfold validateStoreWorldCallerPrefix; simp only [hmeta, ↓reduceIte, hpro, hbody, hepi]
          exact validateSWCallerPrefix_flagSafeCfg hpref
  · exact Bool.noConfusion hval

theorem validateStoreWorldLinked_flagSafeCfg (prog : StoreWorldProg) (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (hval : validateStoreWorldLinked prog callees callerChunks linkedImageChunks = true) :
    ∃ SafePC LivePC, SafePC 0 ∧ FlagSafeCfgSW linkedImageChunks.flatten SafePC LivePC := by
  unfold validateStoreWorldLinked at hval; dsimp only at hval
  split at hval
  · cases hpref : validateStoreWorldCallerPrefix prog (callees.map LinkedCallee.toLinkEntry) linkedImageChunks with
    | err => simp only [hpref] at hval; exact Bool.noConfusion hval
    | ok c3 r3 pc3 => exact validateSWCallerPrefix_flagSafeCfg hpref
  · exact Bool.noConfusion hval

/-- **Main Soundness Theorem 3 (`validateStoreWorldProg_strict_flags_equiv`)**:
Exact IFF equivalence between `ExecStoreWorld` and strict flag-clearing `ExecStoreWorldStrictFlags`
for EVERY binary accepted by `validateStoreWorldProg`. -/
theorem validateStoreWorldProg_strict_flags_equiv (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (codeChunks : List (List UInt8))
    (hval : validateStoreWorldProg prog linkTable codeChunks = true)
    (linkEnv : LinkEnv) (havoc : Nat → CallerSavedHavoc)
    (n : Nat) (s0 s1 : CallLinkState) (hpc0 : s0.pc = 0) :
    ExecStoreWorld codeChunks.flatten linkEnv havoc n s0 s1 ↔
    ∃ flOpt1, ExecStoreWorldStrictFlags codeChunks.flatten linkEnv havoc n ⟨s0, none⟩ ⟨s1, flOpt1⟩ := by
  constructor
  · intro hex
    rcases validateStoreWorldProg_flagSafeCfg prog linkTable codeChunks hval with ⟨S, L, h0, hcfg⟩
    exact execStoreWorld_to_strictFlags_of_cfg hcfg none (Or.inr (hpc0 ▸ h0)) hex
  · rintro ⟨_, hexS⟩
    exact execStoreWorldStrictFlags_to_exec hexS

/-- **Main Soundness Theorem 4 (`validateStoreWorldLinked_strict_flags_equiv`)**:
Exact IFF equivalence between `ExecStoreWorldLinked` and strict flag-clearing
`ExecStoreWorldLinkedStrictFlags` for EVERY linked binary accepted by `validateStoreWorldLinked`. -/
theorem validateStoreWorldLinked_strict_flags_equiv (prog : StoreWorldProg) (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (hval : validateStoreWorldLinked prog callees callerChunks linkedImageChunks = true)
    (hcallees : ∀ lc ∈ callees, LinkedCalleeEntryFlagsInvariant lc)
    (havoc : Nat → CallerSavedHavoc)
    (n : Nat) (s0 s1 : CallLinkState) (hpc0 : s0.pc = 0) :
    ExecStoreWorldLinked linkedImageChunks.flatten callees havoc n s0 s1 ↔
    ∃ flOpt1, ExecStoreWorldLinkedStrictFlags linkedImageChunks.flatten callees havoc n ⟨s0, none⟩ ⟨s1, flOpt1⟩ := by
  constructor
  · intro hex
    rcases validateStoreWorldLinked_flagSafeCfg prog callees callerChunks linkedImageChunks hval with ⟨S, L, h0, hcfg⟩
    exact execStoreWorldLinked_to_strictFlags_of_cfg hcfg hcallees none (Or.inr (hpc0 ▸ h0)) hex
  · rintro ⟨_, hexS⟩
    exact execStoreWorldLinkedStrictFlags_to_exec hcallees hexS

/-! ### `X86_64CallLinkSem` (`validateScalarCallProg` & `validateLinkedBinary`) via Embedding into `StoreWorld`! -/

/-- Direct syntactic embedding of `ScalarCallStmt` into `StoreWorldStmt` preserving exact byte
layout (`swStmtByteLen (embedStmt s) = stmtByteLen s`) and validator behavior! -/
private def embedCallStmt : ScalarCallStmt → StoreWorldStmt
  | .nop => .nop
  | .setConst dst imm => .setConst dst imm
  | .copy dst src => .copy dst src
  | .binOp op dst lhs rhs => .binOp op dst lhs rhs
  | .load w dst base idx => .load .ram w dst base idx
  | .call dst idx hash args => .call dst idx hash args
  | .ifNz cond t e => .ifNz cond (embedCallStmt t) (embedCallStmt e)
  | .forLoop c i b => .forLoop c i (embedCallStmt b)
  | .pair s1 s2 => .pair (embedCallStmt s1) (embedCallStmt s2)

private def embedCallProg (prog : ScalarCallProg) : StoreWorldProg where
  numSlots := prog.numSlots
  retSlot := prog.retSlot
  frameBytes := prog.frameBytes
  body := embedCallStmt prog.body

private theorem swStmtByteLen_embed (s : ScalarCallStmt) :
    swStmtByteLen (embedCallStmt s) = stmtByteLen s := by
  induction s with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ | call _ _ _ _ => rfl
  | ifNz _ _ _ iht ihe => simp only [embedCallStmt, swStmtByteLen, stmtByteLen, iht, ihe]
  | forLoop _ _ _ ihb => simp only [embedCallStmt, swStmtByteLen, stmtByteLen, ihb]
  | pair _ _ ih1 ih2 => simp only [embedCallStmt, swStmtByteLen, stmtByteLen, ih1, ih2]

private theorem swSlotNotWritten_embed (slot : Nat) (s : ScalarCallStmt) :
    X86_64StoreWorldSem.swSlotNotWritten slot (embedCallStmt s) =
    X86_64CallLinkSem.slotNotWritten slot s := by
  induction s with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ | call _ _ _ _ => rfl
  | ifNz _ _ _ iht ihe =>
    simp only [embedCallStmt, X86_64StoreWorldSem.swSlotNotWritten, X86_64CallLinkSem.slotNotWritten, iht, ihe]
  | forLoop _ _ _ ihb =>
    simp only [embedCallStmt, X86_64StoreWorldSem.swSlotNotWritten, X86_64CallLinkSem.slotNotWritten, ihb]
  | pair _ _ ih1 ih2 =>
    simp only [embedCallStmt, X86_64StoreWorldSem.swSlotNotWritten, X86_64CallLinkSem.slotNotWritten, ih1, ih2]

private theorem validateStoreWorldStmt_embed (numSlots : Nat) (linkTable : List LinkEntry) :
    ∀ (s : ScalarCallStmt) cur rest pc,
      validateStoreWorldStmt numSlots linkTable (embedCallStmt s) cur rest pc =
      validateStmt numSlots linkTable s cur rest pc := by
  intro s
  induction s with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ | call _ _ _ _ =>
    intro cur rest pc; rfl
  | ifNz cond t e iht ihe =>
    intro cur rest pc
    simp only [embedCallStmt, validateStoreWorldStmt, validateStmt, swStmtByteLen_embed]
    split
    · split
      · cases consumeBytesAt _ cur rest pc with
        | err => rfl
        | ok c1 r1 pc1 =>
          dsimp only; rw [iht]
          cases validateStmt numSlots linkTable t c1 r1 pc1 with
          | err => rfl
          | ok c2 r2 pc2 =>
            dsimp only; split
            · cases consumeBytesAt _ c2 r2 pc2 with
              | err => rfl
              | ok c3 r3 pc3 => dsimp only; rw [ihe]; rfl
            · rfl
      · rfl
    · rfl
  | forLoop c i b ihb =>
    intro cur rest pc
    simp only [embedCallStmt, validateStoreWorldStmt, validateStmt, swStmtByteLen_embed, swSlotNotWritten_embed]
    split
    · split
      · cases consumeBytesAt _ cur rest pc with
        | err => rfl
        | ok c1 r1 pc1 => dsimp only; rw [ihb]; rfl
      · rfl
    · rfl
  | pair s1 s2 ih1 ih2 =>
    intro cur rest pc
    simp only [embedCallStmt, validateStoreWorldStmt, validateStmt]
    rw [ih1]
    cases validateStmt numSlots linkTable s1 cur rest pc with
    | err => rfl
    | ok c1 r1 pc1 => dsimp only; rw [ih2]

/-- Transfer `FlagSafeCfgSW` directly to `ExecCallLinkStrictFlags` using `decodeBothAt`! -/
private theorem execCallLink_to_strictFlags_of_swCfg {code linkEnv havoc SafePC LivePC}
    (hcfg : FlagSafeCfgSW code SafePC LivePC) :
    ∀ {n s0 s1} (flOpt0 : Option CallFlags),
      ((LivePC s0.pc ∧ flOpt0 = some s0.flags) ∨ SafePC s0.pc) →
      ExecCallLink code linkEnv havoc n s0 s1 →
      ∃ flOpt1, ExecCallLinkStrictFlags code linkEnv havoc n ⟨s0, flOpt0⟩ ⟨s1, flOpt1⟩ := by
  intro n s0 s1 flOpt0 hinv hex
  induction hex generalizing flOpt0 with
  | zero st => exact ⟨flOpt0, .zero ⟨st, flOpt0⟩⟩
  | @step m a b c h1 hrest ih =>
    have hclInfo : ∃ ins len, decodeCallLinkAt code a.pc = some (ins, len) ∧
        (flagPreservingSW (.base ins) = true → b.flags = a.flags) ∧
        (flagConsumingSW (.base ins) = true → b.flags = a.flags) ∧
        swStepPcRel a b (.base ins) len := by
      cases h1 with
      | pushRbx _ hd _ | popRbx _ hd _ _ _ | subRspImm32 _ hd _ | addRspImm32 _ hd _ _
      | storeSlot _ hd _ | movabsRax _ hd | addRaxRcx _ hd | subRaxRcx _ hd | imulRaxRcx _ hd
      | andRaxRcx _ hd | orRaxRcx _ hd | xorRaxRcx _ hd | shlRaxCl _ hd | shrRaxCl _ hd
      | seteAl _ hd | setneAl _ hd | setbAl _ hd | setbeAl _ hd | setlAl _ hd | setleAl _ hd
      | movzxRaxAl _ hd | loadMem _ hd _ | xorEaxEax _ hd | incRax _ hd | ret _ hd _ _ _ =>
        exact ⟨_, _, hd, (fun _ => rfl), (fun _ => rfl), rfl⟩
      | loadSlot _ hd _ =>
        exact ⟨_, _, hd, (fun _ => by cases ‹SlotReg› <;> rfl), (fun _ => by cases ‹SlotReg› <;> rfl), rfl⟩
      | cmpRaxRcx _ hd | testRaxRax _ hd =>
        exact ⟨_, _, hd, (fun h => by simp [flagPreservingSW, flagDefiningSW, flagDefiningCL] at h),
          (fun h => by simp [flagConsumingSW, flagConsumingCL] at h), rfl⟩
      | jeRel32 _ hd ht =>
        refine ⟨_, _, hd, (fun _ => rfl), (fun _ => rfl), ?_⟩
        split at ht
        · exact Or.inr ht
        · exact Or.inl ht
      | jaeRel32 _ hd ht =>
        refine ⟨_, _, hd, (fun _ => rfl), (fun _ => rfl), ?_⟩
        split at ht
        · exact Or.inr ht
        · exact Or.inl ht
      | jmpRel32 _ hd ht => exact ⟨_, _, hd, (fun _ => rfl), (fun _ => rfl), ht⟩
      | callRel32 _ hd _ _ _ _ _ =>
        exact ⟨_, _, hd, (fun h => by simp [flagPreservingSW, flagClobberingSW, flagClobberingCL] at h),
          (fun h => by simp [flagConsumingSW, flagConsumingCL] at h), rfl⟩
    rcases hclInfo with ⟨ins, len, hdCL, hpr, hco, hpc⟩
    have hdSW : decodeStoreWorldAt code a.pc = some (.base ins, len) := by
      have hboth : ∃ insW lenW, decodeBothAt code a.pc insW lenW := by
        rcases hinv with ⟨hL, _⟩ | hS
        · rcases hcfg.live_step a.pc hL with ⟨insW, lenW, hb, _, _⟩; exact ⟨insW, lenW, hb⟩
        · rcases hcfg.safe_step a.pc hS with ⟨insW, lenW, hb, _, _⟩; exact ⟨insW, lenW, hb⟩
      rcases hboth with ⟨insW, lenW, hsw, hcl⟩
      cases insW with
      | base b0 =>
        rw [hdCL] at hcl; simp only [Option.some.injEq, Prod.mk.injEq] at hcl
        rcases hcl with ⟨rfl, rfl⟩; exact hsw
      | storeMem _ | bswap16Ax | bswap32Eax | bswap64Rax =>
        rw [hdCL] at hcl; cases hcl
    rcases lift_stepSW_of_cfg hcfg hdSW hpr hco hpc flOpt0 hinv with ⟨fl1, huse, htr, hhalted | hinvB⟩
    · cases hrest with
      | zero _ => exact ⟨fl1, .step (.step hdCL huse h1 htr) (.zero _)⟩
      | step h2 _ => have hr2 := stepCallLink_not_halted h2; rw [hhalted] at hr2; cases hr2
    · rcases ih fl1 hinvB with ⟨fl2, hex'⟩
      exact ⟨fl2, .step (.step hdCL huse h1 htr) hex'⟩

/-- **Main Soundness Theorem 5 (`validateScalarCallProg_strict_flags_equiv`)**:
Exact IFF equivalence between `ExecCallLink` and strict flag-clearing `ExecCallLinkStrictFlags`
for EVERY binary accepted by `validateScalarCallProg`. -/
theorem validateScalarCallProg_strict_flags_equiv (prog : ScalarCallProg) (linkTable : List LinkEntry)
    (codeChunks : List (List UInt8))
    (hval : validateScalarCallProg prog linkTable codeChunks = true)
    (linkEnv : LinkEnv) (havoc : Nat → CallerSavedHavoc)
    (n : Nat) (s0 s1 : CallLinkState) (hpc0 : s0.pc = 0) :
    ExecCallLink codeChunks.flatten linkEnv havoc n s0 s1 ↔
    ∃ flOpt1, ExecCallLinkStrictFlags codeChunks.flatten linkEnv havoc n ⟨s0, none⟩ ⟨s1, flOpt1⟩ := by
  constructor
  · intro hex
    have hswVal : validateStoreWorldProg (embedCallProg prog) linkTable codeChunks = true := by
      unfold validateStoreWorldProg embedCallProg
      unfold validateScalarCallProg at hval
      dsimp only
      simp only [validateStoreWorldStmt_embed]
      exact hval
    rcases validateStoreWorldProg_flagSafeCfg (embedCallProg prog) linkTable codeChunks hswVal with ⟨S, L, h0, hcfg⟩
    exact execCallLink_to_strictFlags_of_swCfg hcfg none (Or.inr (hpc0 ▸ h0)) hex
  · rintro ⟨_, hexS⟩
    exact execCallLinkStrictFlags_to_exec hexS

/-- **Main Soundness Theorem 6 (`validateLinkedBinary_strict_flags_equiv`)**:
Exact IFF equivalence between `ExecCallLink` over `linkedImageChunks.flatten` and strict
flag-clearing `ExecCallLinkStrictFlags` for EVERY linked binary accepted by `validateLinkedBinary`. -/
theorem validateLinkedBinary_strict_flags_equiv (prog : ScalarCallProg) (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (hval : validateLinkedBinary prog callees callerChunks linkedImageChunks = true)
    (linkEnv : LinkEnv) (havoc : Nat → CallerSavedHavoc)
    (n : Nat) (s0 s1 : CallLinkState) (hpc0 : s0.pc = 0) :
    ExecCallLink linkedImageChunks.flatten linkEnv havoc n s0 s1 ↔
    ∃ flOpt1, ExecCallLinkStrictFlags linkedImageChunks.flatten linkEnv havoc n ⟨s0, none⟩ ⟨s1, flOpt1⟩ := by
  constructor
  · intro hex
    unfold validateLinkedBinary at hval; dsimp only at hval
    split at hval
    · cases hpref : validateCallerPrefix prog (callees.map LinkedCallee.toLinkEntry) linkedImageChunks with
      | err => simp only [hpref] at hval; exact Bool.noConfusion hval
      | ok c3 r3 pc3 =>
        have hswPref : validateStoreWorldCallerPrefix (embedCallProg prog)
            (callees.map LinkedCallee.toLinkEntry) linkedImageChunks = .ok c3 r3 pc3 := by
          unfold validateStoreWorldCallerPrefix embedCallProg
          unfold validateCallerPrefix at hpref
          dsimp only
          simp only [validateStoreWorldStmt_embed]
          exact hpref
        rcases validateSWCallerPrefix_flagSafeCfg hswPref with ⟨S, L, h0, hcfg⟩
        exact execCallLink_to_strictFlags_of_swCfg hcfg none (Or.inr (hpc0 ▸ h0)) hex
    · exact Bool.noConfusion hval
  · rintro ⟨_, hexS⟩
    exact execCallLinkStrictFlags_to_exec hexS

end CallLinkAndStoreWorld

/-! ============================================================================
    SECTION 4: Concrete Stale-Flag Negative Controls & Non-Adjacent Positive Control
    ============================================================================ -/

namespace Controls

open X86_64RegAllocSem (Gpr RegFile X86Flags CondCode X86Inst RegAllocState RegAllocPlan
  RegAllocProg RegAllocStmt encodeInst execX86 validateRegAllocProg)
open X86_64RegAllocLinkedSem (LinkedX86Inst encodeLinkedInst decodeLinkedAt RALinkedState
  RALinkedPlan validateRALinked stepRANonCall)
open X86_64CallLinkSem (CallFlags CallLinkState ScalarCallProg ScalarCallStmt
  validateScalarCallProg)
open X86_64StoreWorldSem (StoreWorldProg StoreWorldStmt StepStoreWorldNonCall
  validateStoreWorldProg validateStoreWorldLinked)

/-- Concrete stale-flag x86-64 byte sequence: `cmp rax, rcx; add rax, rcx; je +0; ret`.
On real x86-64 hardware, `add rax, rcx` overwrites ZF/CF/SF/OF, so `je` reads `add`'s flags,
NOT `cmp`'s flags! -/
def staleCmpAddJccBytes : List UInt8 :=
  encodeInst (.cmpRR .rax .rcx) ++
  encodeInst (.aluRR .add .rax .rcx) ++
  encodeInst (.jccRel32 .eq 0#32) ++
  encodeInst .ret

/-- Concrete stale-flag x86-64 byte sequence: `cmp rax, rcx; add rax, rcx; sete al; ret`. -/
def staleCmpAddSetccBytes : List UInt8 :=
  encodeInst (.cmpRR .rax .rcx) ++
  encodeInst (.aluRR .add .rax .rcx) ++
  encodeInst (.setccAl .eq) ++
  encodeInst .ret

/-- Concrete stale-flag `LinkedX86Inst` sequence with `bswap16Reg` (`rol ax, 8` clobbers CF/OF):
`cmp rax, rcx; rol ax, 8; jae +0; ret`. -/
def staleCmpBswap16JccBytes : List UInt8 :=
  encodeLinkedInst (.base (.cmpRR .rax .rcx)) ++
  encodeLinkedInst (.bswap16Reg .rax) ++
  encodeLinkedInst (.base (.jccRel32 .uge 0#32)) ++
  encodeLinkedInst (.base .ret)

/-- Concrete NON-ADJACENT flag-safe sequence: `cmp rax, rcx; mov rdx, rax; je +0; ret`.
`mov` preserves architectural flags, so strict flag-clearing semantics ACCEPTS this! -/
def safeCmpMovJccBytes : List UInt8 :=
  encodeInst (.cmpRR .rax .rcx) ++
  encodeInst (.movRR .rdx .rax) ++
  encodeInst (.jccRel32 .eq 0#32) ++
  encodeInst .ret

private def sampleRegs : RegFile := fun
  | .rax => 5#64
  | .rcx => 5#64
  | _    => 0#64

private def sampleFlags : X86Flags := { zf := false, cf := false, sf := false, of_ := false }
private def sampleMem : NobleMemSem.Mem := fun _ => (0 : UInt8)

/-- **Negative Control 1 (`neg_ctrl_ra_strict_rejects_cmp_add_jcc`)**:
Demonstrates the exact stale-flag divergence on `cmp rax, rcx; add rax, rcx; je +0; ret`:
1. The unhardened stale-flag model `execX86` ACCEPTS and halts (`some st'`) keeping `cmp`'s ZF=true!
2. The strict flag-clearing model `execX86StrictFlags` REJECTS it fail-closed (`none`)! -/
theorem neg_ctrl_ra_strict_rejects_cmp_add_jcc :
    (execX86 staleCmpAddJccBytes 4 ⟨sampleRegs, sampleFlags, 0, sampleMem, false, 0⟩).isSome = true ∧
    execX86StrictFlags staleCmpAddJccBytes 4 ⟨sampleRegs, none, 0, sampleMem, false, 0⟩ = none :=
  ⟨rfl, rfl⟩

/-- **Negative Control 2 (`neg_ctrl_ra_strict_rejects_cmp_add_setcc`)**:
Demonstrates the exact stale-flag divergence on `cmp rax, rcx; add rax, rcx; sete al; ret`:
`execX86` succeeds keeping stale flags while `execX86StrictFlags` fails closed (`none`)! -/
theorem neg_ctrl_ra_strict_rejects_cmp_add_setcc :
    (execX86 staleCmpAddSetccBytes 4 ⟨sampleRegs, sampleFlags, 0, sampleMem, false, 0⟩).isSome = true ∧
    execX86StrictFlags staleCmpAddSetccBytes 4 ⟨sampleRegs, none, 0, sampleMem, false, 0⟩ = none :=
  ⟨rfl, rfl⟩

/-- **Negative Control 3 (`neg_ctrl_linked_strict_rejects_cmp_add_jcc`)**:
On `X86_64RegAllocLinkedSem`, after `cmp rax, rcx` (pc 0→3) and `add rax, rcx` (pc 3→6),
`stepRANonCallStrictFlags` clears `flagsOpt := none` and then FAILS CLOSED (`none`) on `je` at pc 6,
while unhardened `stepRANonCall` silently keeps `cmp`'s flags and succeeds! -/
theorem neg_ctrl_linked_strict_rejects_cmp_add_jcc :
    let s0 : RALinkedState := ⟨sampleRegs, sampleFlags, sampleMem, 0, false, 0#64, 0, 0, 0⟩
    match stepRANonCall [] [] (.base (.cmpRR .rax .rcx)) s0 3 with
    | some s1 =>
      match stepRANonCall [] [] (.base (.aluRR .add .rax .rcx)) s1 6 with
      | some s2 =>
        (stepRANonCall [] [] (.base (.jccRel32 .eq 0#32)) s2 12).isSome = true ∧
        RegAllocLinked.stepRANonCallStrictFlags [] [] (.base (.jccRel32 .eq 0#32)) ⟨s2, none⟩ 12 = none
      | none => False
    | none => False :=
  ⟨rfl, rfl⟩

/-- **Negative Control 4 (`neg_ctrl_linked_strict_rejects_cmp_bswap16_jcc`)**:
Specifically verifies our `bswap16Reg` (`rol r16, 8`) flag-clobbering catch: `stepRANonCallStrictFlags`
clears `flagsOpt := none` on `.bswap16Reg .rax`, causing subsequent `jae` to fail closed (`none`)! -/
theorem neg_ctrl_linked_strict_rejects_cmp_bswap16_jcc :
    let s0 : RALinkedState := ⟨sampleRegs, sampleFlags, sampleMem, 0, false, 0#64, 0, 0, 0⟩
    match RegAllocLinked.stepRANonCallStrictFlags [] [] (.base (.cmpRR .rax .rcx)) ⟨s0, none⟩ 3 with
    | some st1 =>
      match RegAllocLinked.stepRANonCallStrictFlags [] [] (.bswap16Reg .rax) st1 7 with
      | some st2 =>
        st2.flagsOpt = none ∧
        RegAllocLinked.stepRANonCallStrictFlags [] [] (.base (.jccRel32 .uge 0#32)) st2 13 = none
      | none => False
    | none => False :=
  ⟨rfl, rfl⟩

/-- **Negative Control 5 (`neg_ctrl_sw_strict_rejects_cmp_add_sete`)**:
In `X86_64StoreWorldSem`, `cmp rax, rcx; add rax, rcx; sete al` (`48 39 c8 48 01 c8 0f 94 c0`)
cannot take a 3rd step under `StepStoreWorldNonCallStrictFlags` because `add rax, rcx` sets
`flagsOpt := none` and `sete al` requires `flagsOpt = some s2.flags`! -/
theorem neg_ctrl_sw_strict_rejects_cmp_add_sete (s0 : CallLinkState) (hpc0 : s0.pc = 0) :
    let code : List UInt8 := [0x48, 0x39, 0xc8, 0x48, 0x01, 0xc8, 0x0f, 0x94, 0xc0]
    ∀ st1 st2,
      CallLinkAndStoreWorld.StepStoreWorldNonCallStrictFlags code ⟨s0, none⟩ st1 →
      CallLinkAndStoreWorld.StepStoreWorldNonCallStrictFlags code st1 st2 →
      ¬ ∃ st3, CallLinkAndStoreWorld.StepStoreWorldNonCallStrictFlags code st2 st3 := by
  intro code st1 st2 h1 h2 ⟨st3, h3⟩
  rcases st1 with ⟨s1, f1⟩
  rcases st2 with ⟨s2, f2⟩
  rcases st3 with ⟨s3, f3⟩
  cases h1 with
  | step hd1 _ hs1 htr1 =>
    have hd1' : X86_64StoreWorldSem.decodeStoreWorldAt code 0 = some (.base .cmpRaxRcx, 3) := rfl
    rcases CallLinkAndStoreWorld.stepSWNonCall_info hs1 with ⟨ins1, len1, hdx1, _, _, hpc1'⟩
    rw [hpc0, hd1'] at hdx1; simp only [Option.some.injEq, Prod.mk.injEq] at hdx1
    rcases hdx1 with ⟨rfl, rfl⟩
    unfold CallLinkAndStoreWorld.swStepPcRel at hpc1'
    have hpc1 : s1.pc = 3 := by omega
    cases h2 with
    | step hd2 _ hs2 htr2 =>
      have hd2' : X86_64StoreWorldSem.decodeStoreWorldAt code 3 = some (.base .addRaxRcx, 3) := rfl
      rw [hpc1, hd2'] at hd2; simp only [Option.some.injEq, Prod.mk.injEq] at hd2
      rcases hd2 with ⟨rfl, rfl⟩
      simp only [CallLinkAndStoreWorld.strictFlagsTransitionSW,
        CallLinkAndStoreWorld.flagConsumingSW, CallLinkAndStoreWorld.flagConsumingCL,
        CallLinkAndStoreWorld.flagClobberingSW, CallLinkAndStoreWorld.flagClobberingCL,
        Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at htr2
      rcases CallLinkAndStoreWorld.stepSWNonCall_info hs2 with ⟨ins2, len2, hdx2, _, _, hpc2'⟩
      rw [hpc1, hd2'] at hdx2; simp only [Option.some.injEq, Prod.mk.injEq] at hdx2
      rcases hdx2 with ⟨rfl, rfl⟩
      unfold CallLinkAndStoreWorld.swStepPcRel at hpc2'
      have hpc2 : s2.pc = 6 := by omega
      cases h3 with
      | step hd3 huse3 _ _ =>
        have hd3' : X86_64StoreWorldSem.decodeStoreWorldAt code 6 = some (.base .seteAl, 3) := rfl
        rw [hpc2, hd3'] at hd3; simp only [Option.some.injEq, Prod.mk.injEq] at hd3
        rcases hd3 with ⟨rfl, rfl⟩
        have hnone := huse3 rfl
        rw [← htr2] at hnone
        cases hnone

/-- Minimal 4-slot `RegAllocProg` with `ifNz` and `cmp` (`eq`) used for validator rejection controls. -/
private def sampleRAPlan : RegAllocPlan where
  slotLocs := [.reg .r8, .reg .r9, .reg .r10, .reg .r11, .reg .rbx]
  savedCalleeRegs := [.rbx]
  frameBytes := 0

private def sampleRAProg : RegAllocProg where
  numSlots := 5
  retSlot := 4
  body := .seq (.binOp .eq 4 0 1) (.ifNz 4 (.setConst 4 1#64) (.setConst 4 0#64))

/-- **Negative Control 6 (`neg_ctrl_validateRegAllocProg_rejects_stale_flag`)**:
`validateRegAllocProg` rejects the stale-flag byte sequence `cmp; add; je; ret` (and `cmp; add; sete; ret`). -/
theorem neg_ctrl_validateRegAllocProg_rejects_stale_flag :
    validateRegAllocProg sampleRAPlan sampleRAProg staleCmpAddJccBytes = false ∧
    validateRegAllocProg sampleRAPlan sampleRAProg staleCmpAddSetccBytes = false := by
  constructor <;> decide

/-- Minimal `StoreWorldProg` & `RALinkedPlan` with `eq` + `ifNz` for validator rejection controls. -/
private def sampleSWProg : StoreWorldProg where
  numSlots := 5
  retSlot := 4
  frameBytes := 48
  body := .pair (.binOp .eq 4 0 1) (.ifNz 4 (.setConst 4 1#64) (.setConst 4 0#64))

private def sampleRALinkedPlan : RALinkedPlan where
  numSlots := 5
  argCount := 4
  savedRegs := [.rbx]
  frameBytes := 0
  slotLocs := [.reg .r8, .reg .r9, .reg .r10, .reg .r11, .reg .rbx]

private def sampleSCProg : ScalarCallProg where
  numSlots := 5
  retSlot := 4
  frameBytes := 48
  body := .pair (.binOp .eq 4 0 1) (.ifNz 4 (.setConst 4 1#64) (.setConst 4 0#64))

/-- **Negative Control 7 (`neg_ctrl_validateRALinked_rejects_stale_flag`)**:
`validateRALinked` rejects both `cmp; add; je; ret` AND `cmp; bswap16Reg; jae; ret`. -/
theorem neg_ctrl_validateRALinked_rejects_stale_flag :
    validateRALinked sampleSWProg sampleRALinkedPlan [] [staleCmpAddJccBytes] = false ∧
    validateRALinked sampleSWProg sampleRALinkedPlan [] [staleCmpBswap16JccBytes] = false := by
  constructor <;> decide

/-- **Negative Control 8 (`neg_ctrl_validateScalarCallProg_rejects_stale_flag`)**:
`validateScalarCallProg` rejects the stale-flag byte sequences. -/
theorem neg_ctrl_validateScalarCallProg_rejects_stale_flag :
    validateScalarCallProg sampleSCProg [] [staleCmpAddJccBytes] = false ∧
    validateScalarCallProg sampleSCProg [] [staleCmpAddSetccBytes] = false := by
  constructor <;> decide

/-- **Negative Control 9 (`neg_ctrl_validateStoreWorldLinked_rejects_stale_flag`)**:
`validateStoreWorldProg` and `validateStoreWorldLinked` reject the stale-flag byte sequences. -/
theorem neg_ctrl_validateStoreWorldLinked_rejects_stale_flag :
    validateStoreWorldProg sampleSWProg [] [staleCmpAddJccBytes] = false ∧
    validateStoreWorldLinked sampleSWProg [] [staleCmpAddJccBytes] [staleCmpAddJccBytes] = false := by
  constructor <;> decide

/-- **Negative Control 10 (`neg_ctrl_ra_linked_strict_clears_callee_entry_flags`)**:
Under `StepRALinkedStrictFlags`, `callRel32` clears all 4 entry flags (`zf0/sf0/of0/cf0 := none`)
passed to `lc.execFn`, so a callee that tries to read `cInit.zf0` inherited from the caller's live
flags is rejected fail-closed! -/
theorem neg_ctrl_ra_linked_strict_clears_callee_entry_flags
    (image : List UInt8) (lc : X86_64RegAllocLinkedSem.RALinkedCallee)
    (readable writable : List NobleMemSem.MemRange) (havoc : X86_64RegAllocLinkedSem.RAHavoc)
    (st : RegAllocLinked.StrictRALinkedState) (rel32 : BitVec 32) (nextPc : Nat)
    (hdec : decodeLinkedAt image st.base.pc = some (.callRel32 rel32, nextPc))
    (hneedsFlag : ∀ bytes w fuel (cInit : X86_64MemSem.MemAbiInitState),
      cInit.zf0 = none → lc.execFn bytes w fuel cInit = none) :
    ¬ ∃ st', RegAllocLinked.StepRALinkedStrictFlags image [lc] readable writable havoc st st' := by
  rintro ⟨st', hstep⟩
  cases hstep with
  | nonCall _ inst _ _ hdec' hnc =>
    rw [hdec] at hdec'; simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
    rcases hdec' with ⟨rfl, rfl⟩
    simp [RegAllocLinked.stepRANonCallStrictFlags, RegAllocLinked.flagConsumingLinked,
      RegAllocLinked.flagClobberingLinked, stepRANonCall] at hnc
  | callRel32 _ _ _ lc' _ _ _ _ _ _ _ hmem _ _ _ _ hcallExec =>
    simp only [List.mem_singleton] at hmem; subst hmem
    rcases hcallExec with ⟨hexec, _, _, _⟩
    rw [hneedsFlag _ _ _ _ rfl] at hexec
    cases hexec

/-- **Negative Control 11 (`neg_ctrl_sw_linked_strict_clears_callee_entry_flags`)**:
Under `StepStoreWorldLinkedStrictFlags`, `concreteCall` clears all 4 entry flags
(`zf0/sf0/of0/cf0 := none`) passed to `lc.execFn`, so a callee that tries to read `cInit.zf0`
inherited from the caller's live flags is rejected fail-closed! -/
theorem neg_ctrl_sw_linked_strict_clears_callee_entry_flags
    (image : List UInt8) (lc : X86_64CallLinkSem.LinkedCallee)
    (havoc : Nat → X86_64CallLinkSem.CallerSavedHavoc)
    (st : CallLinkAndStoreWorld.StrictCallLinkState) (disp : BitVec 32)
    (hdec : X86_64StoreWorldSem.decodeStoreWorldAt image st.base.pc = some (.base (.callRel32 disp), 5))
    (hneedsFlag : ∀ bytes w fuel (cInit : X86_64MemSem.MemAbiInitState),
      cInit.zf0 = none → lc.execFn bytes w fuel cInit = none) :
    ¬ ∃ st', CallLinkAndStoreWorld.StepStoreWorldLinkedStrictFlags image [lc] havoc st st' := by
  rintro ⟨st', hstep⟩
  cases hstep with
  | callerInstr hnc =>
    cases hnc with
    | step _ _ hs _ =>
      cases hs <;> simp_all
  | concreteCall _ _ _ hmem _ _ _ _ _ hcalleeExec =>
    simp only [List.mem_singleton] at hmem; subst hmem
    rcases hcalleeExec with ⟨hexec, _, _⟩
    rw [hneedsFlag _ _ _ _ rfl] at hexec
    cases hexec

/-- **Positive Control (`pos_ctrl_ra_strict_allows_nonadjacent_mov_between_cmp_jcc`)**:
Confirms our strict flag-clearing semantics does NOT require syntactic adjacency — a flag-preserving
`mov rdx, rax` sitting between `cmp rax, rcx` and `je +0` preserves live flags and executes cleanly
to identical halted state under BOTH `execX86` and `execX86StrictFlags`! -/
theorem pos_ctrl_ra_strict_allows_nonadjacent_mov_between_cmp_jcc :
    match execX86 safeCmpMovJccBytes 4 ⟨sampleRegs, sampleFlags, 0, sampleMem, false, 0⟩,
          execX86StrictFlags safeCmpMovJccBytes 4 ⟨sampleRegs, none, 0, sampleMem, false, 0⟩ with
    | some st', some stS' =>
      st'.halted = true ∧ stS'.halted = true ∧ st'.regs .rdx = 5#64 ∧ stS'.regs .rdx = 5#64
    | _, _ => False :=
  ⟨rfl, rfl, rfl, rfl⟩

end Controls

end X86_64FlagSafety
