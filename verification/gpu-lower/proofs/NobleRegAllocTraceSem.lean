/-
# Logged Linked Register-Allocation Machine-Trace Semantics & Soundness (`NobleRegAllocTraceSem`)

Step 2 Wave 1 Track 3 (`s2-ra-trace-lean`) — Pure Lean 4.35 companion module
(`0 sorryAx`, `0 admit`, `0 native_decide`, `0 bv_decide` — axioms strictly
`⊆ ["propext", "Classical.choice", "Quot.sound"]`, verified under `nanoda_bin`
strict 8 MiB stack, `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`).

Imports `X86_64RegAllocLinkedSem` and `NobleAuthorityInterfaceSem` strictly read-only.

## Deliverables
1. **Instruction-Derived Logged Linked RA Semantics (`raNonCallStepEvents`, `raCallStepEvents`,
   `StepRALinkedWithEvents`, `ExecRALinkedWithEvents`)**:
   - Derives EVERY protected memory read/write event directly from decoded `LinkedX86Inst`
     (covering ALL unified-memory loads/stores including heap `loadMemSub`/`loadMemIdx`/
     `storeMemSub`/`storeMemIdx`, stack `push`/`pop`/`ret`/spills, and `callRel32` return-push)
     plus concrete decoded `callRel32` target, System V arguments, and `cfg.calleeEvents`.
   - Preserves arbitrary initial `(stackMem0 : Mem)`, universal adversarial `havoc : RAHavoc`,
     concrete child `peakStackFn`, 16-byte pre-call RSP alignment, and `StackMemDisjoint`.
2. **Four General Soundness Theorems (Explicitly Accounting for 0-Step `refl` Prefixes)**:
   - Theorem 1 (`execRALinked_lift_events`): Every unlogged `ExecRALinked` lifts to
     `∃ machEvs, ExecRALinkedWithEvents ... machEvs` (ZERO unlogged executions escape auditing).
   - Theorem 2 (`execRALinkedWithEvents_erase`): Every `ExecRALinkedWithEvents` erases cleanly
     back to `ExecRALinked`.
   - Theorem 3 (`validateRALinked_halted_trace_eq`): For EVERY halted execution under
     `validateRALinked = true`, `EntryOK`, and `RAConfigOK`, `machEvs = srcEvs` identically.
   - Theorem 4 (`validateRALinked_prefix_trace_authorized`): For EVERY partial execution
     (including 0-step `refl`) under `validateRALinked = true`, `EntryOK`, and `RAConfigOK`,
     `∃ rest, machEvs ++ rest = srcEvs`, and `EventTraceAuthorized` transfers from `srcEvs`
     to `machEvs`.
3. **Wave 2 Instantiation Combinator (`validateRALinked_all_execs_trace_authorized`)** and
   a concrete non-trivial `calleeEvents` instantiation witness + fail-closed negative control.
-/

import X86_64RegAllocLinkedSem
import NobleAuthorityInterfaceSem

namespace NobleRegAllocTraceSem

open X86_64RegAllocSem (Gpr RegFile X86Flags CondCode AluOp ShiftOp X86Inst
  updateReg updateReg_eq updateReg_ne readMem64Le writeMem64Le
  readMem64Le_writeMem64Le_eq writeMem64Le_outside readMem64Le_writeMem64Le_disjoint
  readMem64Le_congr rangesDisjoint encodeInst wfInst
  evalAluOp evalShiftOp evalCond flagsOfSub flagsOfTest u32ToLeBytes leBytesToU32
  applyRel32 listNoDup)
open NobleMemSem (Mem MemRange memFramePreserved inAnyRangeSpanB inRange inRangeB
  readU8Bv readU16 readU32 readU64 writeU8Bv writeU16 writeU32 writeU64)
open X86_64MemSem (MemAbiInitState MemAbiPostState)
open X86_64CallLinkSem (ScalarBinOp LoadWidth evalScalarBinOp evalArgAt readLoadWidth
  CalleeContract LinkEntry CalleeFramePreserving StackMemDisjoint stackRange
  linkTableWellFormed linkTargetsDistinctAux hasBytesAt ScanResPc CursorMatches
  consumeBytes consumeBytesAt consumeBytesFastPc popFromRest consumePadBytes
  consumePadBytesAt isEmptyChunks addUniqueNat SlotEnv updateSlot initSlotEnv)
open X86_64StoreWorldSem (StoreWidth MemRegionClass StoreWorldStmt StoreWorldProg World
  evalStoreWorldStmt evalStoreWorldProg evalSWForIter SWStmtSafe SWProgSafe SWForIterSafe
  readLoadWidthBE writeStoreWidth writeStoreWidthBE
  bswap16In64 bswap32Zext64 bswap64 bswap16_readU16 bswap32_readU32 bswap64_readU64
  writeU16_bswap16 writeU32_bswap32 writeU64_bswap64
  evalStoreWorldStmt_preserves_unwritten swSlotNotWritten)
open X86_64RegAllocLinkedSem
open NobleAuthorityInterfaceSem (RegionId AuthorityId SinkId AuthRequest AuthPermit
  ProtectedEvent spanOverlapsRangeAux spanOverlapsRangeB
  protectedReadEvents protectedWriteEvents ProtectedEventConfig
  evalSWForIterWithEvents storeBEWrittenVal evalStoreWorldStmtWithEvents evalWithEvents
  evalWithEvents_erases_to_evalStoreWorldProg
  SinkPolicyRule AuthorityPolicy consumeOnePermit stepEventTraceAuth
  checkEventTraceAuthFrom checkEventTraceAuthorized EventTraceAuthorized
  checkEventTraceAuthFrom_append eventTraceAuthorized_prefix
  CalleeEventsArityOk RegionsDisjointFromRanges)

/-! ============================================================================
    SECTION 1: Instruction-Derived Logged Linked RA Machine Semantics,
               Logging Lift (Theorem 1) & Erasure (Theorem 2)
    ============================================================================ -/

/-- Instruction-derived protected-event observer for EVERY non-call `LinkedX86Inst` over unified
flat x86-64 memory `st.mem`. Logs EVERY memory read and write (both heap indexed ops and stack
`push`/`pop`/`ret`/spill ops) directly from the decoded instruction and register state — NEVER
self-reported! -/
def raNonCallStepEvents (cfg : ProtectedEventConfig) (inst : LinkedX86Inst)
    (st : RALinkedState) : List ProtectedEvent :=
  match inst with
  | .callRel32 _ => []
  | .loadMemSub w _ base idx =>
    protectedReadEvents cfg.protectedRegions (st.regs base + st.regs idx) w.toLoadWidth.byteWidth
  | .storeMemSub w base idx src =>
    protectedWriteEvents cfg.protectedRegions (st.regs base + st.regs idx) w.toStoreWidth.byteWidth (st.regs src)
  | .bswap16Reg _ | .bswap32Reg _ | .bswap64Reg _ => []
  | .loadSpillNeg128 _ =>
    protectedReadEvents cfg.protectedRegions (st.regs .rbp - BitVec.ofNat 64 128) 8
  | .storeSpillNeg128 src =>
    protectedWriteEvents cfg.protectedRegions (st.regs .rbp - BitVec.ofNat 64 128) 8 (st.regs src)
  | .loadSpill32 _ disp32 =>
    protectedReadEvents cfg.protectedRegions (st.regs .rbp - BitVec.ofNat 64 disp32) 8
  | .storeSpill32 disp32 src =>
    protectedWriteEvents cfg.protectedRegions (st.regs .rbp - BitVec.ofNat 64 disp32) 8 (st.regs src)
  | .base b =>
    match b with
    | .loadMemIdx _ base idx =>
      protectedReadEvents cfg.protectedRegions (st.regs base + st.regs idx) 8
    | .storeMemIdx base idx src =>
      protectedWriteEvents cfg.protectedRegions (st.regs base + st.regs idx) 8 (st.regs src)
    | .loadSpill _ disp8 =>
      protectedReadEvents cfg.protectedRegions (st.regs .rbp - BitVec.ofNat 64 disp8.toNat) 8
    | .storeSpill disp8 src =>
      protectedWriteEvents cfg.protectedRegions (st.regs .rbp - BitVec.ofNat 64 disp8.toNat) 8 (st.regs src)
    | .pushReg r =>
      protectedWriteEvents cfg.protectedRegions (st.regs .rsp - 8#64) 8 (st.regs r)
    | .popReg _ =>
      protectedReadEvents cfg.protectedRegions (st.regs .rsp) 8
    | .ret =>
      protectedReadEvents cfg.protectedRegions (st.regs .rsp) 8
    | .movRR _ _ | .movImm64 _ _ | .movImm32Z _ _ | .movImm32S _ _ | .xorSelf32 _
    | .aluRR _ _ _ | .aluRI8 _ _ _ | .aluRI32 _ _ _ | .imulRR _ _
    | .shiftCl _ _ | .shiftImm8 _ _ _ | .cmpRR _ _ | .cmpRI8 _ _ | .cmpRI32 _ _
    | .testSelf _ | .incReg _ | .setccAl _ | .movzxAl _
    | .jccRel32 _ _ | .jmpRel32 _ => []

/-- Instruction-derived protected-event observer for decoded `callRel32` dispatch: logs the
8-byte return-address push at `[rsp - 8]` in unified memory PLUS `cfg.calleeEvents` invoked on
the decoded callee index, System V arguments `(rdi, rsi, rdx, rcx)`, and actual entry memory
`memPushed`! -/
def raCallStepEvents (cfg : ProtectedEventConfig) (calleeIdx nextPc : Nat)
    (st : RALinkedState) : List ProtectedEvent :=
  let childRsp0 := st.regs .rsp - 8#64
  let memPushed := writeMem64Le st.mem childRsp0 (BitVec.ofNat 64 nextPc)
  protectedWriteEvents cfg.protectedRegions childRsp0 8 (BitVec.ofNat 64 nextPc) ++
  cfg.calleeEvents calleeIdx (st.regs .rdi) (st.regs .rsi) (st.regs .rdx) (st.regs .rcx) memPushed

/-- Single-step instruction-derived logged linked regalloc machine semantics
(`StepRALinkedWithEvents`). Exact logged refinement of `X86_64RegAllocLinkedSem.StepRALinked`,
preserving arbitrary `stackMem0`, universal `havoc`, concrete child `peakStackFn`, 16-byte
pre-call RSP alignment, and `StackMemDisjoint`. -/
inductive StepRALinkedWithEvents
    (cfg : ProtectedEventConfig)
    (image : List UInt8) (callees : List RALinkedCallee)
    (readable writable : List MemRange) (havoc : RAHavoc) :
    List ProtectedEvent → RALinkedState → RALinkedState → Prop where
  | nonCall (st st' : RALinkedState) (inst : LinkedX86Inst) (nextPc : Nat)
      (hrun : st.halted = false)
      (hdec : decodeLinkedAt image st.pc = some (inst, nextPc))
      (hstep : stepRANonCall readable writable inst st nextPc = some st') :
      StepRALinkedWithEvents cfg image callees readable writable havoc
        (raNonCallStepEvents cfg inst st) st st'
  | callRel32 (st : RALinkedState) (rel32 : BitVec 32) (nextPc targetOff : Nat)
      (calleeIdx : Nat) (lc : RALinkedCallee) (fuel childPeak : Nat) (cPost : MemAbiPostState)
      (hrun : st.halted = false)
      (hdec : decodeLinkedAt image st.pc = some (.callRel32 rel32, nextPc))
      (halign : (st.regs .rsp).toNat % 16 = 0)
      (htgt : applyRel32 nextPc rel32 = some targetOff)
      (hgetLc : callees[calleeIdx]? = some lc)
      (hoff : lc.targetOff = targetOff)
      (hbytes : hasBytesAt image targetOff lc.calleeBytes)
      (hchildDisj : StackMemDisjoint (st.regs .rsp - 8#64) lc.contract.calleeStackBytes readable writable)
      (hchildPre :
        let childRsp0 := st.regs .rsp - 8#64
        let memPushed := writeMem64Le st.mem childRsp0 (BitVec.ofNat 64 nextPc)
        lc.contract.precond (st.regs .rdi) (st.regs .rsi) (st.regs .rdx) (st.regs .rcx)
          memPushed readable writable)
      (hcallExec :
        let childRsp0 := st.regs .rsp - 8#64
        let memPushed := writeMem64Le st.mem childRsp0 (BitVec.ofNat 64 nextPc)
        let cInit : MemAbiInitState := {
          rdi := st.regs .rdi, rsi := st.regs .rsi, rdx := st.regs .rdx, rcx := st.regs .rcx,
          rax0 := st.regs .rax, rbx0 := st.regs .rbx, rbp0 := st.regs .rbp,
          r8_0 := st.regs .r8, r9_0 := st.regs .r9, r10_0 := st.regs .r10, r11_0 := st.regs .r11,
          r12_0 := st.regs .r12, r13_0 := st.regs .r13,
          r14_0 := st.regs .r14, r15_0 := st.regs .r15,
          zf0 := st.flags.zf, sf0 := st.flags.sf, of0 := st.flags.of_, cf0 := st.flags.cf,
          rsp0 := childRsp0, retAddr := BitVec.ofNat 64 nextPc,
          mem0 := memPushed, readable := readable }
        lc.execFn lc.calleeBytes writable fuel cInit = some cPost ∧
        lc.peakStackFn lc.calleeBytes writable fuel cInit = some childPeak ∧
        cPost.retPc = BitVec.ofNat 64 nextPc ∧
        cPost.rsp = st.regs .rsp) :
      StepRALinkedWithEvents cfg image callees readable writable havoc
        (raCallStepEvents cfg calleeIdx nextPc st) st
        { regs := applyCallPostRegs cPost (havoc.callerSaved st.callCount)
          flags := havoc.flags st.callCount
          mem := fun a =>
            if inStackRegionB (st.regs .rsp - 8#64) lc.contract.calleeStackBytes a
            then havoc.childStack st.callCount a
            else cPost.mem a
          pc := nextPc
          halted := false
          retPc := st.retPc
          stackDepth := st.stackDepth
          peakStack := Nat.max st.peakStack (st.stackDepth + 8 + childPeak)
          callCount := st.callCount + 1 }

/-- Multi-step instruction-derived logged linked regalloc machine execution
(`ExecRALinkedWithEvents`), explicitly including 0-step `refl` prefixes with empty trace `[]`. -/
inductive ExecRALinkedWithEvents
    (cfg : ProtectedEventConfig)
    (image : List UInt8) (callees : List RALinkedCallee)
    (readable writable : List MemRange) (havoc : RAHavoc) :
    Nat → List ProtectedEvent → RALinkedState → RALinkedState → Prop where
  | refl (st : RALinkedState) :
      ExecRALinkedWithEvents cfg image callees readable writable havoc 0 [] st st
  | step {n : Nat} {ev1 ev2 : List ProtectedEvent} {s0 s1 s2 : RALinkedState}
      (h1 : StepRALinkedWithEvents cfg image callees readable writable havoc ev1 s0 s1)
      (hrest : ExecRALinkedWithEvents cfg image callees readable writable havoc n ev2 s1 s2) :
      ExecRALinkedWithEvents cfg image callees readable writable havoc (n + 1) (ev1 ++ ev2) s0 s2

theorem ExecRALinkedWithEvents.single {cfg image callees readable writable havoc ev s0 s1}
    (h : StepRALinkedWithEvents cfg image callees readable writable havoc ev s0 s1) :
    ExecRALinkedWithEvents cfg image callees readable writable havoc 1 ev s0 s1 := by
  simpa using ExecRALinkedWithEvents.step h (.refl s1)

theorem ExecRALinkedWithEvents.trans {cfg image callees readable writable havoc n1 n2 ev1 ev2 s0 s1 s2}
    (h1 : ExecRALinkedWithEvents cfg image callees readable writable havoc n1 ev1 s0 s1)
    (h2 : ExecRALinkedWithEvents cfg image callees readable writable havoc n2 ev2 s1 s2) :
    ExecRALinkedWithEvents cfg image callees readable writable havoc (n1 + n2) (ev1 ++ ev2) s0 s2 := by
  induction h1 with
  | refl _ => simpa using h2
  | step hs _ ih =>
    have h := ExecRALinkedWithEvents.step hs (ih h2)
    rw [← List.append_assoc] at h
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Single-step logging lift: every `StepRALinked` lifts to a logged `StepRALinkedWithEvents`. -/
theorem stepRALinked_lift_events
    {cfg : ProtectedEventConfig} {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc} {s0 s1 : RALinkedState}
    (h : StepRALinked image callees readable writable havoc s0 s1) :
    ∃ ev : List ProtectedEvent,
      StepRALinkedWithEvents cfg image callees readable writable havoc ev s0 s1 := by
  match s0, s1, h with
  | _, _, .nonCall st st' inst nextPc hrun hdec hstep =>
    exact ⟨raNonCallStepEvents cfg inst st, .nonCall st st' inst nextPc hrun hdec hstep⟩
  | _, _, .callRel32 st rel32 nextPc targetOff lc fuel childPeak cPost
      hrun hdec halign htgt hmemLc hoff hbytes hchildDisj hchildPre hcallExec =>
    rcases List.getElem_of_mem hmemLc with ⟨idx, hlt, heq⟩
    have hget : callees[idx]? = some lc := by rw [List.getElem?_eq_getElem hlt, heq]
    exact ⟨raCallStepEvents cfg idx nextPc st,
      .callRel32 st rel32 nextPc targetOff idx lc fuel childPeak cPost
        hrun hdec halign htgt hget hoff hbytes hchildDisj hchildPre hcallExec⟩

/-- **Theorem 1 — Logging Lift (`execRALinked_lift_events`)**:
Every original unlogged `ExecRALinked` execution has a corresponding instruction-derived logged
`ExecRALinkedWithEvents` witness (`∃ machEvs, ExecRALinkedWithEvents ... machEvs`), so ZERO
unlogged machine executions escape trace auditing! -/
theorem execRALinked_lift_events
    {cfg : ProtectedEventConfig} {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {steps : Nat} {s0 s1 : RALinkedState}
    (hex : ExecRALinked image callees readable writable havoc steps s0 s1) :
    ∃ machEvs : List ProtectedEvent,
      ExecRALinkedWithEvents cfg image callees readable writable havoc steps machEvs s0 s1 := by
  induction hex with
  | refl st => exact ⟨[], .refl st⟩
  | step hs _ ih =>
    rcases stepRALinked_lift_events (cfg := cfg) hs with ⟨ev1, hs1⟩
    rcases ih with ⟨ev2, hrest⟩
    exact ⟨ev1 ++ ev2, .step hs1 hrest⟩

/-- Single-step erasure: every `StepRALinkedWithEvents` erases directly to `StepRALinked`. -/
theorem stepRALinkedWithEvents_erase
    {cfg : ProtectedEventConfig} {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {ev : List ProtectedEvent} {s0 s1 : RALinkedState}
    (h : StepRALinkedWithEvents cfg image callees readable writable havoc ev s0 s1) :
    StepRALinked image callees readable writable havoc s0 s1 := by
  match ev, s0, s1, h with
  | _, _, _, .nonCall st st' inst nextPc hrun hdec hstep =>
    exact .nonCall st st' inst nextPc hrun hdec hstep
  | _, _, _, .callRel32 st rel32 nextPc targetOff _ lc fuel childPeak cPost
      hrun hdec halign htgt hgetLc hoff hbytes hchildDisj hchildPre hcallExec =>
    exact .callRel32 st rel32 nextPc targetOff lc fuel childPeak cPost
      hrun hdec halign htgt (List.mem_of_getElem? hgetLc) hoff hbytes hchildDisj hchildPre hcallExec

/-- **Theorem 2 — Erasure (`execRALinkedWithEvents_erase`)**:
Every `ExecRALinkedWithEvents` execution erases cleanly to `ExecRALinked`. -/
theorem execRALinkedWithEvents_erase
    {cfg : ProtectedEventConfig} {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {steps : Nat} {machEvs : List ProtectedEvent} {s0 s1 : RALinkedState}
    (hex : ExecRALinkedWithEvents cfg image callees readable writable havoc steps machEvs s0 s1) :
    ExecRALinked image callees readable writable havoc steps s0 s1 := by
  induction hex with
  | refl st => exact .refl st
  | step hs _ ih => exact .step (stepRALinkedWithEvents_erase hs) ih

/-! ============================================================================
    SECTION 2: Single-Step, Halting & Prefix Determinism of `ExecRALinkedWithEvents`
    ============================================================================ -/

private theorem tr_linkTargetsDistinctAux_not_mem {es : List LinkEntry} {seen : List Nat} {x : Nat}
    (h : linkTargetsDistinctAux es seen = true) (hx : x ∈ seen) :
    ∀ e ∈ es, e.targetOff ≠ x := by
  induction es generalizing seen with
  | nil => intro e he; cases he
  | cons a as ih =>
    simp only [linkTargetsDistinctAux, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨_, _⟩, hnot⟩, hrest⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · intro heq; subst heq
      have hc : seen.contains e.targetOff = true := List.contains_iff_mem.mpr hx
      rw [hc] at hnot; exact Bool.noConfusion hnot
    · exact ih hrest (List.mem_cons_of_mem _ hx) e hmem

private theorem tr_linkTargetsDistinctAux_unique_idx :
    ∀ (es : List LinkEntry) (seen : List Nat) (i1 i2 : Nat) (e1 e2 : LinkEntry),
      linkTargetsDistinctAux es seen = true →
      es[i1]? = some e1 →
      es[i2]? = some e2 →
      e1.targetOff = e2.targetOff →
      i1 = i2 := by
  intro es
  induction es with
  | nil => intro _ _ _ _ _ _ h1; simp at h1
  | cons a as ih =>
    intro seen i1 i2 e1 e2 hwf h1 h2 hoff
    simp only [linkTargetsDistinctAux, Bool.and_eq_true] at hwf
    cases i1 with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1
      cases i2 with
      | zero => rfl
      | succ j2 =>
        simp only [List.getElem?_cons_succ] at h2
        have hne := tr_linkTargetsDistinctAux_not_mem hwf.2 (List.mem_cons_self ..) e2 (List.mem_of_getElem? h2)
        exact absurd hoff.symm hne
    | succ j1 =>
      simp only [List.getElem?_cons_succ] at h1
      cases i2 with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h2; subst h2
        have hne := tr_linkTargetsDistinctAux_not_mem hwf.2 (List.mem_cons_self ..) e1 (List.mem_of_getElem? h1)
        exact absurd hoff hne
      | succ j2 =>
        simp only [List.getElem?_cons_succ] at h2
        exact congrArg Nat.succ (ih (a.targetOff :: seen) j1 j2 e1 e2 hwf.2 h1 h2 hoff)

private theorem tr_sub8_mod16 (x : BitVec 64) (h : x.toNat % 16 = 0) :
    (x - 8#64).toNat % 16 = 8 := by
  have hlt := x.isLt
  rw [BitVec.toNat_sub]
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  rw [h8]
  omega

theorem stepRALinkedWithEvents_halted_false
    {cfg : ProtectedEventConfig} {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {ev : List ProtectedEvent} {s0 s1 : RALinkedState}
    (h : StepRALinkedWithEvents cfg image callees readable writable havoc ev s0 s1) :
    s0.halted = false := by
  cases h with
  | nonCall _ _ _ _ hrun _ _ => exact hrun
  | callRel32 _ _ _ _ _ _ _ _ _ hrun _ _ _ _ _ _ _ _ _ => exact hrun

/-- Single-step determinism of `StepRALinkedWithEvents` under `linkTableWellFormed` and
`CalleeInterfaceHolds` (which provides fuel-determinism of both `lc.execFn` and `lc.peakStackFn`). -/
theorem stepRALinkedWithEvents_det
    {cfg : ProtectedEventConfig} {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {ev1 ev2 : List ProtectedEvent} {s0 s1 s2 : RALinkedState}
    (hwf : linkTableWellFormed (callees.map RALinkedCallee.toLinkEntry) = true)
    (hiface : ∀ lc ∈ callees, CalleeInterfaceHolds lc)
    (h1 : StepRALinkedWithEvents cfg image callees readable writable havoc ev1 s0 s1)
    (h2 : StepRALinkedWithEvents cfg image callees readable writable havoc ev2 s0 s2) :
    ev1 = ev2 ∧ s1 = s2 := by
  cases h1 with
  | nonCall _ _ inst1 nextPc1 _ hdec1 hstep1 =>
    cases h2 with
    | nonCall _ _ inst2 nextPc2 _ hdec2 hstep2 =>
      rw [hdec1] at hdec2
      injection hdec2 with hp
      injection hp with hinst hnpc
      subst hinst; subst hnpc
      rw [hstep1] at hstep2
      injection hstep2 with hst
      exact ⟨rfl, hst⟩
    | callRel32 _ rel2 nextPc2 _ _ _ _ _ _ _ hdec2 _ _ _ _ _ _ _ _ =>
      rw [hdec1] at hdec2
      injection hdec2 with hp
      injection hp with hinst _
      subst hinst
      simp [stepRANonCall] at hstep1
  | callRel32 _ rel1 nextPc1 tgt1 idx1 lc1 fuel1 pk1 cPost1
      _ hdec1 halign1 htgt1 hget1 hoff1 _ hdisj1 hpre1 hexec1 =>
    cases h2 with
    | nonCall _ _ inst2 nextPc2 _ hdec2 hstep2 =>
      rw [hdec1] at hdec2
      injection hdec2 with hp
      injection hp with hinst _
      subst hinst
      simp [stepRANonCall] at hstep2
    | callRel32 _ rel2 nextPc2 tgt2 idx2 lc2 fuel2 pk2 cPost2
        _ hdec2 _ htgt2 hget2 hoff2 _ _ _ hexec2 =>
      rw [hdec1] at hdec2
      injection hdec2 with hp
      injection hp with hcall hnpc
      injection hcall with hrel
      subst hrel; subst hnpc
      rw [htgt1] at htgt2
      injection htgt2 with htgtEq
      subst htgtEq
      have hget1m : (callees.map RALinkedCallee.toLinkEntry)[idx1]? = some lc1.toLinkEntry := by
        rw [List.getElem?_map, hget1]; rfl
      have hget2m : (callees.map RALinkedCallee.toLinkEntry)[idx2]? = some lc2.toLinkEntry := by
        rw [List.getElem?_map, hget2]; rfl
      have hidx : idx1 = idx2 :=
        tr_linkTargetsDistinctAux_unique_idx (callees.map RALinkedCallee.toLinkEntry) []
          idx1 idx2 lc1.toLinkEntry lc2.toLinkEntry hwf hget1m hget2m (hoff1.trans hoff2.symm)
      subst hidx
      rw [hget1] at hget2
      injection hget2 with hlcEq
      subst hlcEq
      have hresLc := (hiface lc1 (List.mem_of_getElem? hget1)).1
      have hchildAlign : (s0.regs .rsp - 8#64).toNat % 16 = 8 := tr_sub8_mod16 (s0.regs .rsp) halign1
      let childRsp0 := s0.regs .rsp - 8#64
      let memPushed := writeMem64Le s0.mem childRsp0 (BitVec.ofNat 64 nextPc1)
      let cInit : MemAbiInitState := {
        rdi := s0.regs .rdi, rsi := s0.regs .rsi, rdx := s0.regs .rdx, rcx := s0.regs .rcx,
        rax0 := s0.regs .rax, rbx0 := s0.regs .rbx, rbp0 := s0.regs .rbp,
        r8_0 := s0.regs .r8, r9_0 := s0.regs .r9, r10_0 := s0.regs .r10, r11_0 := s0.regs .r11,
        r12_0 := s0.regs .r12, r13_0 := s0.regs .r13,
        r14_0 := s0.regs .r14, r15_0 := s0.regs .r15,
        zf0 := s0.flags.zf, sf0 := s0.flags.sf, of0 := s0.flags.of_, cf0 := s0.flags.cf,
        rsp0 := childRsp0, retAddr := BitVec.ofNat 64 nextPc1,
        mem0 := memPushed, readable := readable }
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdetExec, hdetPeak⟩ :=
        hresLc cInit writable hchildAlign hdisj1 hpre1
      have hcPostEq : cPost1 = cPost2 := hdetExec fuel1 fuel2 cPost1 cPost2 hexec1.1 hexec2.1
      have hpkEq : pk1 = pk2 := hdetPeak fuel1 fuel2 pk1 pk2 hexec1.2.1 hexec2.2.1
      subst hcPostEq; subst hpkEq
      exact ⟨rfl, rfl⟩

/-- Halting determinism of `ExecRALinkedWithEvents`: any two halting executions from `s0`
take the exact same number of steps, produce identical machine event traces `evs1 = evs2`, and
reach the exact same halted state `p1 = p2`. -/
theorem execRALinkedWithEvents_halted_det
    {cfg : ProtectedEventConfig} {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {n1 n2 : Nat} {evs1 evs2 : List ProtectedEvent} {s0 p1 p2 : RALinkedState}
    (hwf : linkTableWellFormed (callees.map RALinkedCallee.toLinkEntry) = true)
    (hiface : ∀ lc ∈ callees, CalleeInterfaceHolds lc)
    (h1 : ExecRALinkedWithEvents cfg image callees readable writable havoc n1 evs1 s0 p1)
    (hhalt1 : p1.halted = true)
    (h2 : ExecRALinkedWithEvents cfg image callees readable writable havoc n2 evs2 s0 p2)
    (hhalt2 : p2.halted = true) :
    n1 = n2 ∧ evs1 = evs2 ∧ p1 = p2 := by
  induction h1 generalizing n2 evs2 p2 with
  | refl st =>
    cases h2 with
    | refl => exact ⟨rfl, rfl, rfl⟩
    | step hs2 _ =>
      have hfalse := stepRALinkedWithEvents_halted_false hs2
      rw [hhalt1] at hfalse; cases hfalse
  | step hs1 _ ih =>
    cases h2 with
    | refl =>
      have hfalse := stepRALinkedWithEvents_halted_false hs1
      rw [hhalt2] at hfalse; cases hfalse
    | step hs2 hrest2 =>
      rcases stepRALinkedWithEvents_det hwf hiface hs1 hs2 with ⟨hev, hst⟩
      subst hev; subst hst
      rcases ih hhalt1 hrest2 hhalt2 with ⟨hn, hevs, hp⟩
      exact ⟨congrArg Nat.succ hn, congrArg (_ ++ ·) hevs, hp⟩

/-- Prefix determinism of `ExecRALinkedWithEvents`: EVERY partial (including 0-step `refl`)
or halting execution from `s0` produces a trace `evsA` that is a prefix of the unique halting
trace `evsH` (`∃ rest, evsA ++ rest = evsH`). -/
theorem execRALinkedWithEvents_prefix_of_halting
    {cfg : ProtectedEventConfig} {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {nH nA : Nat} {evsH evsA : List ProtectedEvent} {s0 pH pA : RALinkedState}
    (hwf : linkTableWellFormed (callees.map RALinkedCallee.toLinkEntry) = true)
    (hiface : ∀ lc ∈ callees, CalleeInterfaceHolds lc)
    (hHalt : ExecRALinkedWithEvents cfg image callees readable writable havoc nH evsH s0 pH)
    (hhaltH : pH.halted = true)
    (hAny : ExecRALinkedWithEvents cfg image callees readable writable havoc nA evsA s0 pA) :
    ∃ rest : List ProtectedEvent, evsA ++ rest = evsH := by
  induction hAny generalizing nH evsH pH with
  | refl st => exact ⟨evsH, by simp⟩
  | step hsA _ ih =>
    cases hHalt with
    | refl =>
      have hfalse := stepRALinkedWithEvents_halted_false hsA
      rw [hhaltH] at hfalse; cases hfalse
    | step hsH hrestH =>
      rcases stepRALinkedWithEvents_det hwf hiface hsH hsA with ⟨hev, hst⟩
      subst hev; subst hst
      rcases ih hrestH hhaltH with ⟨rest, hrest⟩
      exact ⟨rest, by rw [List.append_assoc, hrest]⟩

/-! ============================================================================
    SECTION 3: Configuration Memory Locality & Stack-Disjointness (`RAConfigOK`)
    ============================================================================ -/

/-- Heap-memory locality for `cfg.calleeEvents`: mirrors `CalleeMemLocal`, stating that a
callee's call-site protected-event summary depends ONLY on memory inside authorized
`readable ++ writable` ranges (never reading private caller stack residue in unified memory). -/
def CalleeEventsMemLocal (cfg : ProtectedEventConfig) (linkTable : List LinkEntry)
    (readable writable : List MemRange) : Prop :=
  ∀ (idx : Nat) (e : LinkEntry),
    linkTable[idx]? = some e →
    ∀ (a0 a1 a2 a3 : BitVec 64) (m1 m2 : Mem),
      (∀ a, (∃ r ∈ readable ++ writable, inRange a r) → m1 a = m2 a) →
      e.contract.precond a0 a1 a2 a3 m1 readable writable →
      cfg.calleeEvents idx a0 a1 a2 a3 m1 = cfg.calleeEvents idx a0 a1 a2 a3 m2

/-- Stack-disjointness for `cfg.protectedRegions`: no byte in the caller's private stack region
`[rsp0 - stackLimit, rsp0 + 8)` lies in any declared protected heap region. -/
def ProtectedRegionsDisjointFromStack (regions : List (RegionId × MemRange))
    (rsp0 : BitVec 64) (stackLimit : Nat) : Prop :=
  ∀ p ∈ regions, ∀ a : BitVec 64,
    inStackRegion rsp0 stackLimit a → inRangeB a p.2 = false

/-- Bundled configuration well-formedness for logged linked RA execution (`RAConfigOK`). -/
structure RAConfigOK (cfg : ProtectedEventConfig) (callees : List RALinkedCallee)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) : Prop where
  arityOk   : CalleeEventsArityOk cfg (callees.map RALinkedCallee.toLinkEntry)
  memLocal  : CalleeEventsMemLocal cfg (callees.map RALinkedCallee.toLinkEntry) init.readable writable
  stackDisj : ProtectedRegionsDisjointFromStack cfg.protectedRegions init.rsp0 stackLimit

/-- Empty `protectedRegions` is trivially disjoint from any stack region. -/
theorem protectedRegionsDisjointFromStack_nil (rsp0 : BitVec 64) (stackLimit : Nat) :
    ProtectedRegionsDisjointFromStack [] rsp0 stackLimit :=
  fun _ h => by cases h

private theorem tr_stackRegion_not_in_readable
    {rsp0 : BitVec 64} {stackLimit : Nat} {readable writable : List MemRange}
    (hdisj : StackMemDisjoint rsp0 stackLimit readable writable)
    {a : BitVec 64} (hin : inStackRegion rsp0 stackLimit a) :
    ∀ r ∈ readable, ¬ inRange a r := by
  intro r hr hinR
  rcases hin with ⟨off, hoff, rfl⟩
  have h1 : NobleMemSem.inRangeSpanB ((rsp0 - BitVec.ofNat 64 stackLimit) + BitVec.ofNat 64 off) 1 r = true := by
    unfold NobleMemSem.inRangeSpanB
    simp only [inRange, NobleMemSem.inRangeB, BitVec.ult, decide_eq_true_eq] at hinR
    have hr2_pos : 0 < r.2.toNat := by omega
    have h1le : BitVec.ule 1#64 r.2 = true := by
      simp only [BitVec.ule, decide_eq_true_eq]; exact hr2_pos
    have hsub : (r.2 - 1#64).toNat = r.2.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp; omega
    have hdiff : BitVec.ule (((rsp0 - BitVec.ofNat 64 stackLimit) + BitVec.ofNat 64 off) - r.1) (r.2 - 1#64) = true := by
      simp only [BitVec.ule, decide_eq_true_eq, hsub]; omega
    simpa using Bool.and_eq_true_iff.mpr ⟨h1le, hdiff⟩
  have hmem : ∀ (rs : List MemRange), r ∈ rs →
      NobleMemSem.inRangeSpanB ((rsp0 - BitVec.ofNat 64 stackLimit) + BitVec.ofNat 64 off) 1 r = true →
      inAnyRangeSpanB ((rsp0 - BitVec.ofNat 64 stackLimit) + BitVec.ofNat 64 off) 1 rs = true := by
    intro rs
    induction rs with
    | nil => intro hm; cases hm
    | cons x xs ih =>
      intro hm hs
      rcases List.mem_cons.mp hm with rfl | htail
      · simp only [inAnyRangeSpanB, hs, Bool.true_or]
      · simp only [inAnyRangeSpanB, ih htail hs, Bool.or_true]
  have hspan := hmem readable hr h1
  have hne := X86_64CallLinkSem.stackMem_mem_unified_disjoint hdisj (by decide : 1 < 2 ^ 64) hspan 0 (by omega) off hoff
  simp only [stackRange, BitVec.add_zero] at hne
  exact hne rfl

/-- Wave 2 helper: whenever every protected region lies inside authorized `readable ++ writable`
ranges (e.g. protected sub-arenas of `%world`), `StackMemDisjoint` automatically implies
`ProtectedRegionsDisjointFromStack`! -/
theorem protectedRegionsDisjointFromStack_of_subranges_rw
    {regions : List (RegionId × MemRange)} {rsp0 : BitVec 64} {stackLimit : Nat}
    {readable writable : List MemRange}
    (hdisj : StackMemDisjoint rsp0 stackLimit readable writable)
    (hsub : ∀ p ∈ regions, ∀ a : BitVec 64, inRangeB a p.2 = true →
      ∃ r ∈ readable ++ writable, inRange a r) :
    ProtectedRegionsDisjointFromStack regions rsp0 stackLimit := by
  intro p hp a hinS
  cases hb : inRangeB a p.2 with
  | false => rfl
  | true =>
    rcases hsub p hp a hb with ⟨r, hr, hinR⟩
    rcases List.mem_append.mp hr with hrR | hrW
    · exact absurd hinR (tr_stackRegion_not_in_readable hdisj hinS r hrR)
    · exact absurd hinR (stackRegion_not_in_writable hdisj hinS r hrW)

/-- Wave 2 helper specialized to `writable` sub-arenas (such as `cap_arena`, `gpu_disp`, and
`nvme_state` inside `%world`). -/
theorem protectedRegionsDisjointFromStack_of_subranges_writable
    {regions : List (RegionId × MemRange)} {rsp0 : BitVec 64} {stackLimit : Nat}
    {readable writable : List MemRange}
    (hdisj : StackMemDisjoint rsp0 stackLimit readable writable)
    (hsub : ∀ p ∈ regions, ∀ a : BitVec 64, inRangeB a p.2 = true →
      ∃ r ∈ writable, inRange a r) :
    ProtectedRegionsDisjointFromStack regions rsp0 stackLimit :=
  protectedRegionsDisjointFromStack_of_subranges_rw hdisj fun p hp a hb => by
    rcases hsub p hp a hb with ⟨r, hr, hinR⟩
    exact ⟨r, List.mem_append_right readable hr, hinR⟩

private theorem tr_spanOverlapsRangeAux_false_of_inStack
    {rsp0 : BitVec 64} {stackLimit : Nat} {rng : MemRange} {addr : BitVec 64} {w : Nat}
    (hdisj : ∀ a : BitVec 64, inStackRegion rsp0 stackLimit a → inRangeB a rng = false)
    (hin : ∀ j : Nat, j < w → inStackRegion rsp0 stackLimit (addr + BitVec.ofNat 64 j)) :
    ∀ off rem, off + rem ≤ w → spanOverlapsRangeAux addr rng off rem = false := by
  intro off rem
  induction rem generalizing off with
  | zero => intro _; rfl
  | succ rem ih =>
    intro hle
    have hbyte := hdisj (addr + BitVec.ofNat 64 off) (hin off (by omega))
    simp only [spanOverlapsRangeAux, hbyte, Bool.false_or]
    exact ih (off + 1) (by omega)

private theorem tr_protectedReadEvents_nil_of_inStack
    {regions : List (RegionId × MemRange)} {rsp0 : BitVec 64} {stackLimit : Nat}
    {addr : BitVec 64} {w : Nat}
    (hdisj : ProtectedRegionsDisjointFromStack regions rsp0 stackLimit)
    (hin : ∀ j : Nat, j < w → inStackRegion rsp0 stackLimit (addr + BitVec.ofNat 64 j)) :
    protectedReadEvents regions addr w = [] := by
  unfold protectedReadEvents
  induction regions with
  | nil => rfl
  | cons p ps ih =>
    have h1 : spanOverlapsRangeB addr w p.2 = false :=
      tr_spanOverlapsRangeAux_false_of_inStack
        (fun a ha => hdisj p (List.mem_cons_self ..) a ha) hin 0 w (by omega)
    simp only [List.filterMap_cons, h1, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun q hq => hdisj q (List.mem_cons_of_mem _ hq))

private theorem tr_protectedWriteEvents_nil_of_inStack
    {regions : List (RegionId × MemRange)} {rsp0 : BitVec 64} {stackLimit : Nat}
    {addr val : BitVec 64} {w : Nat}
    (hdisj : ProtectedRegionsDisjointFromStack regions rsp0 stackLimit)
    (hin : ∀ j : Nat, j < w → inStackRegion rsp0 stackLimit (addr + BitVec.ofNat 64 j)) :
    protectedWriteEvents regions addr w val = [] := by
  unfold protectedWriteEvents
  induction regions with
  | nil => rfl
  | cons p ps ih =>
    have h1 : spanOverlapsRangeB addr w p.2 = false :=
      tr_spanOverlapsRangeAux_false_of_inStack
        (fun a ha => hdisj p (List.mem_cons_self ..) a ha) hin 0 w (by omega)
    simp only [List.filterMap_cons, h1, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun q hq => hdisj q (List.mem_cons_of_mem _ hq))

private theorem tr_stackSlot_in_stackRegion (rsp0 : BitVec 64) {stackLimit off : Nat}
    (_hlim : stackLimit + 8 < 2 ^ 64) (hoff : off ≤ stackLimit) (k : Nat) (hk : k < 8) :
    inStackRegion rsp0 stackLimit (rsp0 - BitVec.ofNat 64 off + BitVec.ofNat 64 k) := by
  refine ⟨stackLimit - off + k, by omega, ?_⟩
  have hsum1 : BitVec.ofNat 64 off + BitVec.ofNat 64 (stackLimit - off) = BitVec.ofNat 64 stackLimit := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.add_sub_of_le hoff]
  have hbase : rsp0 - BitVec.ofNat 64 off =
      (rsp0 - BitVec.ofNat 64 stackLimit) + BitVec.ofNat 64 (stackLimit - off) := by
    calc rsp0 - BitVec.ofNat 64 off
        = (rsp0 - BitVec.ofNat 64 off) - BitVec.ofNat 64 (stackLimit - off) + BitVec.ofNat 64 (stackLimit - off) := by
          rw [BitVec.sub_add_cancel]
      _ = rsp0 - (BitVec.ofNat 64 off + BitVec.ofNat 64 (stackLimit - off)) + BitVec.ofNat 64 (stackLimit - off) := by
          rw [BitVec.sub_sub]
      _ = (rsp0 - BitVec.ofNat 64 stackLimit) + BitVec.ofNat 64 (stackLimit - off) := by
          rw [hsum1]
  have hsum2 : BitVec.ofNat 64 (stackLimit - off) + BitVec.ofNat 64 k = BitVec.ofNat 64 (stackLimit - off + k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod]
  rw [hbase, BitVec.add_assoc, hsum2]

private theorem tr_protectedReadEvents_stackSlot_nil
    {regions : List (RegionId × MemRange)} {rsp0 : BitVec 64} {stackLimit off : Nat}
    (hlim : stackLimit + 8 < 2 ^ 64) (hoff : off ≤ stackLimit)
    (hdisj : ProtectedRegionsDisjointFromStack regions rsp0 stackLimit) :
    protectedReadEvents regions (rsp0 - BitVec.ofNat 64 off) 8 = [] :=
  tr_protectedReadEvents_nil_of_inStack hdisj fun k hk =>
    tr_stackSlot_in_stackRegion rsp0 hlim hoff k hk

private theorem tr_protectedWriteEvents_stackSlot_nil
    {regions : List (RegionId × MemRange)} {rsp0 : BitVec 64} {stackLimit off : Nat}
    (hlim : stackLimit + 8 < 2 ^ 64) (hoff : off ≤ stackLimit) (val : BitVec 64)
    (hdisj : ProtectedRegionsDisjointFromStack regions rsp0 stackLimit) :
    protectedWriteEvents regions (rsp0 - BitVec.ofNat 64 off) 8 val = [] :=
  tr_protectedWriteEvents_nil_of_inStack hdisj fun k hk =>
    tr_stackSlot_in_stackRegion rsp0 hlim hoff k hk

/-! ============================================================================
    SECTION 4: Factored Trace Simulation (`RATraceRel` & `validateRALinked_logged_sound`)
    ============================================================================ -/

/-! ### Section 4A: Low-Level Set, Cursor, Stack, Plan & Source-Erasure Helpers -/

private theorem tr_trans_nil_left {cfg image callees readable writable havoc n1 n2 ev s0 s1 s2}
    (h1 : ExecRALinkedWithEvents cfg image callees readable writable havoc n1 [] s0 s1)
    (h2 : ExecRALinkedWithEvents cfg image callees readable writable havoc n2 ev s1 s2) :
    ExecRALinkedWithEvents cfg image callees readable writable havoc (n1 + n2) ev s0 s2 := by
  simpa using h1.trans h2

private theorem tr_trans_nil_right {cfg image callees readable writable havoc n1 n2 ev s0 s1 s2}
    (h1 : ExecRALinkedWithEvents cfg image callees readable writable havoc n1 ev s0 s1)
    (h2 : ExecRALinkedWithEvents cfg image callees readable writable havoc n2 [] s1 s2) :
    ExecRALinkedWithEvents cfg image callees readable writable havoc (n1 + n2) ev s0 s2 := by
  simpa using h1.trans h2

private theorem tr_step_nil {cfg image callees readable writable havoc n ev s0 s1 s2}
    (h1 : StepRALinkedWithEvents cfg image callees readable writable havoc [] s0 s1)
    (h2 : ExecRALinkedWithEvents cfg image callees readable writable havoc n ev s1 s2) :
    ExecRALinkedWithEvents cfg image callees readable writable havoc (n + 1) ev s0 s2 := by
  simpa using ExecRALinkedWithEvents.step h1 h2

private theorem tr_evalSWForIterWithEvents_erases
    {stepEv : BitVec 64 → SlotEnv → World → SlotEnv × World × List ProtectedEvent}
    {stepBase : BitVec 64 → SlotEnv → World → SlotEnv × World}
    (hstep : ∀ i e w,
      let r := stepEv i e w
      (r.1, r.2.1) = stepBase i e w) :
    ∀ (base k : Nat) (env : SlotEnv) (w : World),
      let r := evalSWForIterWithEvents stepEv base k env w
      (r.1, r.2.1) = evalSWForIter stepBase base k env w := by
  intro base k
  induction k generalizing base with
  | zero => intro env w; rfl
  | succ k ih =>
    intro env w
    simp only [evalSWForIterWithEvents, evalSWForIter]
    have hs := hstep (BitVec.ofNat 64 base) env w
    cases h1 : stepEv (BitVec.ofNat 64 base) env w with
    | mk e1 p1 =>
      cases p1 with
      | mk w1 ev1 =>
        rw [h1] at hs; dsimp only at hs ⊢; rw [← hs]
        exact ih (base + 1) e1 w1

private theorem tr_evalStoreWorldStmtWithEvents_erases
    (cfg : ProtectedEventConfig) (linkTable : List LinkEntry) :
    ∀ (stmt : StoreWorldStmt) (env : SlotEnv) (w : World),
      let r := evalStoreWorldStmtWithEvents cfg linkTable stmt env w
      (r.1, r.2.1) = evalStoreWorldStmt linkTable stmt env w := by
  intro stmt
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _
  | load _ _ _ _ _ | loadBE _ _ _ _ _
  | store _ _ _ _ _ | storeBE _ _ _ _ _ =>
    intro env w; rfl
  | call _ cIdx _ _ | callSW _ cIdx _ _ =>
    intro env w
    simp only [evalStoreWorldStmtWithEvents, evalStoreWorldStmt]
    cases linkTable[cIdx]? <;> rfl
  | ifNz _ _ _ iht ihe =>
    intro env w
    simp only [evalStoreWorldStmtWithEvents, evalStoreWorldStmt]
    split
    · exact iht env w
    · exact ihe env w
  | forLoop _ _ body ihb =>
    intro env w
    simp only [evalStoreWorldStmtWithEvents, evalStoreWorldStmt]
    apply tr_evalSWForIterWithEvents_erases
    intro i e w0
    have hb := ihb e w0
    cases h1 : evalStoreWorldStmtWithEvents cfg linkTable body e w0 with
    | mk e1 p1 =>
      cases p1 with
      | mk w1 ev1 =>
        rw [h1] at hb; dsimp only at hb ⊢; rw [← hb]
  | pair s1 s2 ih1 ih2 =>
    intro env w
    simp only [evalStoreWorldStmtWithEvents, evalStoreWorldStmt]
    have h1 := ih1 env w
    cases he1 : evalStoreWorldStmtWithEvents cfg linkTable s1 env w with
    | mk e1 p1 =>
      cases p1 with
      | mk w1 ev1 =>
        rw [he1] at h1; dsimp only at h1 ⊢; rw [← h1]
        exact ih2 e1 w1

private theorem tr_mem_listInterNat {x : Nat} {xs ys : List Nat} :
    x ∈ listInterNat xs ys ↔ x ∈ xs ∧ x ∈ ys := by
  simp [listInterNat, List.mem_filter]

private theorem tr_mem_of_listSubsetNat {xs ys : List Nat} (h : listSubsetNat xs ys = true) :
    ∀ x ∈ xs, x ∈ ys := fun x hx =>
  List.contains_iff_mem.mp (List.all_eq_true.mp h x hx)

private theorem tr_mem_addUniqueNat {x a : Nat} {xs : List Nat} :
    x ∈ addUniqueNat a xs ↔ x = a ∨ x ∈ xs := by
  unfold addUniqueNat
  cases hc : xs.contains a with
  | true =>
    have ha : a ∈ xs := List.contains_iff_mem.mp hc
    simp only [↓reduceIte]
    exact ⟨fun hx => Or.inr hx, fun h => h.elim (fun heq => heq ▸ ha) id⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]

private theorem tr_mem_evictSameLoc {plan : RALinkedPlan} {dst s : Nat} {valid : List Nat}
    {dstLoc : RALinkedSlotLoc} (hdst : plan.loc? dst = some dstLoc) :
    s ∈ evictSameLoc plan dst valid ↔
      s ∈ valid ∧ ∃ sLoc, plan.loc? s = some sLoc ∧ dstLoc.samePhysicalLoc sLoc = false := by
  unfold evictSameLoc; rw [hdst]; simp only [List.mem_filter]
  constructor
  · rintro ⟨hs, hf⟩
    cases hloc : plan.loc? s with
    | none => rw [hloc] at hf; cases hf
    | some sLoc => rw [hloc] at hf; exact ⟨hs, sLoc, rfl, by simpa using hf⟩
  · rintro ⟨hs, sLoc, hloc, hne⟩; exact ⟨hs, by simp [hloc, hne]⟩

private theorem tr_mem_filterCallPreserved {plan : RALinkedPlan} {s : Nat} {valid : List Nat} :
    s ∈ filterCallPreserved plan valid ↔
      s ∈ valid ∧ ∃ loc, plan.loc? s = some loc ∧ loc.isCallPreserved = true := by
  unfold filterCallPreserved; simp only [List.mem_filter]
  constructor
  · rintro ⟨hs, hf⟩
    cases hloc : plan.loc? s with
    | none => rw [hloc] at hf; cases hf
    | some loc => rw [hloc] at hf; exact ⟨hs, loc, rfl, hf⟩
  · rintro ⟨hs, loc, hloc, hcp⟩; exact ⟨hs, by simp [hloc, hcp]⟩

private theorem tr_popOneByte_sound :
    ∀ (cur : List UInt8) (rest : List (List UInt8)) (b : UInt8) (c' : List UInt8) (r' : List (List UInt8)),
      popOneByte cur rest = some (b, c', r') →
      cur ++ rest.flatten = b :: (c' ++ r'.flatten)
  | b0 :: bs0, rest, b, c', r', h => by
    simp only [popOneByte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  | [], [], _, _, _, h => by simp [popOneByte] at h
  | [], [] :: rs, b, c', r', h => by
    simp only [popOneByte] at h
    simpa [List.flatten] using tr_popOneByte_sound [] rs b c' r' h
  | [], (b0 :: bs0) :: rs, b, c', r', h => by
    simp only [popOneByte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl

private theorem tr_u32ToLeBytes_leBytesToU32 (b0 b1 b2 b3 : UInt8) :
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

private theorem tr_popFromRest_sound :
    ∀ (rest : List (List UInt8)) (b : UInt8) (bs : List UInt8) (rs : List (List UInt8)),
      popFromRest rest = .some b bs rs →
      rest.flatten = b :: (bs ++ rs.flatten)
  | [], _, _, _, h => by simp [popFromRest] at h
  | (b0 :: bs0) :: cs, b, bs, rs, h => by
    simp only [popFromRest, X86_64CallLinkSem.PopRes.some.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  | [] :: cs, b, bs, rs, h => by
    simp only [popFromRest] at h
    simpa [List.flatten] using tr_popFromRest_sound cs b bs rs h

private theorem tr_consumeBytes_sound (expected : List UInt8) :
    ∀ (cur : List UInt8) (rest : List (List UInt8)) (cur' : List UInt8) (rest' : List (List UInt8)),
      consumeBytes expected cur rest = .ok cur' rest' →
      cur ++ rest.flatten = expected ++ (cur' ++ rest'.flatten) := by
  induction expected with
  | nil =>
    intro cur rest cur' rest' h
    simp only [consumeBytes, X86_64CallLinkSem.ScanRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp
  | cons e es ih =>
    intro cur rest cur' rest' h
    cases cur with
    | cons b bs =>
      simp only [consumeBytes] at h
      cases hbeq : (b == e) with
      | false => rw [hbeq] at h; simp at h
      | true =>
        rw [hbeq] at h; simp only [↓reduceIte] at h
        have hbe : b = e := eq_of_beq hbeq; subst hbe
        simpa [List.cons_append] using ih bs rest cur' rest' h
    | nil =>
      simp only [consumeBytes] at h
      cases hp : popFromRest rest with
      | none => rw [hp] at h; cases h
      | some b bs rs =>
        rw [hp] at h; dsimp only at h
        cases hbeq : (b == e) with
        | false => rw [hbeq] at h; simp at h
        | true =>
          rw [hbeq] at h; simp only [↓reduceIte] at h
          have hbe : b = e := eq_of_beq hbeq; subst hbe
          have hpop := tr_popFromRest_sound rest b bs rs hp
          have htail := ih bs rs cur' rest' h
          simp only [List.nil_append, hpop, htail, List.cons_append]

private theorem tr_cursorMatches_consumeAt {code : List UInt8}
    {cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' : Nat}
    {expected : List UInt8}
    (hm : CursorMatches code cur rest pc)
    (hcon : consumeBytesAt expected cur rest pc = .ok cur' rest' pc') :
    hasBytesAt code pc expected ∧ CursorMatches code cur' rest' pc' ∧
    pc' = pc + expected.length ∧ pc' < 2 ^ 31 := by
  rcases hm with ⟨hdrop, hle⟩
  unfold consumeBytesAt at hcon
  cases hc : consumeBytes expected cur rest with
  | err => rw [hc] at hcon; cases hcon
  | ok c1 r1 =>
    rw [hc] at hcon; dsimp only at hcon
    split at hcon
    · rename_i hlt
      simp only [ScanResPc.ok.injEq] at hcon
      rcases hcon with ⟨rfl, rfl, rfl⟩
      have hflat := tr_consumeBytes_sound expected cur rest c1 r1 hc
      have hdrop_eq : code.drop pc = expected ++ (c1 ++ r1.flatten) := by rw [hdrop, hflat]
      have hdrop' : code.drop (pc + expected.length) = c1 ++ r1.flatten := by
        have hd := congrArg (List.drop expected.length) hdrop_eq
        rw [List.drop_drop, List.drop_left] at hd; exact hd
      have hle' : pc + expected.length ≤ code.length := by
        have hlen := congrArg List.length hdrop_eq
        simp only [List.length_drop, List.length_append] at hlen; omega
      refine ⟨?_, ⟨hdrop', hle'⟩, rfl, hlt⟩
      unfold hasBytesAt; rw [hdrop_eq, hdrop']
    · cases hcon

private theorem tr_cursorMatches_readRel32At {code : List UInt8}
    {cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' : Nat} {rel32 : BitVec 32}
    (hm : CursorMatches code cur rest pc)
    (hread : readRel32At cur rest pc = .ok cur' rest' pc' rel32) :
    hasBytesAt code pc (u32ToLeBytes rel32) ∧ CursorMatches code cur' rest' pc' ∧
    pc' = pc + 4 ∧ pc' < 2 ^ 31 := by
  rcases hm with ⟨hdrop, hle⟩
  unfold readRel32At at hread
  cases hp0 : popOneByte cur rest with
  | none => rw [hp0] at hread; cases hread
  | some p0 =>
    rcases p0 with ⟨b0, c0, r0⟩; rw [hp0] at hread; dsimp only at hread
    cases hp1 : popOneByte c0 r0 with
    | none => rw [hp1] at hread; cases hread
    | some p1 =>
      rcases p1 with ⟨b1, c1, r1⟩; rw [hp1] at hread; dsimp only at hread
      cases hp2 : popOneByte c1 r1 with
      | none => rw [hp2] at hread; cases hread
      | some p2 =>
        rcases p2 with ⟨b2, c2, r2⟩; rw [hp2] at hread; dsimp only at hread
        cases hp3 : popOneByte c2 r2 with
        | none => rw [hp3] at hread; cases hread
        | some p3 =>
          rcases p3 with ⟨b3, c3, r3⟩; rw [hp3] at hread; dsimp only at hread
          split at hread
          · rename_i hlt
            simp only [ReadRel32Res.ok.injEq] at hread
            rcases hread with ⟨rfl, rfl, rfl, rfl⟩
            have hf0 := tr_popOneByte_sound cur rest b0 c0 r0 hp0
            have hf1 := tr_popOneByte_sound c0 r0 b1 c1 r1 hp1
            have hf2 := tr_popOneByte_sound c1 r1 b2 c2 r2 hp2
            have hf3 := tr_popOneByte_sound c2 r2 b3 c3 r3 hp3
            have hflat : cur ++ rest.flatten = [b0, b1, b2, b3] ++ (c3 ++ r3.flatten) := by
              rw [hf0, hf1, hf2, hf3]; rfl
            have hdrop_eq : code.drop pc = u32ToLeBytes (leBytesToU32 b0 b1 b2 b3) ++ (c3 ++ r3.flatten) := by
              rw [hdrop, hflat, tr_u32ToLeBytes_leBytesToU32]
            have hdrop' : code.drop (pc + 4) = c3 ++ r3.flatten := by
              have hd := congrArg (List.drop 4) hdrop_eq
              rw [List.drop_drop, tr_u32ToLeBytes_leBytesToU32] at hd
              simpa using hd
            have hle' : pc + 4 ≤ code.length := by
              have hlen := congrArg List.length hdrop_eq
              rw [tr_u32ToLeBytes_leBytesToU32] at hlen
              simp only [List.length_drop, List.length_append, List.length_cons, List.length_nil] at hlen
              omega
            refine ⟨?_, ⟨hdrop', hle'⟩, rfl, hlt⟩
            unfold hasBytesAt
            have hlen4 : (u32ToLeBytes (leBytesToU32 b0 b1 b2 b3)).length = 4 := by
              rw [tr_u32ToLeBytes_leBytesToU32]; rfl
            rw [hdrop_eq, hlen4, hdrop']
          · cases hread

private theorem tr_hasBytesAt_append {code : List UInt8} {pc : Nat} {bs1 bs2 : List UInt8}
    (h1 : hasBytesAt code pc bs1) (h2 : hasBytesAt code (pc + bs1.length) bs2) :
    hasBytesAt code pc (bs1 ++ bs2) := by
  unfold hasBytesAt at h1 h2 ⊢
  rw [h1, h2, List.append_assoc, List.length_append, Nat.add_assoc]

private theorem tr_hasBytesAt_jcc_of_readRel32 {code : List UInt8} {cur c1 c2 : List UInt8}
    {rest r1 r2 : List (List UInt8)} {pc pc1 pc2 : Nat} {cc : CondCode} {rel32 : BitVec 32}
    (hm : CursorMatches code cur rest pc)
    (hop : consumeBytesAt [0x0f, X86_64RegAllocSem.ccJccOp2 cc] cur rest pc = .ok c1 r1 pc1)
    (hread : readRel32At c1 r1 pc1 = .ok c2 r2 pc2 rel32) :
    hasBytesAt code pc (encodeLinkedInst (.base (.jccRel32 cc rel32))) ∧
    CursorMatches code c2 r2 pc2 ∧ pc2 = pc + 6 := by
  obtain ⟨hb1, hm1, hpc1, _⟩ := tr_cursorMatches_consumeAt hm hop
  obtain ⟨hb2, hm2, hpc2, _⟩ := tr_cursorMatches_readRel32At hm1 hread
  have hlen1 : ([0x0f, X86_64RegAllocSem.ccJccOp2 cc] : List UInt8).length = 2 := rfl
  rw [hlen1] at hpc1
  have hb := tr_hasBytesAt_append hb1 (by rw [hlen1, ← hpc1]; exact hb2)
  exact ⟨hb, hm2, by omega⟩

private theorem tr_hasBytesAt_jmp_of_readRel32 {code : List UInt8} {cur c1 c2 : List UInt8}
    {rest r1 r2 : List (List UInt8)} {pc pc1 pc2 : Nat} {rel32 : BitVec 32}
    (hm : CursorMatches code cur rest pc)
    (hop : consumeBytesAt [0xe9] cur rest pc = .ok c1 r1 pc1)
    (hread : readRel32At c1 r1 pc1 = .ok c2 r2 pc2 rel32) :
    hasBytesAt code pc (encodeLinkedInst (.base (.jmpRel32 rel32))) ∧
    CursorMatches code c2 r2 pc2 ∧ pc2 = pc + 5 := by
  obtain ⟨hb1, hm1, hpc1, _⟩ := tr_cursorMatches_consumeAt hm hop
  obtain ⟨hb2, hm2, hpc2, _⟩ := tr_cursorMatches_readRel32At hm1 hread
  have hlen1 : ([0xe9] : List UInt8).length = 1 := rfl
  rw [hlen1] at hpc1
  have hb := tr_hasBytesAt_append hb1 (by rw [hlen1, ← hpc1]; exact hb2)
  exact ⟨hb, hm2, by omega⟩

private theorem tr_consumePadBytes_sound :
    ∀ (n : Nat) (cur : List UInt8) (rest : List (List UInt8)) (cur' : List UInt8) (rest' : List (List UInt8)),
      consumePadBytes n cur rest = .ok cur' rest' →
      ∃ pad : List UInt8, pad.length = n ∧ cur ++ rest.flatten = pad ++ (cur' ++ rest'.flatten)
  | 0, cur, rest, cur', rest', h => by
    simp only [consumePadBytes, X86_64CallLinkSem.ScanRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨[], rfl, rfl⟩
  | n + 1, b :: bs, rest, cur', rest', h => by
    simp only [consumePadBytes] at h
    split at h
    · rcases tr_consumePadBytes_sound n bs rest cur' rest' h with ⟨pad, hlen, hflat⟩
      exact ⟨b :: pad, by simp [hlen], by simp [hflat]⟩
    · cases h
  | n + 1, [], rest, cur', rest', h => by
    simp only [consumePadBytes] at h
    cases hp : popFromRest rest with
    | none => rw [hp] at h; cases h
    | some b bs rs =>
      rw [hp] at h; dsimp only at h
      split at h
      · rcases tr_consumePadBytes_sound n bs rs cur' rest' h with ⟨pad, hlen, hflat⟩
        have hpop := tr_popFromRest_sound rest b bs rs hp
        exact ⟨b :: pad, by simp [hlen], by simp [hpop, hflat]⟩
      · cases h

private theorem tr_cursorMatches_consumePadAt {code : List UInt8}
    {cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' n : Nat}
    (hm : CursorMatches code cur rest pc)
    (hcon : consumePadBytesAt n cur rest pc = .ok cur' rest' pc') :
    CursorMatches code cur' rest' pc' ∧ pc' = pc + n ∧ pc' < 2 ^ 31 := by
  rcases hm with ⟨hdrop, hle⟩
  unfold consumePadBytesAt at hcon
  cases hc : consumePadBytes n cur rest with
  | err => rw [hc] at hcon; cases hcon
  | ok c1 r1 =>
    rw [hc] at hcon; dsimp only at hcon
    split at hcon
    · rename_i hlt
      simp only [ScanResPc.ok.injEq] at hcon
      rcases hcon with ⟨rfl, rfl, rfl⟩
      rcases tr_consumePadBytes_sound n cur rest c1 r1 hc with ⟨pad, hlen, hflat⟩
      have hdrop_eq : code.drop pc = pad ++ (c1 ++ r1.flatten) := by rw [hdrop, hflat]
      have hdrop' : code.drop (pc + n) = c1 ++ r1.flatten := by
        have hd := congrArg (List.drop n) hdrop_eq
        rw [List.drop_drop, ← hlen, List.drop_left] at hd; rw [hlen] at hd; exact hd
      have hle' : pc + n ≤ code.length := by
        have hlen' := congrArg List.length hdrop_eq
        simp only [List.length_drop, List.length_append, hlen] at hlen'; omega
      exact ⟨⟨hdrop', hle'⟩, rfl, hlt⟩
    · cases hcon

private theorem tr_consumeBytesAt_cons_match {e b : UInt8} {es bs : List UInt8}
    {rest : List (List UInt8)} {pc : Nat} :
    consumeBytesAt (e :: es) (b :: bs) rest pc =
      if b == e then consumeBytesAt es bs rest (pc + 1) else .err := by
  unfold consumeBytesAt
  simp only [consumeBytes, List.length_cons]
  cases h : (b == e)
  · rfl
  · simp only [↓reduceIte]
    cases consumeBytes es bs rest with
    | err => rfl
    | ok c r =>
      have hpc : pc + (es.length + 1) = pc + 1 + es.length := by omega
      simp only [hpc]

private theorem tr_consumeBytesAt_nil_match {e : UInt8} {es : List UInt8}
    {rest : List (List UInt8)} {pc : Nat} :
    consumeBytesAt (e :: es) [] rest pc =
      match popFromRest rest with
      | .none => .err
      | .some b bs rs => if b == e then consumeBytesAt es bs rs (pc + 1) else .err := by
  unfold consumeBytesAt
  simp only [consumeBytes, List.length_cons]
  cases hp : popFromRest rest with
  | none => rfl
  | some b bs rs =>
    dsimp only
    cases h : (b == e)
    · rfl
    · simp only [↓reduceIte]
      cases consumeBytes es bs rs with
      | err => rfl
      | ok c r =>
        have hpc : pc + (es.length + 1) = pc + 1 + es.length := by omega
        simp only [hpc]

private theorem tr_consumeBytesFastPc_eq_consumeBytesAt :
    ∀ (expected cur : List UInt8) (rest : List (List UInt8)) (pc : Nat),
      consumeBytesFastPc expected cur rest pc = consumeBytesAt expected cur rest pc
  | [], cur, rest, pc => by simp [consumeBytesFastPc, consumeBytesAt, consumeBytes]
  | [e0], cur, rest, pc => by
    unfold consumeBytesFastPc
    cases cur with
    | nil =>
      rw [tr_consumeBytesAt_nil_match]
      cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact tr_consumeBytesFastPc_eq_consumeBytesAt [] bs rs (pc + 1)
    | cons b bs =>
      dsimp only; rw [tr_consumeBytesAt_cons_match]
      cases (b == e0) <;> first | rfl | exact tr_consumeBytesFastPc_eq_consumeBytesAt [] bs rest (pc + 1)
  | [e0, e1], cur, rest, pc => by
    unfold consumeBytesFastPc
    cases cur with
    | nil =>
      rw [tr_consumeBytesAt_nil_match]
      cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact tr_consumeBytesFastPc_eq_consumeBytesAt [e1] bs rs (pc + 1)
    | cons b bs =>
      dsimp only; rw [tr_consumeBytesAt_cons_match]
      cases (b == e0) <;> first | rfl | exact tr_consumeBytesFastPc_eq_consumeBytesAt [e1] bs rest (pc + 1)
  | [e0, e1, e2], cur, rest, pc => by
    unfold consumeBytesFastPc
    cases cur with
    | nil =>
      rw [tr_consumeBytesAt_nil_match]
      cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact tr_consumeBytesFastPc_eq_consumeBytesAt [e1, e2] bs rs (pc + 1)
    | cons b bs =>
      dsimp only; rw [tr_consumeBytesAt_cons_match]
      cases (b == e0) <;> first | rfl | exact tr_consumeBytesFastPc_eq_consumeBytesAt [e1, e2] bs rest (pc + 1)
  | e0 :: e1 :: e2 :: e3 :: es, cur, rest, pc => by
    unfold consumeBytesFastPc
    cases cur with
    | nil =>
      rw [tr_consumeBytesAt_nil_match]
      cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact tr_consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) bs rs (pc + 1)
    | cons b0 t0 =>
      cases t0 with
      | nil =>
        dsimp only; rw [tr_consumeBytesAt_cons_match]
        cases (b0 == e0) <;> first | rfl | exact tr_consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) [] rest (pc + 1)
      | cons b1 t1 =>
        cases t1 with
        | nil =>
          dsimp only; rw [tr_consumeBytesAt_cons_match]
          cases (b0 == e0) <;> first | rfl | exact tr_consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) [b1] rest (pc + 1)
        | cons b2 t2 =>
          cases t2 with
          | nil =>
            dsimp only; rw [tr_consumeBytesAt_cons_match]
            cases (b0 == e0) <;> first | rfl | exact tr_consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) [b1, b2] rest (pc + 1)
          | cons b3 bs =>
            dsimp only
            rw [tr_consumeBytesAt_cons_match]
            cases (b0 == e0)
            · rfl
            · simp only [↓reduceIte]; rw [tr_consumeBytesAt_cons_match]
              cases (b1 == e1)
              · rfl
              · simp only [↓reduceIte]; rw [tr_consumeBytesAt_cons_match]
                cases (b2 == e2)
                · rfl
                · simp only [↓reduceIte]; rw [tr_consumeBytesAt_cons_match]
                  cases (b3 == e3)
                  · rfl
                  · simp only [↓reduceIte, Nat.add_assoc]
                    exact tr_consumeBytesFastPc_eq_consumeBytesAt es bs rest _

private theorem tr_validatePlacedCallees_sound {image : List UInt8} :
    ∀ (callees : List RALinkedCallee) (cur : List UInt8) (rest : List (List UInt8)) (pc : Nat),
      CursorMatches image cur rest pc →
      validatePlacedCallees callees cur rest pc = true →
      ∀ lc ∈ callees, hasBytesAt image lc.targetOff lc.calleeBytes := by
  intro callees
  induction callees with
  | nil => intro _ _ _ _ _ lc hlc; cases hlc
  | cons lc lcs ih =>
    intro cur rest pc hm hval
    simp only [validatePlacedCallees] at hval
    split at hval
    · cases hp : consumePadBytesAt (lc.targetOff - pc) cur rest pc with
      | err => rw [hp] at hval; cases hval
      | ok c1 r1 pc1 =>
        rw [hp] at hval; dsimp only at hval
        obtain ⟨hm1, hpc1, _⟩ := tr_cursorMatches_consumePadAt hm hp
        have hpc1Eq : pc1 = lc.targetOff := by omega
        subst hpc1Eq
        cases hc : consumeBytesFastPc lc.calleeBytes c1 r1 lc.targetOff with
        | err => rw [hc] at hval; cases hval
        | ok c2 r2 pc2 =>
          rw [hc] at hval; dsimp only at hval
          rw [tr_consumeBytesFastPc_eq_consumeBytesAt] at hc
          obtain ⟨hb, hm2, _, _⟩ := tr_cursorMatches_consumeAt hm1 hc
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htail
          · exact hb
          · exact ih c2 r2 pc2 hm2 hval x htail
    · cases hval

private theorem tr_consumeLinkedInsts_append {is1 is2 : List LinkedX86Inst}
    {cur c2 : List UInt8} {rest r2 : List (List UInt8)} {pc pc2 : Nat}
    (h : consumeLinkedInsts (is1 ++ is2) cur rest pc = .ok c2 r2 pc2) :
    ∃ c1 r1 pc1,
      consumeLinkedInsts is1 cur rest pc = .ok c1 r1 pc1 ∧
      consumeLinkedInsts is2 c1 r1 pc1 = .ok c2 r2 pc2 := by
  induction is1 generalizing cur rest pc with
  | nil => exact ⟨cur, rest, pc, rfl, h⟩
  | cons a as ih =>
    simp only [List.cons_append, consumeLinkedInsts] at h ⊢
    cases hc : consumeBytesAt (encodeLinkedInst a) cur rest pc with
    | err => rw [hc] at h; cases h
    | ok ca ra pca => rw [hc] at h; exact ih h

private theorem tr_consumeLinkedInsts_cursor {img : List UInt8} :
    ∀ {insts : List LinkedX86Inst} {cu cu' : List UInt8} {re re' : List (List UInt8)} {p p' : Nat},
      CursorMatches img cu re p →
      consumeLinkedInsts insts cu re p = .ok cu' re' p' →
      CursorMatches img cu' re' p'
  | [], _, _, _, _, _, _, hm, h => by
    simp only [consumeLinkedInsts, ScanResPc.ok.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact hm
  | inst :: _, cu, _, re, _, p, _, hm, h => by
    simp only [consumeLinkedInsts] at h
    cases hc : consumeBytesAt (encodeLinkedInst inst) cu re p with
    | err => rw [hc] at h; cases h
    | ok c1 r1 p1 =>
      rw [hc] at h
      exact tr_consumeLinkedInsts_cursor (tr_cursorMatches_consumeAt hm hc).2.1 h

private theorem tr_validateCallArgLoads_cursor {img : List UInt8} {pl : RALinkedPlan} {v : List Nat} :
    ∀ {rs : List Gpr} {args : List Nat} {cu cu' : List UInt8} {re re' : List (List UInt8)} {p p' : Nat},
      CursorMatches img cu re p →
      validateCallArgLoads pl v rs args cu re p = .ok cu' re' p' →
      CursorMatches img cu' re' p'
  | _, [], _, _, _, _, _, _, hm, h => by
    simp only [validateCallArgLoads, ScanResPc.ok.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; exact hm
  | [], _ :: _, _, _, _, _, _, _, _, h => by simp [validateCallArgLoads] at h
  | r :: _, s :: _, cu, _, re, _, p, _, hm, h => by
    simp only [validateCallArgLoads] at h
    split at h
    · cases hloc : pl.loc? s with
      | none => rw [hloc] at h; cases h
      | some loc =>
        rw [hloc] at h; dsimp only at h
        cases hcon : consumeLinkedInsts (loadLocToRegInsts r loc) cu re p with
        | err => rw [hcon] at h; cases h
        | ok c1 r1 p1 =>
          rw [hcon] at h
          exact tr_validateCallArgLoads_cursor (tr_consumeLinkedInsts_cursor hm hcon) h
    · cases h

private theorem tr_validateRALinkedStmt_cursor {img : List UInt8} {pl : RALinkedPlan} {lt : List LinkEntry}
    (stmt : StoreWorldStmt) :
    ∀ {cu cu' : List UInt8} {re re' : List (List UInt8)} {p p' : Nat} {v v' : List Nat},
      CursorMatches img cu re p →
      validateRALinkedStmt pl lt stmt cu re p v = .ok cu' re' p' v' →
      CursorMatches img cu' re' p' := by
  induction stmt with
  | nop =>
    intro _ _ _ _ _ _ _ _ hm h
    simp only [validateRALinkedStmt, ScanValRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact hm
  | setConst dst imm =>
    intro cu cu' re re' p p' v v' hm h
    simp only [validateRALinkedStmt] at h
    cases hloc : pl.loc? dst with
    | none => rw [hloc] at h; cases h
    | some loc =>
      rw [hloc] at h
      cases loc with
      | const _ =>
        dsimp only at h; split at h
        · simp only [ScanValRes.ok.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact hm
        · cases h
      | reg _ | spill _ =>
        dsimp only at h
        cases hc : consumeLinkedInsts _ cu re p with
        | err => rw [hc] at h; cases h
        | ok c1 r1 p1 =>
          rw [hc] at h; simp only [ScanValRes.ok.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
          exact tr_consumeLinkedInsts_cursor hm hc
  | copy dst src =>
    intro cu cu' re re' p p' v v' hm h
    simp only [validateRALinkedStmt] at h; split at h
    · cases hS : pl.loc? src with
      | none => rw [hS] at h; cases h
      | some lS =>
        rw [hS] at h
        cases hD : pl.loc? dst with
        | none => rw [hD] at h; cases h
        | some lD =>
          rw [hD] at h
          cases lD with
          | const _ => cases h
          | reg _ | spill _ =>
            dsimp only at h
            cases hc : consumeLinkedInsts _ cu re p with
            | err => rw [hc] at h; cases h
            | ok c1 r1 p1 =>
              rw [hc] at h; simp only [ScanValRes.ok.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
              exact tr_consumeLinkedInsts_cursor hm hc
    · cases h
  | binOp _ dst lhs rhs =>
    intro cu cu' re re' p p' v v' hm h
    simp only [validateRALinkedStmt] at h; split at h
    · cases hL : pl.loc? lhs with
      | none => rw [hL] at h; cases h
      | some _ =>
        rw [hL] at h
        cases hR : pl.loc? rhs with
        | none => rw [hR] at h; cases h
        | some _ =>
          rw [hR] at h
          cases hD : pl.loc? dst with
          | none => rw [hD] at h; cases h
          | some lD =>
            rw [hD] at h; dsimp only at h
            cases hst : storeRegToLocInsts .rax lD with
            | none => rw [hst] at h; cases h
            | some _ =>
              rw [hst] at h; dsimp only at h
              cases hc : consumeLinkedInsts _ cu re p with
              | err => rw [hc] at h; cases h
              | ok c1 r1 p1 =>
                rw [hc] at h; simp only [ScanValRes.ok.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
                exact tr_consumeLinkedInsts_cursor hm hc
    · cases h
  | load _ _ dst base idx | loadBE _ _ dst base idx =>
    intro cu cu' re re' p p' v v' hm h
    simp only [validateRALinkedStmt] at h; split at h
    · cases hB : pl.loc? base with
      | none => rw [hB] at h; cases h
      | some _ =>
        rw [hB] at h
        cases hI : pl.loc? idx with
        | none => rw [hI] at h; cases h
        | some _ =>
          rw [hI] at h
          cases hD : pl.loc? dst with
          | none => rw [hD] at h; cases h
          | some lD =>
            rw [hD] at h; dsimp only at h
            cases hst : storeRegToLocInsts .rax lD with
            | none => rw [hst] at h; cases h
            | some _ =>
              rw [hst] at h; dsimp only at h
              cases hc : consumeLinkedInsts _ cu re p with
              | err => rw [hc] at h; cases h
              | ok c1 r1 p1 =>
                rw [hc] at h; simp only [ScanValRes.ok.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
                exact tr_consumeLinkedInsts_cursor hm hc
    · cases h
  | store _ _ base idx val | storeBE _ _ base idx val =>
    intro cu cu' re re' p p' v v' hm h
    simp only [validateRALinkedStmt] at h; split at h
    · cases hB : pl.loc? base with
      | none => rw [hB] at h; cases h
      | some _ =>
        rw [hB] at h
        cases hI : pl.loc? idx with
        | none => rw [hI] at h; cases h
        | some _ =>
          rw [hI] at h
          cases hV : pl.loc? val with
          | none => rw [hV] at h; cases h
          | some _ =>
            rw [hV] at h; dsimp only at h
            cases hc : consumeLinkedInsts _ cu re p with
            | err => rw [hc] at h; cases h
            | ok c1 r1 p1 =>
              rw [hc] at h; simp only [ScanValRes.ok.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
              exact tr_consumeLinkedInsts_cursor hm hc
    · cases h
  | call dst cIdx _ args | callSW dst cIdx _ args =>
    intro cu cu' re re' p p' v v' hm h
    simp only [validateRALinkedStmt] at h
    cases hg : lt[cIdx]? with
    | none => rw [hg] at h; cases h
    | some _ =>
      rw [hg] at h
      cases hD : pl.loc? dst with
      | none => rw [hD] at h; cases h
      | some lD =>
        rw [hD] at h; dsimp only at h; split at h
        · cases hst : storeRegToLocInsts .rax lD with
          | none => rw [hst] at h; cases h
          | some stI =>
            rw [hst] at h; dsimp only at h
            cases ha : validateCallArgLoads pl v raArgGprs args cu re p with
            | err => rw [ha] at h; cases h
            | ok c1 r1 p1 =>
              rw [ha] at h; dsimp only at h; split at h
              · cases hc : consumeBytesAt _ c1 r1 p1 with
                | err => rw [hc] at h; cases h
                | ok c2 r2 p2 =>
                  rw [hc] at h; dsimp only at h
                  cases hs : consumeLinkedInsts stI c2 r2 p2 with
                  | err => rw [hs] at h; cases h
                  | ok c3 r3 p3 =>
                    rw [hs] at h; simp only [ScanValRes.ok.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
                    exact tr_consumeLinkedInsts_cursor (tr_cursorMatches_consumeAt (tr_validateCallArgLoads_cursor hm ha) hc).2.1 hs
              · cases h
        · cases h
  | ifNz cond t e iht ihe =>
    intro cu cu' re re' p p' v v' hm h
    simp only [validateRALinkedStmt] at h; split at h
    · cases hC : pl.loc? cond with
      | none => rw [hC] at h; cases h
      | some _ =>
        rw [hC] at h; dsimp only at h
        cases h1 : consumeLinkedInsts _ cu re p with
        | err => rw [h1] at h; cases h
        | ok c1 r1 p1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : consumeBytesAt [0x0f, 0x84] c1 r1 p1 with
          | err => rw [h2] at h; cases h
          | ok c2 r2 p2 =>
            rw [h2] at h; dsimp only at h
            cases h3 : readRel32At c2 r2 p2 with
            | err => rw [h3] at h; cases h
            | ok c3 r3 p3 _ =>
              rw [h3] at h; dsimp only at h
              cases h4 : validateRALinkedStmt pl lt t c3 r3 p3 v with
              | err => rw [h4] at h; cases h
              | ok c4 r4 p4 _ =>
                rw [h4] at h; dsimp only at h
                cases h5 : consumeBytesAt [0xe9] c4 r4 p4 with
                | err => rw [h5] at h; cases h
                | ok c5 r5 p5 =>
                  rw [h5] at h; dsimp only at h
                  cases h6 : readRel32At c5 r5 p5 with
                  | err => rw [h6] at h; cases h
                  | ok c6 r6 p6 _ =>
                    rw [h6] at h; dsimp only at h; split at h
                    · cases h7 : validateRALinkedStmt pl lt e c6 r6 p6 v with
                      | err => rw [h7] at h; cases h
                      | ok c7 r7 p7 _ =>
                        rw [h7] at h; dsimp only at h; split at h
                        · simp only [ScanValRes.ok.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
                          have hm1 := tr_consumeLinkedInsts_cursor hm h1
                          have hm3 := (tr_cursorMatches_readRel32At (tr_cursorMatches_consumeAt hm1 h2).2.1 h3).2.1
                          have hm4 := iht hm3 h4
                          have hm6 := (tr_cursorMatches_readRel32At (tr_cursorMatches_consumeAt hm4 h5).2.1 h6).2.1
                          exact ihe hm6 h7
                        · cases h
                    · cases h
    · cases h
  | forLoop cnt it body ihb =>
    intro cu cu' re re' p p' v v' hm h
    simp only [validateRALinkedStmt] at h; split at h
    · cases hC : pl.loc? cnt with
      | none => rw [hC] at h; cases h
      | some _ =>
        rw [hC] at h
        cases hI : pl.loc? it with
        | none => rw [hI] at h; cases h
        | some lI =>
          rw [hI] at h; dsimp only at h
          cases lI with
          | const _ => cases h
          | reg _ | spill _ =>
            dsimp only at h
            cases h1 : consumeLinkedInsts _ cu re p with
            | err => rw [h1] at h; cases h
            | ok c1 r1 p1 =>
              rw [h1] at h; dsimp only at h; split at h
              · cases h2 : consumeLinkedInsts _ c1 r1 p1 with
                | err => rw [h2] at h; cases h
                | ok c2 r2 p2 =>
                  rw [h2] at h; dsimp only at h
                  cases h3 : consumeBytesAt [0x0f, 0x83] c2 r2 p2 with
                  | err => rw [h3] at h; cases h
                  | ok c3 r3 p3 =>
                    rw [h3] at h; dsimp only at h
                    cases h4 : readRel32At c3 r3 p3 with
                    | err => rw [h4] at h; cases h
                    | ok c4 r4 p4 _ =>
                      rw [h4] at h; dsimp only at h
                      cases h5 : validateRALinkedStmt pl lt body c4 r4 p4 _ with
                      | err => rw [h5] at h; cases h
                      | ok c5 r5 p5 _ =>
                        rw [h5] at h; dsimp only at h; split at h
                        · cases h6 : consumeLinkedInsts _ c5 r5 p5 with
                          | err => rw [h6] at h; cases h
                          | ok c6 r6 p6 =>
                            rw [h6] at h; dsimp only at h
                            cases h7 : consumeBytesAt [0xe9] c6 r6 p6 with
                            | err => rw [h7] at h; cases h
                            | ok c7 r7 p7 =>
                              rw [h7] at h; dsimp only at h
                              cases h8 : readRel32At c7 r7 p7 with
                              | err => rw [h8] at h; cases h
                              | ok c8 r8 p8 _ =>
                                rw [h8] at h; dsimp only at h; split at h
                                · simp only [ScanValRes.ok.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
                                  have hm1 := tr_consumeLinkedInsts_cursor hm h1
                                  have hm2 := tr_consumeLinkedInsts_cursor hm1 h2
                                  have hm4 := (tr_cursorMatches_readRel32At (tr_cursorMatches_consumeAt hm2 h3).2.1 h4).2.1
                                  have hm5 := ihb hm4 h5
                                  have hm6 := tr_consumeLinkedInsts_cursor hm5 h6
                                  exact (tr_cursorMatches_readRel32At (tr_cursorMatches_consumeAt hm6 h7).2.1 h8).2.1
                                · cases h
                        · cases h
              · cases h
    · cases h
  | pair s1 s2 ih1 ih2 =>
    intro cu cu' re re' p p' v v' hm h
    simp only [validateRALinkedStmt] at h
    cases h1 : validateRALinkedStmt pl lt s1 cu re p v with
    | err => rw [h1] at h; cases h
    | ok c1 r1 p1 v1 => rw [h1] at h; exact ih2 (ih1 hm h1) h

private theorem tr_bv64_sub_ofNat_sub_ofNat (x : BitVec 64) (a b : Nat) :
    x - BitVec.ofNat 64 a - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.sub_sub]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem tr_stackSlot_disjoint_of_diff (rsp0 : BitVec 64) {off1 off2 : Nat}
    (h1 : off1 + 8 < 2 ^ 64) (h2 : off2 + 8 < 2 ^ 64)
    (hsep : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    rangesDisjoint (rsp0 - BitVec.ofNat 64 off1) 8 (rsp0 - BitVec.ofNat 64 off2) 8 := by
  intro k1 k2 hk1 hk2 heq
  have hcancel : BitVec.ofNat 64 off2 + BitVec.ofNat 64 k1 =
      BitVec.ofNat 64 off1 + BitVec.ofNat 64 k2 := by
    have h1eq : (rsp0 - BitVec.ofNat 64 off1 + BitVec.ofNat 64 k1) +
        (BitVec.ofNat 64 off1 + BitVec.ofNat 64 off2) =
        rsp0 + (BitVec.ofNat 64 off2 + BitVec.ofNat 64 k1) := by
      have ha : (rsp0 - BitVec.ofNat 64 off1) + BitVec.ofNat 64 off1 = rsp0 := BitVec.sub_add_cancel _ _
      calc (rsp0 - BitVec.ofNat 64 off1 + BitVec.ofNat 64 k1) + (BitVec.ofNat 64 off1 + BitVec.ofNat 64 off2)
          = ((rsp0 - BitVec.ofNat 64 off1) + BitVec.ofNat 64 off1) + (BitVec.ofNat 64 off2 + BitVec.ofNat 64 k1) := by ac_rfl
        _ = rsp0 + (BitVec.ofNat 64 off2 + BitVec.ofNat 64 k1) := by rw [ha]
    have h2eq : (rsp0 - BitVec.ofNat 64 off2 + BitVec.ofNat 64 k2) +
        (BitVec.ofNat 64 off1 + BitVec.ofNat 64 off2) =
        rsp0 + (BitVec.ofNat 64 off1 + BitVec.ofNat 64 k2) := by
      have hb : (rsp0 - BitVec.ofNat 64 off2) + BitVec.ofNat 64 off2 = rsp0 := BitVec.sub_add_cancel _ _
      calc (rsp0 - BitVec.ofNat 64 off2 + BitVec.ofNat 64 k2) + (BitVec.ofNat 64 off1 + BitVec.ofNat 64 off2)
          = ((rsp0 - BitVec.ofNat 64 off2) + BitVec.ofNat 64 off2) + (BitVec.ofNat 64 off1 + BitVec.ofNat 64 k2) := by ac_rfl
        _ = rsp0 + (BitVec.ofNat 64 off1 + BitVec.ofNat 64 k2) := by rw [hb]
    have hsum : rsp0 + (BitVec.ofNat 64 off2 + BitVec.ofNat 64 k1) =
        rsp0 + (BitVec.ofNat 64 off1 + BitVec.ofNat 64 k2) := by
      rw [← h1eq, heq, h2eq]
    have hsub := congrArg (fun z => z - rsp0) hsum
    simpa [BitVec.add_comm, BitVec.add_sub_cancel] using hsub
  have hnat := congrArg BitVec.toNat hcancel
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

private theorem tr_writeStackSlot_outside_stack {rsp0 : BitVec 64} {stackLimit off : Nat}
    (hlim : stackLimit + 8 < 2 ^ 64) (hoff : off ≤ stackLimit)
    (mem : Mem) (val a : BitVec 64) (hout : ¬ inStackRegion rsp0 stackLimit a) :
    writeMem64Le mem (rsp0 - BitVec.ofNat 64 off) val a = mem a := by
  apply writeMem64Le_outside
  intro k hk heq
  subst heq
  exact hout (tr_stackSlot_in_stackRegion rsp0 hlim hoff k hk)

private theorem tr_stackSlot_in_callerFrame (rsp0 : BitVec 64) {callerStack off : Nat}
    (hcs : callerStack + 8 < 2 ^ 64) (hoff : off ≤ callerStack) (k : Nat) (hk : k < 8) :
    inAddrRange (rsp0 - BitVec.ofNat 64 callerStack) (callerStack + 8)
      (rsp0 - BitVec.ofNat 64 off + BitVec.ofNat 64 k) :=
  tr_stackSlot_in_stackRegion rsp0 hcs hoff k hk

private theorem tr_callerFrame_sub_stackRegion {rsp0 : BitVec 64} {callerStack stackLimit : Nat}
    (_hlim : stackLimit + 8 < 2 ^ 64) (hle : callerStack ≤ stackLimit) {a : BitVec 64}
    (hin : inAddrRange (rsp0 - BitVec.ofNat 64 callerStack) (callerStack + 8) a) :
    inStackRegion rsp0 stackLimit a := by
  rcases hin with ⟨off, hoff, rfl⟩
  refine ⟨stackLimit - callerStack + off, by omega, ?_⟩
  have hsum : BitVec.ofNat 64 callerStack + BitVec.ofNat 64 (stackLimit - callerStack) = BitVec.ofNat 64 stackLimit := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.add_sub_of_le hle]
  have hbase : rsp0 - BitVec.ofNat 64 callerStack =
      (rsp0 - BitVec.ofNat 64 stackLimit) + BitVec.ofNat 64 (stackLimit - callerStack) := by
    calc rsp0 - BitVec.ofNat 64 callerStack
        = (rsp0 - BitVec.ofNat 64 callerStack) - BitVec.ofNat 64 (stackLimit - callerStack) +
            BitVec.ofNat 64 (stackLimit - callerStack) := by rw [BitVec.sub_add_cancel]
      _ = rsp0 - (BitVec.ofNat 64 callerStack + BitVec.ofNat 64 (stackLimit - callerStack)) +
            BitVec.ofNat 64 (stackLimit - callerStack) := by rw [BitVec.sub_sub]
      _ = (rsp0 - BitVec.ofNat 64 stackLimit) + BitVec.ofNat 64 (stackLimit - callerStack) := by rw [hsum]
  rw [hbase, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem tr_wfRALinkedPlan_unpack {plan : RALinkedPlan} {prog : StoreWorldProg}
    (hwf : wfRALinkedPlan plan prog = true) :
    plan.numSlots = prog.numSlots ∧
    plan.slotLocs.length = plan.numSlots ∧
    plan.argCount ≤ 4 ∧
    plan.argCount ≤ plan.numSlots ∧
    prog.retSlot < plan.numSlots ∧
    listNoDup plan.savedRegs = true ∧
    (∀ r ∈ plan.savedRegs, isSavedAllocGpr r = true) ∧
    plan.frameBytes ≤ 32768 ∧
    plan.frameBytes % 8 = 0 ∧
    (∀ s loc, plan.loc? s = some loc → wfRALinkedSlotLoc plan.savedRegs plan.frameBytes loc = true) ∧
    (raStmtHasCall prog.body = true → raPlanCallerStack plan % 16 = 8) := by
  unfold wfRALinkedPlan at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, ?_⟩
  · intro s loc hloc; exact h10 loc (List.mem_of_getElem? hloc)
  · intro hcall; simp only [hcall, ↓reduceIte, beq_iff_eq] at h11; exact h11

private theorem tr_isSavedAllocGpr_props {r : Gpr} (h : isSavedAllocGpr r = true) :
    r.isAllocatable = true ∧ r.isCalleeSaved = true ∧ r ≠ .rsp ∧ r ≠ .rbp ∧
    r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .rdi ∧ r ≠ .rsi := by
  cases r <;> simp_all [isSavedAllocGpr, Gpr.isAllocatable, Gpr.isCalleeSaved]

private theorem tr_allocatable_ne_scratch_arg {r : Gpr} (h : r.isAllocatable = true) :
    r ≠ .rsp ∧ r ≠ .rbp ∧ r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .rdi ∧ r ≠ .rsi := by
  cases r <;> simp_all [Gpr.isAllocatable]

private theorem tr_nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l u : List α}, l.Nodup → (∀ x ∈ l, x ∈ u) → l.length ≤ u.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, u, hnd, hsub => by
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
    have ha : a ∈ u := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ u.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnot (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := tr_nodup_length_le_of_subset hnd' hsub'
    have her : (u.erase a).length + 1 = u.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < u.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]; omega

private theorem tr_savedRegs_len_le5 {rs : List Gpr}
    (hnd : listNoDup rs = true) (hall : ∀ r ∈ rs, isSavedAllocGpr r = true) :
    rs.length ≤ 5 := by
  have hsub : ∀ x ∈ rs, x ∈ [Gpr.rbx, Gpr.r12, Gpr.r13, Gpr.r14, Gpr.r15] := by
    intro x hx; have hs := hall x hx; cases x <;> simp_all [isSavedAllocGpr]
  have hnodup : ∀ (l : List Gpr), listNoDup l = true → l.Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a as ih =>
      intro h; simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih h.2⟩
      have hc : as.contains a = true := List.contains_iff_mem.mpr hmem
      rw [hc] at h; exact Bool.noConfusion h.1
  exact tr_nodup_length_le_of_subset (hnodup rs hnd) hsub

private theorem tr_wfPlan_callerStack_le (plan : RALinkedPlan) (prog : StoreWorldProg)
    (hwf : wfRALinkedPlan plan prog = true) :
    raPlanCallerStack plan ≤ 32816 := by
  obtain ⟨_, _, _, _, _, hnd, hall, hfb, _, _, _⟩ := tr_wfRALinkedPlan_unpack hwf
  have hlen := tr_savedRegs_len_le5 hnd hall
  unfold raPlanCallerStack; split <;> omega

private theorem tr_zeroExtend_truncate_eq {imm : BitVec 64} (hlt : imm.toNat < 2 ^ 31) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 imm) = imm := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem tr_signExtend_bv8_ofNat_lt128 (n : Nat) (hlt : n < 128) :
    BitVec.signExtend 64 (BitVec.ofNat 8 n) = BitVec.ofNat 64 n := by
  have hb : (BitVec.ofNat 8 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmsb : (BitVec.ofNat 8 n).msb = false := by
    rw [BitVec.msb_eq_decide, hb]; exact decide_eq_false (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth, hb, BitVec.toNat_ofNat]

private theorem tr_signExtend_bv32_ofNat_lt2p31 (n : Nat) (hlt : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have hb : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmsb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide, hb]; exact decide_eq_false (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth, hb, BitVec.toNat_ofNat]

private theorem tr_wfLinkedInst_loadSpillInst (dst : Gpr) (d : Nat)
    (h8 : 8 ≤ d) (hmax : d ≤ 32768) (hmod : d % 8 = 0) :
    wfLinkedInst (loadSpillInst dst d) := by
  unfold loadSpillInst; split
  · rename_i h120
    have hu8 : (UInt8.ofNat d).toNat = d := by
      change (BitVec.ofNat 8 d).toNat = d
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega⟩
  · split
    · trivial
    · rename_i hgt hne
      have hne128 : d ≠ 128 := fun h => by subst h; simp at hne
      exact ⟨by omega, hmax, hmod⟩

private theorem tr_stepRANonCall_loadSpillInst (readable writable : List MemRange)
    (dst : Gpr) (hdst : dst ≠ .rsp) (d : Nat)
    (h8 : 8 ≤ d) (hmax : d ≤ 32768) (hmod : d % 8 = 0)
    (st : RALinkedState) (nextPc : Nat) :
    stepRANonCall readable writable (loadSpillInst dst d) st nextPc =
    some { st with regs := updateReg st.regs dst (readMem64Le st.mem (st.regs .rbp - BitVec.ofNat 64 d)), pc := nextPc } := by
  have hne : (dst == .rsp) = false := beq_false_of_ne hdst
  unfold loadSpillInst; split
  · rename_i h120
    have hu8 : (UInt8.ofNat d).toNat = d := by
      change (BitVec.ofNat 8 d).toNat = d
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [stepRANonCall, hne, hu8]
  · split
    · rename_i _ h128; have heq : d = 128 := eq_of_beq h128; subst heq; simp [stepRANonCall, hne]
    · simp [stepRANonCall, hne]

private theorem tr_raNonCallStepEvents_loadSpillInst (cfg : ProtectedEventConfig)
    (dst : Gpr) (d : Nat) (hmax : d ≤ 32768) (st : RALinkedState) :
    raNonCallStepEvents cfg (loadSpillInst dst d) st =
    protectedReadEvents cfg.protectedRegions (st.regs .rbp - BitVec.ofNat 64 d) 8 := by
  unfold loadSpillInst; split
  · rename_i h120
    have hu8 : (UInt8.ofNat d).toNat = d := by
      change (BitVec.ofNat 8 d).toNat = d
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [raNonCallStepEvents, hu8]
  · split
    · rename_i _ h128; have heq : d = 128 := eq_of_beq h128; subst heq; rfl
    · rfl

private theorem tr_wfLinkedInst_storeSpillInst (d : Nat) (src : Gpr)
    (h8 : 8 ≤ d) (hmax : d ≤ 32768) (hmod : d % 8 = 0) :
    wfLinkedInst (storeSpillInst d src) := by
  unfold storeSpillInst; split
  · rename_i h120
    have hu8 : (UInt8.ofNat d).toNat = d := by
      change (BitVec.ofNat 8 d).toNat = d
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega⟩
  · split
    · trivial
    · rename_i hgt hne
      have hne128 : d ≠ 128 := fun h => by subst h; simp at hne
      exact ⟨by omega, hmax, hmod⟩

private theorem tr_stepRANonCall_storeSpillInst (readable writable : List MemRange)
    (d : Nat) (src : Gpr) (h8 : 8 ≤ d) (hmax : d ≤ 32768) (hmod : d % 8 = 0)
    (st : RALinkedState) (nextPc : Nat) :
    stepRANonCall readable writable (storeSpillInst d src) st nextPc =
    some { st with mem := writeMem64Le st.mem (st.regs .rbp - BitVec.ofNat 64 d) (st.regs src), pc := nextPc } := by
  unfold storeSpillInst; split
  · rename_i h120
    have hu8 : (UInt8.ofNat d).toNat = d := by
      change (BitVec.ofNat 8 d).toNat = d
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [stepRANonCall, hu8]
  · split
    · rename_i _ h128; have heq : d = 128 := eq_of_beq h128; subst heq; simp [stepRANonCall]
    · simp [stepRANonCall]

private theorem tr_raNonCallStepEvents_storeSpillInst (cfg : ProtectedEventConfig)
    (d : Nat) (src : Gpr) (hmax : d ≤ 32768) (st : RALinkedState) :
    raNonCallStepEvents cfg (storeSpillInst d src) st =
    protectedWriteEvents cfg.protectedRegions (st.regs .rbp - BitVec.ofNat 64 d) 8 (st.regs src) := by
  unfold storeSpillInst; split
  · rename_i h120
    have hu8 : (UInt8.ofNat d).toNat = d := by
      change (BitVec.ofNat 8 d).toNat = d
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [raNonCallStepEvents, hu8]
  · split
    · rename_i _ h128; have heq : d = 128 := eq_of_beq h128; subst heq; rfl
    · rfl

private theorem tr_wfLinkedInst_subRspInst (frameBytes : Nat) :
    wfLinkedInst (subRspInst frameBytes) := by
  unfold subRspInst; split <;> trivial

private theorem tr_wfLinkedInst_addRspInst (frameBytes : Nat) :
    wfLinkedInst (addRspInst frameBytes) := by
  unfold addRspInst; split <;> trivial

private theorem tr_stepRANonCall_subRspInst (readable writable : List MemRange)
    (frameBytes : Nat) (hfbLe : frameBytes ≤ 32768) (st : RALinkedState) (nextPc : Nat) :
    stepRANonCall readable writable (subRspInst frameBytes) st nextPc =
    some { st with
      regs := updateReg st.regs .rsp (st.regs .rsp - BitVec.ofNat 64 frameBytes)
      pc := nextPc
      stackDepth := st.stackDepth + frameBytes
      peakStack := Nat.max st.peakStack (st.stackDepth + frameBytes) } := by
  unfold subRspInst; split
  · rename_i hle
    have hlt : frameBytes < 128 := by omega
    have hnat : (BitVec.ofNat 8 frameBytes).toNat = frameBytes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [stepRANonCall, evalAluOp, hnat, hlt, tr_signExtend_bv8_ofNat_lt128 frameBytes hlt]
  · have hlt : frameBytes < 2 ^ 31 := by omega
    have hnat : (BitVec.ofNat 32 frameBytes).toNat = frameBytes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [stepRANonCall, evalAluOp, hnat, hlt, tr_signExtend_bv32_ofNat_lt2p31 frameBytes hlt]

private theorem tr_stepRANonCall_addRspInst (readable writable : List MemRange)
    (frameBytes : Nat) (hfbLe : frameBytes ≤ 32768) (st : RALinkedState) (nextPc : Nat)
    (hge : st.stackDepth ≥ frameBytes) :
    stepRANonCall readable writable (addRspInst frameBytes) st nextPc =
    some { st with
      regs := updateReg st.regs .rsp (st.regs .rsp + BitVec.ofNat 64 frameBytes)
      pc := nextPc
      stackDepth := st.stackDepth - frameBytes } := by
  unfold addRspInst; split
  · rename_i hle
    have hlt : frameBytes < 128 := by omega
    have hnat : (BitVec.ofNat 8 frameBytes).toNat = frameBytes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [stepRANonCall, evalAluOp, hnat, hlt, hge, tr_signExtend_bv8_ofNat_lt128 frameBytes hlt]
  · have hlt : frameBytes < 2 ^ 31 := by omega
    have hnat : (BitVec.ofNat 32 frameBytes).toNat = frameBytes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [stepRANonCall, evalAluOp, hnat, hlt, hge, tr_signExtend_bv32_ofNat_lt2p31 frameBytes hlt]

private theorem tr_raNonCallStepEvents_subRspInst (cfg : ProtectedEventConfig)
    (frameBytes : Nat) (st : RALinkedState) :
    raNonCallStepEvents cfg (subRspInst frameBytes) st = [] := by
  unfold subRspInst; split <;> rfl

private theorem tr_raNonCallStepEvents_addRspInst (cfg : ProtectedEventConfig)
    (frameBytes : Nat) (st : RALinkedState) :
    raNonCallStepEvents cfg (addRspInst frameBytes) st = [] := by
  unfold addRspInst; split <;> rfl

/-! ### Section 4B: Slim Trace Relation (`RATraceRel`) & Primitive Logged Execution Lemmas -/

/-- Slimmed-down body simulation relation tracking ONLY what is required for instruction-derived
trace simulation (`pc`, `rsp`, `stackDepth`, `rbp`, `slotsMatch`, `heapAgree`). Full `LinkedPost`
and `raCallerStepBound` are inherited automatically via halting determinism from
`X86_64RegAllocLinkedSem.validateRALinked_sound`! -/
private structure RATraceRel (plan : RALinkedPlan) (init : MemAbiInitState) (stackLimit : Nat)
    (pc : Nat) (valid : List Nat) (env : SlotEnv) (w : World) (st : RALinkedState) : Prop where
  notHalted : st.halted = false
  pcEq : st.pc = pc
  rspEq : st.regs .rsp = init.rsp0 - BitVec.ofNat 64 (raPlanCallerStack plan)
  stackDepthEq : st.stackDepth = raPlanCallerStack plan
  rbpEq : if plan.frameBytes > 0
          then st.regs .rbp = init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8)
          else st.regs .rbp = init.rbp0
  slotsMatch :
    ∀ s ∈ valid,
      match plan.loc? s with
      | some (.reg r) => st.regs r = env s
      | some (.spill d) =>
        readMem64Le st.mem (st.regs .rbp - BitVec.ofNat 64 d) = env s
      | some (.const imm) => imm = env s
      | none => False
  heapAgree :
    ∀ a : BitVec 64, ¬ inStackRegion init.rsp0 stackLimit a → st.mem a = w.mem a

private theorem tr_exec_single_nonCall {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {inst : LinkedX86Inst} {st st' : RALinkedState}
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeBytesAt (encodeLinkedInst inst) cur rest pc = .ok c1 r1 pc1)
    (hwf : wfLinkedInst inst)
    (hrun : st.halted = false) (hpc : st.pc = pc)
    (hstep : stepRANonCall readable writable inst st pc1 = some st') :
    StepRALinkedWithEvents cfg image callees readable writable havoc
      (raNonCallStepEvents cfg inst st) st st' ∧ CursorMatches image c1 r1 pc1 := by
  obtain ⟨hb, hm1, hpc1, _⟩ := tr_cursorMatches_consumeAt hm hcon
  have hdec : decodeLinkedAt image st.pc = some (inst, pc1) := by
    rw [hpc, hpc1]
    exact decodeLinkedAt_of_hasBytesAt image pc inst hwf hb
  exact ⟨StepRALinkedWithEvents.nonCall st st' inst pc1 hrun hdec hstep, hm1⟩

private theorem tr_exec_single_nonCall_nil {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {inst : LinkedX86Inst} {st st' : RALinkedState}
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeBytesAt (encodeLinkedInst inst) cur rest pc = .ok c1 r1 pc1)
    (hwf : wfLinkedInst inst)
    (hrun : st.halted = false) (hpc : st.pc = pc)
    (hstep : stepRANonCall readable writable inst st pc1 = some st')
    (hev : raNonCallStepEvents cfg inst st = []) :
    StepRALinkedWithEvents cfg image callees readable writable havoc [] st st' ∧
    CursorMatches image c1 r1 pc1 := by
  obtain ⟨hs, hm1⟩ := tr_exec_single_nonCall (cfg := cfg) (callees := callees)
    (readable := readable) (writable := writable) (havoc := havoc) hm hcon hwf hrun hpc hstep
  rw [hev] at hs
  exact ⟨hs, hm1⟩

private theorem tr_exec_emitMovImmInsts {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {dst : Gpr} {imm : BitVec 64} {st : RALinkedState}
    (hdst : dst ≠ .rsp)
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts (emitMovImmInsts dst imm) cur rest pc = .ok c1 r1 pc1)
    (hrun : st.halted = false) (hpc : st.pc = pc) :
    ∃ (f' : X86Flags),
      ExecRALinkedWithEvents cfg image callees readable writable havoc 1 [] st
        { st with regs := updateReg st.regs dst imm, flags := f', pc := pc1 } ∧
      CursorMatches image c1 r1 pc1 := by
  have hne : (dst == .rsp) = false := beq_false_of_ne hdst
  unfold emitMovImmInsts at hcon
  split at hcon
  · rename_i hz
    have himm : imm = 0#64 := eq_of_beq hz; subst himm
    simp only [consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (.base (.xorSelf32 dst))) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs dst 0#64, flags := flagsOfTest 0#64, pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, hne]) rfl
      exact ⟨flagsOfTest 0#64, .single hstep, hm1⟩
  · split at hcon
    · rename_i hlt
      simp only [consumeLinkedInsts] at hcon
      cases hc : consumeBytesAt (encodeLinkedInst (.base (.movImm32Z dst (BitVec.truncate 32 imm)))) cur rest pc with
      | err => rw [hc] at hcon; cases hcon
      | ok ca ra pca =>
        rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
        obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
          (readable := readable) (writable := writable) (havoc := havoc)
          (st' := { st with regs := updateReg st.regs dst imm, pc := pca })
          hm hc trivial hrun hpc (by simp [stepRANonCall, hne, tr_zeroExtend_truncate_eq hlt]) rfl
        exact ⟨st.flags, .single hstep, hm1⟩
    · simp only [consumeLinkedInsts] at hcon
      cases hc : consumeBytesAt (encodeLinkedInst (.base (.movImm64 dst imm))) cur rest pc with
      | err => rw [hc] at hcon; cases hcon
      | ok ca ra pca =>
        rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
        obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
          (readable := readable) (writable := writable) (havoc := havoc)
          (st' := { st with regs := updateReg st.regs dst imm, pc := pca })
          hm hc trivial hrun hpc (by simp [stepRANonCall, hne]) rfl
        exact ⟨st.flags, .single hstep, hm1⟩

private theorem tr_exec_loadLocToRegInsts {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {plan : RALinkedPlan} {prog : StoreWorldProg} {init : MemAbiInitState} {stackLimit : Nat}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {valid : List Nat} {env : SlotEnv} {w : World} {st : RALinkedState}
    {dst : Gpr} {s : Nat} {loc : RALinkedSlotLoc}
    (hwfPlan : wfRALinkedPlan plan prog = true)
    (hlim : stackLimit + 8 < 2 ^ 64)
    (hfit : raPlanCallerStack plan ≤ stackLimit)
    (hstkDisj : ProtectedRegionsDisjointFromStack cfg.protectedRegions init.rsp0 stackLimit)
    (hdst : dst ≠ .rsp)
    (hs : s ∈ valid) (hloc : plan.loc? s = some loc)
    (hrel : RATraceRel plan init stackLimit pc valid env w st)
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts (loadLocToRegInsts dst loc) cur rest pc = .ok c1 r1 pc1) :
    ∃ (n : Nat) (f' : X86Flags),
      ExecRALinkedWithEvents cfg image callees readable writable havoc n [] st
        { st with regs := updateReg st.regs dst (env s), flags := f', pc := pc1 } ∧
      CursorMatches image c1 r1 pc1 := by
  have hne : (dst == .rsp) = false := beq_false_of_ne hdst
  have hsm := hrel.slotsMatch s hs
  rw [hloc] at hsm
  have hwfLoc := (tr_wfRALinkedPlan_unpack hwfPlan).2.2.2.2.2.2.2.2.2.1 s loc hloc
  cases loc with
  | reg r =>
    dsimp only at hsm
    unfold loadLocToRegInsts at hcon
    by_cases heq : dst = r
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, consumeLinkedInsts, ScanResPc.ok.injEq] at hcon
      rcases hcon with ⟨rfl, rfl, rfl⟩
      have hupd : updateReg st.regs dst (env s) = st.regs := by
        funext g; unfold updateReg
        by_cases hg : g = dst
        · subst hg; simp [hsm]
        · simp [beq_false_of_ne hg]
      refine ⟨0, st.flags, ?_, hm⟩
      have hstEq : { st with regs := updateReg st.regs dst (env s), flags := st.flags, pc := pc } = st := by
        rw [hupd, ← hrel.pcEq]
      rw [hstEq]; exact .refl st
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, consumeLinkedInsts] at hcon
      cases hc : consumeBytesAt (encodeLinkedInst (.base (.movRR dst r))) cur rest pc with
      | err => rw [hc] at hcon; cases hcon
      | ok ca ra pca =>
        rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
        obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
          (readable := readable) (writable := writable) (havoc := havoc)
          (st' := { st with regs := updateReg st.regs dst (env s), pc := pca })
          hm hc trivial hrel.notHalted hrel.pcEq (by simp [stepRANonCall, hne, hsm]) rfl
        exact ⟨1, st.flags, .single hstep, hm1⟩
  | spill d =>
    dsimp only at hsm
    simp only [wfRALinkedSlotLoc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwfLoc
    rcases hwfLoc with ⟨⟨⟨hd8, hdfb⟩, hdmod⟩, hdmax⟩
    simp only [loadLocToRegInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (loadSpillInst dst d)) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      have hwfI := tr_wfLinkedInst_loadSpillInst dst d hd8 hdmax hdmod
      have hstEq := tr_stepRANonCall_loadSpillInst readable writable dst hdst d hd8 hdmax hdmod st pca
      rw [hsm] at hstEq
      have hfbPos : plan.frameBytes > 0 := by omega
      have hrbp : st.regs .rbp = init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8) := by
        have hr := hrel.rbpEq; simp only [hfbPos, ↓reduceIte] at hr; exact hr
      have haddr : st.regs .rbp - BitVec.ofNat 64 d =
          init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8 + d) := by
        rw [hrbp, tr_bv64_sub_ofNat_sub_ofNat]
      have hoffLe : 8 * plan.savedRegs.length + 8 + d ≤ stackLimit := by
        unfold raPlanCallerStack at hfit; simp only [hfbPos, ↓reduceIte] at hfit; omega
      have hevNil : raNonCallStepEvents cfg (loadSpillInst dst d) st = [] := by
        rw [tr_raNonCallStepEvents_loadSpillInst cfg dst d hdmax st, haddr]
        exact tr_protectedReadEvents_stackSlot_nil hlim hoffLe hstkDisj
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs dst (env s), pc := pca })
        hm hc hwfI hrel.notHalted hrel.pcEq hstEq hevNil
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | const imm =>
    dsimp only at hsm; subst hsm
    obtain ⟨f', hex, hm1⟩ := tr_exec_emitMovImmInsts (cfg := cfg) (callees := callees)
      (readable := readable) (writable := writable) (havoc := havoc) hdst hm hcon hrel.notHalted hrel.pcEq
    exact ⟨1, f', hex, hm1⟩

private theorem tr_raTraceRel_update_scratch {plan : RALinkedPlan} {prog : StoreWorldProg}
    {init : MemAbiInitState} {stackLimit pc pc' : Nat}
    {valid : List Nat} {env : SlotEnv} {w : World} {st : RALinkedState}
    {g : Gpr} {val : BitVec 64} {f' : X86Flags}
    (hwfPlan : wfRALinkedPlan plan prog = true)
    (hg : g.isAllocatable = false ∧ g ≠ .rsp ∧ g ≠ .rbp)
    (hrel : RATraceRel plan init stackLimit pc valid env w st) :
    RATraceRel plan init stackLimit pc' valid env w
      { st with regs := updateReg st.regs g val, flags := f', pc := pc' } := by
  have hwfU := tr_wfRALinkedPlan_unpack hwfPlan
  refine {
    notHalted := hrel.notHalted
    pcEq := rfl
    rspEq := by simp [updateReg_ne _ _ (Ne.symm hg.2.1), hrel.rspEq]
    stackDepthEq := hrel.stackDepthEq
    rbpEq := by
      have hne : Gpr.rbp ≠ g := Ne.symm hg.2.2
      simp only [updateReg_ne _ _ hne]; exact hrel.rbpEq
    slotsMatch := by
      intro s hs
      have hsm := hrel.slotsMatch s hs
      cases hloc : plan.loc? s with
      | none => rw [hloc] at hsm; exact hsm
      | some loc =>
        rw [hloc] at hsm
        have hwl := hwfU.2.2.2.2.2.2.2.2.2.1 s loc hloc
        cases loc with
        | reg r =>
          simp only [wfRALinkedSlotLoc, Bool.and_eq_true] at hwl
          have hne : r ≠ g := fun heq => by subst heq; rw [hg.1] at hwl; exact Bool.noConfusion hwl.1
          simpa [updateReg_ne _ _ hne] using hsm
        | spill d =>
          have hne : Gpr.rbp ≠ g := Ne.symm hg.2.2
          simpa [updateReg_ne _ _ hne] using hsm
        | const _ => exact hsm
    heapAgree := hrel.heapAgree
  }

private theorem tr_raTraceRel_subset_valid {plan init stackLimit pc v1 v2 env w st}
    (hsub : ∀ s ∈ v1, s ∈ v2)
    (hrel : RATraceRel plan init stackLimit pc v2 env w st) :
    RATraceRel plan init stackLimit pc v1 env w st :=
  { hrel with slotsMatch := fun s hs => hrel.slotsMatch s (hsub s hs) }

private theorem tr_raTraceRel_write_reg {plan : RALinkedPlan} {prog : StoreWorldProg}
    {init : MemAbiInitState} {stackLimit pc pc' : Nat}
    {valid : List Nat} {env : SlotEnv} {w : World} {st : RALinkedState}
    {dst : Nat} {r : Gpr} {val : BitVec 64} {f' : X86Flags}
    (hwfPlan : wfRALinkedPlan plan prog = true)
    (hloc : plan.loc? dst = some (.reg r))
    (hrel : RATraceRel plan init stackLimit pc valid env w st) :
    RATraceRel plan init stackLimit pc' (addUniqueNat dst (evictSameLoc plan dst valid))
      (updateSlot env dst val) w
      { st with regs := updateReg st.regs r val, flags := f', pc := pc' } := by
  have hwfU := tr_wfRALinkedPlan_unpack hwfPlan
  have hwl := hwfU.2.2.2.2.2.2.2.2.2.1 dst (.reg r) hloc
  simp only [wfRALinkedSlotLoc, Bool.and_eq_true] at hwl
  have hprops := tr_allocatable_ne_scratch_arg hwl.1
  refine {
    notHalted := hrel.notHalted
    pcEq := rfl
    rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hprops.1)]; exact hrel.rspEq
    stackDepthEq := hrel.stackDepthEq
    rbpEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hprops.2.1)]; exact hrel.rbpEq
    slotsMatch := by
      intro s hs
      rcases tr_mem_addUniqueNat.mp hs with rfl | hev
      · rw [hloc]; simp [updateSlot]
      · rcases (tr_mem_evictSameLoc hloc).mp hev with ⟨hsV, sLoc, hsLoc, hdiff⟩
        have hsm := hrel.slotsMatch s hsV; rw [hsLoc] at hsm ⊢
        have hneS : s ≠ dst := by
          intro heq; subst heq; rw [hloc] at hsLoc; injection hsLoc with h; subst h
          simp [RALinkedSlotLoc.samePhysicalLoc] at hdiff
        simp only [updateSlot, beq_false_of_ne hneS, Bool.false_eq_true, ↓reduceIte]
        cases sLoc with
        | reg rs =>
          dsimp only at hsm ⊢
          have hneR : rs ≠ r := fun heq => by subst heq; simp [RALinkedSlotLoc.samePhysicalLoc] at hdiff
          rw [updateReg_ne _ _ hneR]; exact hsm
        | spill _ =>
          dsimp only at hsm ⊢
          rw [updateReg_ne _ _ (Ne.symm hprops.2.1)]; exact hsm
        | const _ => exact hsm
    heapAgree := hrel.heapAgree
  }

private theorem tr_exec_storeRegToLocInsts {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {plan : RALinkedPlan} {prog : StoreWorldProg} {init : MemAbiInitState} {stackLimit : Nat}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {valid : List Nat} {env : SlotEnv} {w : World} {st : RALinkedState}
    {src : Gpr} {dst : Nat} {loc : RALinkedSlotLoc} {stInsts : List LinkedX86Inst}
    {val : BitVec 64}
    (hwfPlan : wfRALinkedPlan plan prog = true)
    (hlim : stackLimit + 8 < 2 ^ 64)
    (hfit : raPlanCallerStack plan ≤ stackLimit)
    (hstkDisj : ProtectedRegionsDisjointFromStack cfg.protectedRegions init.rsp0 stackLimit)
    (hsrc : src.isAllocatable = false ∧ src ≠ .rsp ∧ src ≠ .rbp)
    (hsrcVal : st.regs src = val)
    (hloc : plan.loc? dst = some loc)
    (hstI : storeRegToLocInsts src loc = some stInsts)
    (hrel : RATraceRel plan init stackLimit pc valid env w st)
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts stInsts cur rest pc = .ok c1 r1 pc1) :
    ∃ (n : Nat) (st' : RALinkedState),
      ExecRALinkedWithEvents cfg image callees readable writable havoc n [] st st' ∧
      (∀ g : Gpr, g.isAllocatable = false → g ≠ .rsp → g ≠ .rbp → st'.regs g = st.regs g) ∧
      RATraceRel plan init stackLimit pc1 (addUniqueNat dst (evictSameLoc plan dst valid))
        (updateSlot env dst val) w st' ∧
      CursorMatches image c1 r1 pc1 := by
  have hwfU := tr_wfRALinkedPlan_unpack hwfPlan
  have hwl := hwfU.2.2.2.2.2.2.2.2.2.1 dst loc hloc
  have hcallerLe := tr_wfPlan_callerStack_le plan prog hwfPlan
  cases loc with
  | const _ => simp [storeRegToLocInsts] at hstI
  | reg r =>
    simp only [wfRALinkedSlotLoc, Bool.and_eq_true] at hwl
    have hprops := tr_allocatable_ne_scratch_arg hwl.1
    have hneSrc : r ≠ src := fun heq => by subst heq; rw [hsrc.1] at hwl; exact Bool.noConfusion hwl.1
    simp only [storeRegToLocInsts, beq_false_of_ne hneSrc, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at hstI
    subst hstI
    simp only [consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (.base (.movRR r src))) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      have hneRsp : (r == .rsp) = false := beq_false_of_ne hprops.1
      let st1 : RALinkedState := { st with regs := updateReg st.regs r val, pc := pca }
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc) (st' := st1)
        hm hc trivial hrel.notHalted hrel.pcEq (by simp [stepRANonCall, hneRsp, hsrcVal, st1]) rfl
      refine ⟨1, st1, .single hstep, ?_, tr_raTraceRel_write_reg hwfPlan hloc hrel, hm1⟩
      intro g hg _ _
      have hneG : g ≠ r := fun heq => by subst heq; rw [hwl.1] at hg; cases hg
      exact updateReg_ne st.regs val hneG
  | spill d =>
    simp only [wfRALinkedSlotLoc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwl
    rcases hwl with ⟨⟨⟨hd8, hdfb⟩, hdmod⟩, hdmax⟩
    simp only [storeRegToLocInsts, Option.some.injEq] at hstI; subst hstI
    simp only [consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (storeSpillInst d src)) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      have hwfI := tr_wfLinkedInst_storeSpillInst d src hd8 hdmax hdmod
      let st1 : RALinkedState := { st with mem := writeMem64Le st.mem (st.regs .rbp - BitVec.ofNat 64 d) val, pc := pca }
      have hstEq := tr_stepRANonCall_storeSpillInst readable writable d src hd8 hdmax hdmod st pca
      rw [hsrcVal] at hstEq
      have hfbPos : plan.frameBytes > 0 := by omega
      have hrbp : st.regs .rbp = init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8) := by
        have hr := hrel.rbpEq; simp only [hfbPos, ↓reduceIte] at hr; exact hr
      have haddr : st.regs .rbp - BitVec.ofNat 64 d =
          init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8 + d) := by
        rw [hrbp, tr_bv64_sub_ofNat_sub_ofNat]
      have hoffLe : 8 * plan.savedRegs.length + 8 + d ≤ raPlanCallerStack plan := by
        unfold raPlanCallerStack; simp only [hfbPos, ↓reduceIte]; omega
      have hevNil : raNonCallStepEvents cfg (storeSpillInst d src) st = [] := by
        rw [tr_raNonCallStepEvents_storeSpillInst cfg d src hdmax st, haddr]
        exact tr_protectedWriteEvents_stackSlot_nil hlim (by omega) _ hstkDisj
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc) (st' := st1)
        hm hc hwfI hrel.notHalted hrel.pcEq hstEq hevNil
      refine ⟨1, st1, .single hstep, fun _ _ _ _ => rfl, ?_, hm1⟩
      refine {
        notHalted := hrel.notHalted
        pcEq := rfl
        rspEq := hrel.rspEq
        stackDepthEq := hrel.stackDepthEq
        rbpEq := hrel.rbpEq
        slotsMatch := by
          intro s hs
          rcases tr_mem_addUniqueNat.mp hs with rfl | hev
          · rw [hloc]; dsimp only [st1]; simp [readMem64Le_writeMem64Le_eq, updateSlot]
          · rcases (tr_mem_evictSameLoc hloc).mp hev with ⟨hsV, sLoc, hsLoc, hdiff⟩
            have hsm := hrel.slotsMatch s hsV; rw [hsLoc] at hsm ⊢; dsimp only [st1] at hsm ⊢
            have hneS : s ≠ dst := by
              intro heq; subst heq; rw [hloc] at hsLoc; injection hsLoc with h; subst h
              simp [RALinkedSlotLoc.samePhysicalLoc] at hdiff
            simp only [updateSlot, beq_false_of_ne hneS, Bool.false_eq_true, ↓reduceIte]
            cases sLoc with
            | reg _ => exact hsm
            | spill ds =>
              dsimp only [st1] at hsm ⊢
              have hws := hwfU.2.2.2.2.2.2.2.2.2.1 s (.spill ds) hsLoc
              simp only [wfRALinkedSlotLoc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hws
              have hneD : ds ≠ d := fun heq => by subst heq; simp [RALinkedSlotLoc.samePhysicalLoc] at hdiff
              have hsep : 8 * plan.savedRegs.length + 8 + ds + 8 ≤
                  8 * plan.savedRegs.length + 8 + d ∨
                  8 * plan.savedRegs.length + 8 + d + 8 ≤
                  8 * plan.savedRegs.length + 8 + ds := by omega
              have haddrS : st.regs .rbp - BitVec.ofNat 64 ds =
                  init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8 + ds) := by
                rw [hrbp, tr_bv64_sub_ofNat_sub_ofNat]
              rw [haddr, haddrS]
              have hdisj := tr_stackSlot_disjoint_of_diff init.rsp0
                (off1 := 8 * plan.savedRegs.length + 8 + ds)
                (off2 := 8 * plan.savedRegs.length + 8 + d) (by omega) (by omega) hsep
              rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdisj, ← haddrS]
              exact hsm
            | const _ => exact hsm
        heapAgree := by
          intro a hout; dsimp only [st1]
          rw [haddr, tr_writeStackSlot_outside_stack hlim (by omega) st.mem val a hout]
          exact hrel.heapAgree a hout
      }

private theorem tr_evalCond_slt (a b : BitVec 64) :
    evalCond .slt (flagsOfSub a b) = BitVec.slt a b := by
  unfold evalCond flagsOfSub BitVec.slt
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.msb_eq_decide]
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
      rw [hm]; simp [show 2 ^ 63 ≤ 2 ^ 64 + a.toNat - b.toNat by omega, hlt]
    · have hm : (2 ^ 64 + a.toNat - b.toNat) % 2 ^ 64 = a.toNat - b.toNat := by
        have : 2 ^ 64 + a.toNat - b.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm]; simp [show ¬ (2 ^ 63 ≤ a.toNat - b.toNat) by omega]; omega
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
      rw [hm]; simp [show 2 ^ 63 ≤ 2 ^ 64 + a.toNat - b.toNat by omega, hlt]
    · have hm : (2 ^ 64 + a.toNat - b.toNat) % 2 ^ 64 = a.toNat - b.toNat := by
        have : 2 ^ 64 + a.toNat - b.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm]; simp [show ¬ (2 ^ 63 ≤ a.toNat - b.toNat) by omega]; omega

private theorem tr_evalCond_sle (a b : BitVec 64) :
    evalCond .sle (flagsOfSub a b) = BitVec.sle a b := by
  have hslt := tr_evalCond_slt a b
  simp only [evalCond, flagsOfSub] at hslt ⊢; rw [hslt]
  unfold BitVec.slt BitVec.sle
  by_cases heq : a = b
  · subst heq; simp
  · have hneq : a.toInt ≠ b.toInt := fun h => heq (BitVec.eq_of_toInt_eq h)
    simp only [beq_false_of_ne heq, Bool.false_or]
    by_cases hlt : a.toInt < b.toInt
    · simp [hlt, show a.toInt ≤ b.toInt by omega]
    · simp [hlt, show ¬ (a.toInt ≤ b.toInt) by omega]

private theorem tr_evalCond_ule (a b : BitVec 64) :
    evalCond .ule (flagsOfSub a b) = BitVec.ule a b := by
  unfold evalCond flagsOfSub BitVec.ule
  by_cases hlt : a.toNat < b.toNat
  · simp [hlt, show a.toNat ≤ b.toNat by omega]
  · by_cases heq : a = b
    · subst heq; simp
    · have hne : a.toNat ≠ b.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      simp [hlt, beq_false_of_ne heq, show ¬ (a.toNat ≤ b.toNat) by omega]

private theorem tr_setcc_movzx_mask (x : BitVec 64) (b : Bool) :
    (((x &&& ~~~0xff#64) ||| (if b then 1#64 else 0#64)) &&& 0xff#64) =
    if b then 1#64 else 0#64 := by
  cases b <;>
  · ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
    have hlo : i < 8 ∨ 8 ≤ i := by omega
    rcases hlo with h | h
    · have hm : (0xff#64 : BitVec 64)[i] = true := by
        rw [← BitVec.getLsbD_eq_getElem hi]
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      simp [hm]
    · have hm : (0xff#64 : BitVec 64)[i] = false := by
        rw [← BitVec.getLsbD_eq_getElem hi]
        have hze : (0xff#64 : BitVec 64) = BitVec.zeroExtend 64 (0xff#8) := rfl
        rw [hze, BitVec.getLsbD_setWidth]
        have hge : (0xff#8 : BitVec 8).getLsbD i = false := BitVec.getLsbD_of_ge _ i h
        simp [hi, hge]
      have h0 : (0#64 : BitVec 64)[i] = false := by simp
      have h1 : (1#64 : BitVec 64)[i] = false := by
        rw [← BitVec.getLsbD_eq_getElem hi]
        have hze : (1#64 : BitVec 64) = BitVec.zeroExtend 64 (1#1) := rfl
        rw [hze, BitVec.getLsbD_setWidth]
        have hge : (1#1 : BitVec 1).getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
        simp [hi, hge]
      simp [hm, h0, h1]

private theorem tr_exec_cmp_setcc_movzx {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {cur c3 : List UInt8} {rest r3 : List (List UInt8)} {pc pc3 : Nat}
    {cc : CondCode} {st : RALinkedState}
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts [.base (.cmpRR .rax .rcx), .base (.setccAl cc), .base (.movzxAl .rax)] cur rest pc = .ok c3 r3 pc3)
    (hrun : st.halted = false) (hpc : st.pc = pc) :
    ∃ (f' : X86Flags),
      ExecRALinkedWithEvents cfg image callees readable writable havoc 3 [] st
        { st with
          regs := updateReg st.regs .rax (if evalCond cc (flagsOfSub (st.regs .rax) (st.regs .rcx)) then 1#64 else 0#64)
          flags := f'
          pc := pc3 } ∧
      CursorMatches image c3 r3 pc3 := by
  simp only [consumeLinkedInsts] at hcon
  cases h1 : consumeBytesAt (encodeLinkedInst (.base (.cmpRR .rax .rcx))) cur rest pc with
  | err => rw [h1] at hcon; cases hcon
  | ok c1 r1 pc1 =>
    rw [h1] at hcon; dsimp only at hcon
    cases h2 : consumeBytesAt (encodeLinkedInst (.base (.setccAl cc))) c1 r1 pc1 with
    | err => rw [h2] at hcon; cases hcon
    | ok c2 r2 pc2 =>
      rw [h2] at hcon; dsimp only at hcon
      cases h3 : consumeBytesAt (encodeLinkedInst (.base (.movzxAl .rax))) c2 r2 pc2 with
      | err => rw [h3] at hcon; cases hcon
      | ok ca ra pca =>
        rw [h3] at hcon; dsimp only at hcon; injection hcon with he1 he2 he3; subst he1 he2 he3
        let f1 := flagsOfSub (st.regs .rax) (st.regs .rcx)
        let st1 : RALinkedState := { st with flags := f1, pc := pc1 }
        obtain ⟨hs1, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
          (readable := readable) (writable := writable) (havoc := havoc) (st' := st1) hm h1 trivial hrun hpc
          (by simp [stepRANonCall, st1, f1]) rfl
        let bit : BitVec 64 := if evalCond cc f1 then 1#64 else 0#64
        let v1 := (st.regs .rax &&& ~~~0xff#64) ||| bit
        let st2 : RALinkedState := { st1 with regs := updateReg st.regs .rax v1, pc := pc2 }
        obtain ⟨hs2, hm2⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
          (readable := readable) (writable := writable) (havoc := havoc) (st := st1) (st' := st2) hm1 h2 trivial hrun rfl
          (by simp [stepRANonCall, st1, st2, v1, bit]) rfl
        let st3 : RALinkedState := { st2 with regs := updateReg (updateReg st.regs .rax v1) .rax bit, pc := pca }
        obtain ⟨hs3, hm3⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
          (readable := readable) (writable := writable) (havoc := havoc) (st := st2) (st' := st3) hm2 h3 trivial hrun rfl (by
            dsimp only [stepRANonCall, st2, st3]
            rw [updateReg_eq, show v1 &&& 0xff#64 = bit from tr_setcc_movzx_mask (st.regs .rax) (evalCond cc f1)]
            rfl) rfl
        have hregs : updateReg (updateReg st.regs .rax v1) .rax bit = updateReg st.regs .rax bit := by
          funext g; unfold updateReg; by_cases hg : g = .rax <;> simp [hg]
        have hst3 : st3 = { st with regs := updateReg st.regs .rax bit, flags := f1, pc := pca } := by
          dsimp only [st3, st2, st1]; rw [hregs]
        rw [hst3] at hs3
        exact ⟨f1, tr_step_nil hs1 (tr_step_nil hs2 (.single hs3)), hm3⟩

private theorem tr_exec_binOpCoreInsts {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {op : ScalarBinOp} {st : RALinkedState}
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts (binOpCoreInsts op) cur rest pc = .ok c1 r1 pc1)
    (hrun : st.halted = false) (hpc : st.pc = pc) :
    ∃ (n : Nat) (f' : X86Flags),
      ExecRALinkedWithEvents cfg image callees readable writable havoc n [] st
        { st with regs := updateReg st.regs .rax (evalScalarBinOp op (st.regs .rax) (st.regs .rcx)),
                  flags := f', pc := pc1 } ∧
      CursorMatches image c1 r1 pc1 := by
  cases op with
  | add =>
    simp only [binOpCoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt _ cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (evalScalarBinOp .add (st.regs .rax) (st.regs .rcx)), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, evalAluOp, evalScalarBinOp]) rfl
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | sub =>
    simp only [binOpCoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt _ cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (evalScalarBinOp .sub (st.regs .rax) (st.regs .rcx)), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, evalAluOp, evalScalarBinOp]) rfl
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | band =>
    simp only [binOpCoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt _ cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (evalScalarBinOp .band (st.regs .rax) (st.regs .rcx)), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, evalAluOp, evalScalarBinOp]) rfl
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | bor =>
    simp only [binOpCoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt _ cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (evalScalarBinOp .bor (st.regs .rax) (st.regs .rcx)), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, evalAluOp, evalScalarBinOp]) rfl
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | bxor =>
    simp only [binOpCoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt _ cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (evalScalarBinOp .bxor (st.regs .rax) (st.regs .rcx)), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, evalAluOp, evalScalarBinOp]) rfl
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | mul =>
    simp only [binOpCoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt _ cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (st.regs .rax * st.regs .rcx), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall]) rfl
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | shl =>
    simp only [binOpCoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt _ cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (evalScalarBinOp .shl (st.regs .rax) (st.regs .rcx)), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, evalShiftOp, evalScalarBinOp]) rfl
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | shr =>
    simp only [binOpCoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt _ cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (evalScalarBinOp .shr (st.regs .rax) (st.regs .rcx)), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, evalShiftOp, evalScalarBinOp]) rfl
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | eq =>
    obtain ⟨f', hex, hm1⟩ := tr_exec_cmp_setcc_movzx (cfg := cfg) (callees := callees)
      (readable := readable) (writable := writable) (havoc := havoc) hm hcon hrun hpc
    exact ⟨3, f', by simpa [evalCond, flagsOfSub, evalScalarBinOp] using hex, hm1⟩
  | ne =>
    obtain ⟨f', hex, hm1⟩ := tr_exec_cmp_setcc_movzx (cfg := cfg) (callees := callees)
      (readable := readable) (writable := writable) (havoc := havoc) hm hcon hrun hpc
    exact ⟨3, f', by simpa [evalCond, flagsOfSub, evalScalarBinOp, bne] using hex, hm1⟩
  | ult =>
    obtain ⟨f', hex, hm1⟩ := tr_exec_cmp_setcc_movzx (cfg := cfg) (callees := callees)
      (readable := readable) (writable := writable) (havoc := havoc) hm hcon hrun hpc
    exact ⟨3, f', by simpa [evalCond, flagsOfSub, evalScalarBinOp, BitVec.ult] using hex, hm1⟩
  | ule =>
    obtain ⟨f', hex, hm1⟩ := tr_exec_cmp_setcc_movzx (cfg := cfg) (callees := callees)
      (readable := readable) (writable := writable) (havoc := havoc) hm hcon hrun hpc
    exact ⟨3, f', by simpa [tr_evalCond_ule, evalScalarBinOp] using hex, hm1⟩
  | slt =>
    obtain ⟨f', hex, hm1⟩ := tr_exec_cmp_setcc_movzx (cfg := cfg) (callees := callees)
      (readable := readable) (writable := writable) (havoc := havoc) hm hcon hrun hpc
    exact ⟨3, f', by simpa [tr_evalCond_slt, evalScalarBinOp] using hex, hm1⟩
  | sle =>
    obtain ⟨f', hex, hm1⟩ := tr_exec_cmp_setcc_movzx (cfg := cfg) (callees := callees)
      (readable := readable) (writable := writable) (havoc := havoc) hm hcon hrun hpc
    exact ⟨3, f', by simpa [tr_evalCond_sle, evalScalarBinOp] using hex, hm1⟩

private theorem tr_exec_bswapLoadInsts {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {lw : LoadWidth} {m : Mem} {addr : BitVec 64} {st : RALinkedState}
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts (bswapLoadInsts lw .rax) cur rest pc = .ok c1 r1 pc1)
    (hrun : st.halted = false) (hpc : st.pc = pc)
    (hrax : st.regs .rax = readLoadWidth m addr lw) :
    ∃ (n : Nat),
      ExecRALinkedWithEvents cfg image callees readable writable havoc n [] st
        { st with regs := updateReg st.regs .rax (readLoadWidthBE m addr lw), pc := pc1 } ∧
      CursorMatches image c1 r1 pc1 := by
  cases lw with
  | u8 =>
    simp only [bswapLoadInsts, consumeLinkedInsts, ScanResPc.ok.injEq] at hcon
    rcases hcon with ⟨rfl, rfl, rfl⟩
    have hupd : updateReg st.regs .rax (readLoadWidthBE m addr .u8) = st.regs := by
      funext g; unfold updateReg; by_cases hg : g = .rax
      · subst hg; simpa [readLoadWidth, readLoadWidthBE] using hrax.symm
      · simp [beq_false_of_ne hg]
    have hst : { st with regs := updateReg st.regs .rax (readLoadWidthBE m addr .u8), pc := pc } = st := by
      rw [hupd, ← hpc]
    rw [hst]; exact ⟨0, .refl st, hm⟩
  | u16 =>
    simp only [bswapLoadInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (.bswap16Reg .rax)) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      have hsw : bswap16In64 (st.regs .rax) = readLoadWidthBE m addr .u16 := by rw [hrax]; exact bswap16_readU16 m addr
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (readLoadWidthBE m addr .u16), pc := pca })
        hm hc trivial hrun hpc (by dsimp only [stepRANonCall]; rw [hsw]; rfl) rfl
      exact ⟨1, .single hstep, hm1⟩
  | u32 =>
    simp only [bswapLoadInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (.bswap32Reg .rax)) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      have hsw : bswap32Zext64 (st.regs .rax) = readLoadWidthBE m addr .u32 := by rw [hrax]; exact bswap32_readU32 m addr
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (readLoadWidthBE m addr .u32), pc := pca })
        hm hc trivial hrun hpc (by dsimp only [stepRANonCall]; rw [hsw]; rfl) rfl
      exact ⟨1, .single hstep, hm1⟩
  | u64 =>
    simp only [bswapLoadInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (.bswap64Reg .rax)) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      have hsw : bswap64 (st.regs .rax) = readLoadWidthBE m addr .u64 := by rw [hrax]; exact bswap64_readU64 m addr
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (readLoadWidthBE m addr .u64), pc := pca })
        hm hc trivial hrun hpc (by dsimp only [stepRANonCall]; rw [hsw]; rfl) rfl
      exact ⟨1, .single hstep, hm1⟩

private theorem tr_exec_bswapStoreInsts {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {sw : StoreWidth} {val : BitVec 64} {st : RALinkedState}
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts (bswapStoreInsts sw .rdx) cur rest pc = .ok c1 r1 pc1)
    (hrun : st.halted = false) (hpc : st.pc = pc)
    (hrdx : st.regs .rdx = val) :
    ∃ (n : Nat),
      (∀ m addr, writeStoreWidth m addr sw (storeBEWrittenVal sw val) = writeStoreWidthBE m addr sw val) ∧
      ExecRALinkedWithEvents cfg image callees readable writable havoc n [] st
        { st with regs := updateReg st.regs .rdx (storeBEWrittenVal sw val), pc := pc1 } ∧
      CursorMatches image c1 r1 pc1 := by
  cases sw with
  | u8 =>
    simp only [bswapStoreInsts, consumeLinkedInsts, ScanResPc.ok.injEq] at hcon
    rcases hcon with ⟨rfl, rfl, rfl⟩
    have hupd : updateReg st.regs .rdx val = st.regs := by
      funext g; unfold updateReg; by_cases hg : g = .rdx
      · subst hg; simp [hrdx]
      · simp [beq_false_of_ne hg]
    have hst : { st with regs := updateReg st.regs .rdx (storeBEWrittenVal .u8 val), pc := pc } = st := by
      simp only [storeBEWrittenVal, hupd]; rw [← hpc]
    refine ⟨0, fun _ _ => rfl, ?_, hm⟩
    rw [hst]; exact .refl st
  | u16 =>
    simp only [bswapStoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (.bswap16Reg .rdx)) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rdx (bswap16In64 val), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, hrdx]) rfl
      exact ⟨1, fun m addr => writeU16_bswap16 m addr val, .single hstep, hm1⟩
  | u32 =>
    simp only [bswapStoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (.bswap32Reg .rdx)) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rdx (bswap32Zext64 val), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, hrdx]) rfl
      exact ⟨1, fun m addr => writeU32_bswap32 m addr val, .single hstep, hm1⟩
  | u64 =>
    simp only [bswapStoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (.bswap64Reg .rdx)) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rdx (bswap64 val), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, hrdx]) rfl
      exact ⟨1, fun m addr => writeU64_bswap64 m addr val, .single hstep, hm1⟩

private theorem tr_exec_validateCallArgLoads {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {plan : RALinkedPlan} {prog : StoreWorldProg} {init : MemAbiInitState} {stackLimit : Nat}
    {valid : List Nat} {env : SlotEnv} {w : World}
    (hwfPlan : wfRALinkedPlan plan prog = true)
    (hlim : stackLimit + 8 < 2 ^ 64)
    (hfit : raPlanCallerStack plan ≤ stackLimit)
    (hstkDisj : ProtectedRegionsDisjointFromStack cfg.protectedRegions init.rsp0 stackLimit) :
    ∀ (argRegs : List Gpr) (args : List Nat)
      (cur c1 : List UInt8) (rest r1 : List (List UInt8)) (pc pc1 : Nat) (st : RALinkedState),
      listNoDup argRegs = true →
      (∀ r ∈ argRegs, r.isAllocatable = false ∧ r ≠ .rsp ∧ r ≠ .rbp) →
      RATraceRel plan init stackLimit pc valid env w st →
      CursorMatches image cur rest pc →
      validateCallArgLoads plan valid argRegs args cur rest pc = .ok c1 r1 pc1 →
      ∃ (n : Nat) (st' : RALinkedState),
        ExecRALinkedWithEvents cfg image callees readable writable havoc n [] st st' ∧
        (∀ r, r ∉ argRegs → st'.regs r = st.regs r) ∧
        (∀ i : Nat, i < args.length →
          match argRegs[i]?, args[i]? with
          | some r, some s => st'.regs r = env s
          | _, _ => True) ∧
        RATraceRel plan init stackLimit pc1 valid env w st' ∧
        CursorMatches image c1 r1 pc1 := by
  intro argRegs
  induction argRegs with
  | nil =>
    intro args cur c1 rest r1 pc pc1 st _ _ hrel hm hval
    cases args with
    | nil =>
      simp only [validateCallArgLoads, ScanResPc.ok.injEq] at hval
      rcases hval with ⟨rfl, rfl, rfl⟩
      exact ⟨0, st, .refl st, fun _ _ => rfl, fun _ hi => (by simp at hi), hrel, hm⟩
    | cons _ _ => simp [validateCallArgLoads] at hval
  | cons r rs ih =>
    intro args cur c1 rest r1 pc pc1 st hnd hall hrel hm hval
    cases args with
    | nil =>
      simp only [validateCallArgLoads, ScanResPc.ok.injEq] at hval
      rcases hval with ⟨rfl, rfl, rfl⟩
      exact ⟨0, st, .refl st, fun _ _ => rfl, fun _ hi => (by simp at hi), hrel, hm⟩
    | cons s ss =>
      simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      have hrNotIn : r ∉ rs := fun hmem => by
        have hc : rs.contains r = true := List.contains_iff_mem.mpr hmem
        rw [hc] at hnd; exact Bool.noConfusion hnd.1
      have hrProps := hall r (List.mem_cons_self ..)
      have hrsProps : ∀ g ∈ rs, g.isAllocatable = false ∧ g ≠ .rsp ∧ g ≠ .rbp :=
        fun g hg => hall g (List.mem_cons_of_mem _ hg)
      simp only [validateCallArgLoads] at hval
      cases hcs : valid.contains s with
      | false => rw [hcs] at hval; simp at hval
      | true =>
        rw [hcs] at hval; simp only [↓reduceIte] at hval
        cases hloc : plan.loc? s with
        | none => rw [hloc] at hval; cases hval
        | some loc =>
          rw [hloc] at hval; dsimp only at hval
          cases hcon : consumeLinkedInsts (loadLocToRegInsts r loc) cur rest pc with
          | err => rw [hcon] at hval; cases hval
          | ok cm rm pcm =>
            rw [hcon] at hval; dsimp only at hval
            have hsMem : s ∈ valid := List.contains_iff_mem.mp hcs
            obtain ⟨n1, f1, hex1, hmm⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
              (readable := readable) (writable := writable) (havoc := havoc)
              hwfPlan hlim hfit hstkDisj hrProps.2.1 hsMem hloc hrel hm hcon
            let st1 : RALinkedState := { st with regs := updateReg st.regs r (env s), flags := f1, pc := pcm }
            have hrel1 : RATraceRel plan init stackLimit pcm valid env w st1 :=
              tr_raTraceRel_update_scratch hwfPlan hrProps hrel
            obtain ⟨n2, st2, hex2, hpres2, hargs2, hrel2, hm2⟩ :=
              ih ss cm c1 rm r1 pcm pc1 st1 hnd.2 hrsProps hrel1 hmm hval
            refine ⟨n1 + n2, st2, tr_trans_nil_left hex1 hex2, ?_, ?_, hrel2, hm2⟩
            · intro g hg
              have hne : g ≠ r := fun heq => hg (heq ▸ List.mem_cons_self ..)
              have hnotRs : g ∉ rs := fun hm => hg (List.mem_cons_of_mem _ hm)
              rw [hpres2 g hnotRs]; dsimp only [st1]; exact updateReg_ne st.regs (env s) hne
            · intro i hi
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero]
                rw [hpres2 r hrNotIn]; dsimp only [st1]; exact updateReg_eq st.regs r (env s)
              | succ j =>
                simp only [List.getElem?_cons_succ]
                exact hargs2 j (by simp only [List.length_cons] at hi; omega)

/-! ### Section 4C: Logged Prologue & Epilogue Simulation (`tr_exec_prologue`, `tr_exec_epilogue`) -/

private theorem tr_exec_push_savedRegs {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {init : MemAbiInitState} {stackLimit : Nat}
    (hlim : stackLimit + 8 < 2 ^ 64)
    (hstkDisj : ProtectedRegionsDisjointFromStack cfg.protectedRegions init.rsp0 stackLimit) :
    ∀ (pushed rem : List Gpr)
      (cur c1 : List UInt8) (rest r1 : List (List UInt8)) (pc pc1 : Nat) (st : RALinkedState),
      (∀ r ∈ rem, isSavedAllocGpr r = true) →
      8 * (pushed.length + rem.length) ≤ stackLimit →
      st.halted = false →
      st.pc = pc →
      st.regs .rsp = init.rsp0 - BitVec.ofNat 64 (8 * pushed.length) →
      st.stackDepth = 8 * pushed.length →
      (∀ g : Gpr, g ≠ .rsp → st.regs g = initRegVal init g) →
      (∀ a : BitVec 64, ¬ inStackRegion init.rsp0 stackLimit a → st.mem a = init.mem0 a) →
      CursorMatches image cur rest pc →
      consumeLinkedInsts (rem.map (fun r => LinkedX86Inst.base (.pushReg r))) cur rest pc = .ok c1 r1 pc1 →
      ∃ (n : Nat) (st' : RALinkedState),
        ExecRALinkedWithEvents cfg image callees readable writable havoc n [] st st' ∧
        st'.halted = false ∧
        st'.pc = pc1 ∧
        st'.regs .rsp = init.rsp0 - BitVec.ofNat 64 (8 * (pushed ++ rem).length) ∧
        st'.stackDepth = 8 * (pushed ++ rem).length ∧
        (∀ g : Gpr, g ≠ .rsp → st'.regs g = initRegVal init g) ∧
        (∀ a : BitVec 64, ¬ inStackRegion init.rsp0 stackLimit a → st'.mem a = init.mem0 a) ∧
        CursorMatches image c1 r1 pc1 := by
  intro pushed rem
  induction rem generalizing pushed with
  | nil =>
    intro cur c1 rest r1 pc pc1 st _ _ hrun hpc hrsp hdep hregs hheap hm hcon
    simp only [List.map_nil, consumeLinkedInsts, ScanResPc.ok.injEq] at hcon
    rcases hcon with ⟨rfl, rfl, rfl⟩
    simp only [List.append_nil]
    exact ⟨0, st, .refl st, hrun, hpc, hrsp, hdep, hregs, hheap, hm⟩
  | cons r rs ih =>
    intro cur c1 rest r1 pc pc1 st hall hfit hrun hpc hrsp hdep hregs hheap hm hcon
    simp only [List.map_cons, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (.base (.pushReg r))) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok cm rm pcm =>
      rw [hc] at hcon
      have hrProps := tr_isSavedAllocGpr_props (hall r (List.mem_cons_self ..))
      have hrVal : st.regs r = initRegVal init r := hregs r hrProps.2.2.1
      have hrsp' : st.regs .rsp - 8#64 = init.rsp0 - BitVec.ofNat 64 (8 * (pushed.length + 1)) := by
        rw [hrsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, tr_bv64_sub_ofNat_sub_ofNat]
        congr 2
      let depth1 := 8 * (pushed.length + 1)
      let st1 : RALinkedState := {
        st with
        regs := updateReg st.regs .rsp (init.rsp0 - BitVec.ofNat 64 depth1)
        mem := writeMem64Le st.mem (init.rsp0 - BitVec.ofNat 64 depth1) (initRegVal init r)
        pc := pcm
        stackDepth := depth1
        peakStack := Nat.max st.peakStack depth1
      }
      have hdepth1Le : depth1 ≤ stackLimit := by
        simp only [List.length_cons] at hfit; dsimp [depth1]; omega
      have hevNil : raNonCallStepEvents cfg (.base (.pushReg r)) st = [] := by
        dsimp only [raNonCallStepEvents]
        rw [hrsp']
        exact tr_protectedWriteEvents_stackSlot_nil hlim hdepth1Le _ hstkDisj
      obtain ⟨hstep, hmm⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc) (st := st) (st' := st1)
        hm hc trivial hrun hpc (by
          dsimp only [stepRANonCall]
          rw [hrsp', hrVal, hdep]
          have h1 : 8 * pushed.length + 8 = depth1 := by dsimp [depth1]; omega
          rw [h1]) hevNil
      have hfit' : 8 * ((pushed ++ [r]).length + rs.length) ≤ stackLimit := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hfit ⊢; omega
      have hheap1 : ∀ a : BitVec 64, ¬ inStackRegion init.rsp0 stackLimit a → st1.mem a = init.mem0 a := by
        intro a hout; dsimp only [st1]
        rw [tr_writeStackSlot_outside_stack hlim hdepth1Le st.mem _ a hout]
        exact hheap a hout
      have hlenEq : (pushed ++ [r]).length = pushed.length + 1 := by simp
      obtain ⟨n2, st2, hex2, hr2, hpc2, hrsp2, hdep2, hregs2, hhp2, hm2⟩ :=
        ih (pushed ++ [r]) cm c1 rm r1 pcm pc1 st1
          (fun g hg => hall g (List.mem_cons_of_mem _ hg)) hfit'
          hrun rfl (by simp [st1, depth1, hlenEq]) (by simp [st1, depth1, hlenEq])
          (fun g hg => by dsimp only [st1]; rw [updateReg_ne _ _ hg]; exact hregs g hg)
          hheap1 hmm hcon
      have happ : pushed ++ r :: rs = (pushed ++ [r]) ++ rs := by simp
      rw [happ]
      exact ⟨n2 + 1, st2, tr_step_nil hstep hex2, hr2, hpc2, hrsp2, hdep2, hregs2, hhp2, hm2⟩

private theorem tr_exec_prologueArgs {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {plan : RALinkedPlan} {prog : StoreWorldProg} {init : MemAbiInitState} {stackLimit : Nat}
    (hwfPlan : wfRALinkedPlan plan prog = true)
    (hlim : stackLimit + 8 < 2 ^ 64)
    (hfit : raPlanCallerStack plan ≤ stackLimit)
    (hstkDisj : ProtectedRegionsDisjointFromStack cfg.protectedRegions init.rsp0 stackLimit) :
    ∀ (idx : Nat) (argRegs : List Gpr)
      (cur c1 : List UInt8) (rest r1 : List (List UInt8)) (pc pc1 : Nat)
      (valid valid1 : List Nat) (env : SlotEnv) (w : World) (st : RALinkedState),
      (∀ k : Nat, k < argRegs.length →
        match argRegs[k]? with
        | some r => r.isAllocatable = false ∧ r ≠ .rsp ∧ r ≠ .rbp ∧
            st.regs r = initSlotEnv init.rdi init.rsi init.rdx init.rcx (idx + k)
        | none => True) →
      (∀ s ∈ valid, env s = initSlotEnv init.rdi init.rsi init.rdx init.rcx s) →
      RATraceRel plan init stackLimit pc valid env w st →
      CursorMatches image cur rest pc →
      validatePrologueArgs plan idx argRegs cur rest pc valid = .ok c1 r1 pc1 valid1 →
      ∃ (n : Nat) (st' : RALinkedState),
        ExecRALinkedWithEvents cfg image callees readable writable havoc n [] st st' ∧
        RATraceRel plan init stackLimit pc1 valid1
          (initSlotEnv init.rdi init.rsi init.rdx init.rcx) w st' ∧
        CursorMatches image c1 r1 pc1 := by
  intro idx argRegs
  induction argRegs generalizing idx with
  | nil =>
    intro cur c1 rest r1 pc pc1 valid valid1 env w st _ henv hrel hm hval
    simp only [validatePrologueArgs, ScanValRes.ok.injEq] at hval
    rcases hval with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨0, st, .refl st, ?_, hm⟩
    exact { hrel with slotsMatch := fun s hs => by have hsm := hrel.slotsMatch s hs; rw [henv s hs] at hsm; exact hsm }
  | cons r rs ih =>
    intro cur c1 rest r1 pc pc1 valid valid1 env w st hargs henv hrel hm hval
    simp only [validatePrologueArgs] at hval
    split at hval
    · cases hloc : plan.loc? idx with
      | none => rw [hloc] at hval; cases hval
      | some loc =>
        rw [hloc] at hval; dsimp only at hval
        cases hstI : storeRegToLocInsts r loc with
        | none => rw [hstI] at hval; cases hval
        | some insts =>
          rw [hstI] at hval; dsimp only at hval
          cases hcon : consumeLinkedInsts insts cur rest pc with
          | err => rw [hcon] at hval; cases hval
          | ok cm rm pcm =>
            rw [hcon] at hval; dsimp only at hval
            have hrInfo := hargs 0 (by simp)
            simp only [List.getElem?_cons_zero, Nat.add_zero] at hrInfo
            obtain ⟨n1, st1, hex1, hpres1, hrel1, hmm⟩ :=
              tr_exec_storeRegToLocInsts (cfg := cfg) (callees := callees) (readable := readable)
                (writable := writable) (havoc := havoc)
                hwfPlan hlim hfit hstkDisj ⟨hrInfo.1, hrInfo.2.1, hrInfo.2.2.1⟩
                hrInfo.2.2.2 hloc hstI hrel hm hcon
            have hargs1 : ∀ k : Nat, k < rs.length →
                match rs[k]? with
                | some g => g.isAllocatable = false ∧ g ≠ .rsp ∧ g ≠ .rbp ∧
                    st1.regs g = initSlotEnv init.rdi init.rsi init.rdx init.rcx (idx + 1 + k)
                | none => True := by
              intro k hk
              have h := hargs (k + 1) (by simp; omega)
              simp only [List.getElem?_cons_succ] at h
              cases hg : rs[k]? with
              | none => trivial
              | some g =>
                rw [hg] at h
                refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
                rw [hpres1 g h.1 h.2.1 h.2.2.1, h.2.2.2, Nat.add_assoc, Nat.add_comm 1 k]
            have henv1 : ∀ s ∈ addUniqueNat idx (evictSameLoc plan idx valid),
                updateSlot env idx (initSlotEnv init.rdi init.rsi init.rdx init.rcx idx) s =
                initSlotEnv init.rdi init.rsi init.rdx init.rcx s := by
              intro s hs
              rcases tr_mem_addUniqueNat.mp hs with rfl | hev
              · simp [updateSlot]
              · rcases (tr_mem_evictSameLoc hloc).mp hev with ⟨hsV, _⟩
                by_cases heq : s = idx
                · subst heq; simp [updateSlot]
                · simp [updateSlot, beq_false_of_ne heq, henv s hsV]
            obtain ⟨n2, st2, hex2, hrel2, hm2⟩ :=
              ih (idx + 1) cm c1 rm r1 pcm pc1 _ valid1 _ w st1 hargs1 henv1 hrel1 hmm hval
            exact ⟨n1 + n2, st2, tr_trans_nil_left hex1 hex2, hrel2, hm2⟩
    · simp only [ScanValRes.ok.injEq] at hval
      rcases hval with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨0, st, .refl st, ?_, hm⟩
      exact { hrel with slotsMatch := fun s hs => by have hsm := hrel.slotsMatch s hs; rw [henv s hs] at hsm; exact hsm }

private theorem tr_exec_prologue {cfg : ProtectedEventConfig}
    {imageChunks : List (List UInt8)} {callees : List RALinkedCallee}
    {writable : List MemRange} {havoc : RAHavoc}
    {prog : StoreWorldProg} {plan : RALinkedPlan}
    {init : MemAbiInitState} {stackLimit : Nat} {stackMem0 : Mem}
    {c1 c2 : List UInt8} {r1 r2 : List (List UInt8)} {pc1 pc2 : Nat} {valid0 : List Nat}
    (hwfPlan : wfRALinkedPlan plan prog = true)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hfit : raPlanCallerStack plan ≤ stackLimit)
    (hstkDisj : ProtectedRegionsDisjointFromStack cfg.protectedRegions init.rsp0 stackLimit)
    (hconSave : consumeLinkedInsts (prologueSaveInsts plan) [] imageChunks 0 = .ok c1 r1 pc1)
    (hconArgs : validatePrologueArgs plan 0 raArgGprs c1 r1 pc1 [] = .ok c2 r2 pc2 valid0) :
    ∃ (n : Nat) (st' : RALinkedState),
      ExecRALinkedWithEvents cfg imageChunks.flatten callees init.readable writable havoc n []
        (mkInitialRAState init stackLimit stackMem0) st' ∧
      RATraceRel plan init stackLimit pc2 valid0
        (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } st' ∧
      CursorMatches imageChunks.flatten c2 r2 pc2 := by
  have hwfU := tr_wfRALinkedPlan_unpack hwfPlan
  have hlim := hdisj.1
  have hm0 : CursorMatches imageChunks.flatten [] imageChunks 0 := ⟨rfl, Nat.zero_le _⟩
  unfold prologueSaveInsts at hconSave
  obtain ⟨cm, rm, pcm, hpush, hframe⟩ := tr_consumeLinkedInsts_append hconSave
  have hpushFit : 8 * (([] : List Gpr).length + plan.savedRegs.length) ≤ stackLimit := by
    simp only [List.length_nil, Nat.zero_add]
    unfold raPlanCallerStack at hfit; split at hfit <;> omega
  have hheap0 : ∀ a : BitVec 64, ¬ inStackRegion init.rsp0 stackLimit a →
      (mkInitialRAState init stackLimit stackMem0).mem a = init.mem0 a :=
    fun a hout => mkUnifiedMem_outside init.rsp0 stackLimit hlim init.mem0 stackMem0 init.retAddr a hout
  obtain ⟨np, stp, hexP, hrunP, hpcP, hrspP, hdepP, hregsP, hhpP, hmP⟩ :=
    tr_exec_push_savedRegs (cfg := cfg) (image := imageChunks.flatten) (callees := callees)
      (readable := init.readable) (writable := writable) (havoc := havoc)
      hlim hstkDisj [] plan.savedRegs [] cm imageChunks rm 0 pcm
      (mkInitialRAState init stackLimit stackMem0)
      hwfU.2.2.2.2.2.2.1 hpushFit rfl rfl (by simp [mkInitialRAState, initRegVal])
      rfl (fun g _ => rfl) hheap0 hm0 hpush
  simp only [List.nil_append] at hrspP hdepP
  have hmid :
      ∃ (nf : Nat) (stf : RALinkedState),
        ExecRALinkedWithEvents cfg imageChunks.flatten callees init.readable writable havoc nf [] stp stf ∧
        (∀ k : Nat, k < raArgGprs.length →
          match raArgGprs[k]? with
          | some r => r.isAllocatable = false ∧ r ≠ .rsp ∧ r ≠ .rbp ∧
              stf.regs r = initSlotEnv init.rdi init.rsi init.rdx init.rcx (0 + k)
          | none => True) ∧
        RATraceRel plan init stackLimit pc1 []
          (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } stf ∧
        CursorMatches imageChunks.flatten c1 r1 pc1 := by
    by_cases hfb : plan.frameBytes > 0
    · simp only [hfb, ↓reduceIte, consumeLinkedInsts] at hframe
      cases hc1 : consumeBytesAt (encodeLinkedInst (.base (.pushReg .rbp))) cm rm pcm with
      | err => rw [hc1] at hframe; cases hframe
      | ok ca ra pca =>
        rw [hc1] at hframe; dsimp only at hframe
        cases hc2 : consumeBytesAt (encodeLinkedInst (.base (.movRR .rbp .rsp))) ca ra pca with
        | err => rw [hc2] at hframe; cases hframe
        | ok cb rb pcb =>
          rw [hc2] at hframe; dsimp only at hframe
          cases hc3 : consumeBytesAt (encodeLinkedInst (subRspInst plan.frameBytes)) cb rb pcb with
          | err => rw [hc3] at hframe; cases hframe
          | ok cc rc pcc =>
            rw [hc3] at hframe; injection hframe with he1 he2 he3; subst he1 he2 he3
            have hrsp1 : stp.regs .rsp - 8#64 = init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8) := by
              rw [hrspP, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, tr_bv64_sub_ofNat_sub_ofNat]
            have hrbpOffLe : 8 * plan.savedRegs.length + 8 ≤ stackLimit := by
              unfold raPlanCallerStack at hfit; simp only [hfb, ↓reduceIte] at hfit; omega
            have hrbpVal : stp.regs .rbp = init.rbp0 := hregsP .rbp (by decide)
            let d1 := 8 * plan.savedRegs.length + 8
            let st1 : RALinkedState := {
              stp with
              regs := updateReg stp.regs .rsp (init.rsp0 - BitVec.ofNat 64 d1)
              mem := writeMem64Le stp.mem (init.rsp0 - BitVec.ofNat 64 d1) init.rbp0
              pc := pca
              stackDepth := d1
              peakStack := Nat.max stp.peakStack d1
            }
            have hev1 : raNonCallStepEvents cfg (.base (.pushReg .rbp)) stp = [] := by
              dsimp only [raNonCallStepEvents]; rw [hrsp1]
              exact tr_protectedWriteEvents_stackSlot_nil hlim hrbpOffLe _ hstkDisj
            obtain ⟨hs1, hma⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
              (readable := init.readable) (writable := writable) (havoc := havoc) (st := stp) (st' := st1)
              hmP hc1 trivial hrunP hpcP (by
                dsimp only [stepRANonCall]
                rw [hrsp1, hrbpVal, hdepP]) hev1
            let st2 : RALinkedState := { st1 with regs := updateReg st1.regs .rbp (init.rsp0 - BitVec.ofNat 64 d1), pc := pcb }
            obtain ⟨hs2, hmb⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
              (readable := init.readable) (writable := writable) (havoc := havoc) (st := st1) (st' := st2)
              hma hc2 trivial hrunP rfl (by simp [stepRANonCall, st1, st2]) rfl
            have hrsp2 : st2.regs .rsp - BitVec.ofNat 64 plan.frameBytes =
                init.rsp0 - BitVec.ofNat 64 (raPlanCallerStack plan) := by
              dsimp only [st2, st1, d1]
              rw [updateReg_ne _ _ (by decide), updateReg_eq, tr_bv64_sub_ofNat_sub_ofNat]
              unfold raPlanCallerStack; simp only [hfb, ↓reduceIte, Nat.add_assoc]
            let st3 : RALinkedState := {
              st2 with
              regs := updateReg st2.regs .rsp (init.rsp0 - BitVec.ofNat 64 (raPlanCallerStack plan))
              pc := pcc
              stackDepth := raPlanCallerStack plan
              peakStack := Nat.max st2.peakStack (raPlanCallerStack plan)
            }
            have hstep3 := tr_stepRANonCall_subRspInst init.readable writable plan.frameBytes hwfU.2.2.2.2.2.2.2.1 st2 pcc
            have hd2Eq : st2.stackDepth + plan.frameBytes = raPlanCallerStack plan := by
              dsimp only [st2, st1, d1]; unfold raPlanCallerStack; simp only [hfb, ↓reduceIte]; omega
            rw [hrsp2, hd2Eq] at hstep3
            obtain ⟨hs3, hmc⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
              (readable := init.readable) (writable := writable) (havoc := havoc) (st := st2) (st' := st3)
              hmb hc3 (tr_wfLinkedInst_subRspInst plan.frameBytes) hrunP rfl hstep3
              (tr_raNonCallStepEvents_subRspInst cfg plan.frameBytes st2)
            refine ⟨3, st3, tr_step_nil hs1 (tr_step_nil hs2 (.single hs3)), ?_, ?_, hmc⟩
            · intro k hk
              have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp [raArgGprs] at hk; omega
              rcases hk4 with rfl | rfl | rfl | rfl <;>
                simp [raArgGprs, Gpr.isAllocatable, updateReg, st3, st2, st1, initSlotEnv,
                  hregsP .rdi (by decide), hregsP .rsi (by decide),
                  hregsP .rdx (by decide), hregsP .rcx (by decide), initRegVal]
            · refine {
                notHalted := hrunP
                pcEq := rfl
                rspEq := by simp [st3]
                stackDepthEq := rfl
                rbpEq := by simp only [hfb, ↓reduceIte, st3, st2]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
                slotsMatch := fun _ hs => by cases hs
                heapAgree := by
                  intro a hout; dsimp only [st3, st2, st1]
                  rw [tr_writeStackSlot_outside_stack hlim hrbpOffLe stp.mem init.rbp0 a hout]
                  exact hhpP a hout
              }
    · simp only [hfb, ↓reduceIte, consumeLinkedInsts, ScanResPc.ok.injEq] at hframe
      rcases hframe with ⟨rfl, rfl, rfl⟩
      have hcsEq : raPlanCallerStack plan = 8 * plan.savedRegs.length := by
        unfold raPlanCallerStack; simp only [hfb, ↓reduceIte, Nat.add_zero]
      refine ⟨0, stp, .refl stp, ?_, ?_, hmP⟩
      · intro k hk
        have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp [raArgGprs] at hk; omega
        rcases hk4 with rfl | rfl | rfl | rfl <;>
          simp [raArgGprs, Gpr.isAllocatable, initSlotEnv,
            hregsP .rdi (by decide), hregsP .rsi (by decide),
            hregsP .rdx (by decide), hregsP .rcx (by decide), initRegVal]
      · refine {
          notHalted := hrunP
          pcEq := hpcP
          rspEq := by rw [hcsEq]; exact hrspP
          stackDepthEq := by rw [hcsEq]; exact hdepP
          rbpEq := by simp only [hfb, ↓reduceIte]; exact hregsP .rbp (by decide)
          slotsMatch := fun _ hs => by cases hs
          heapAgree := hhpP
        }
  obtain ⟨nf, stf, hexF, hargsF, hrelF, hmF⟩ := hmid
  obtain ⟨na, stEnd, hexA, hrelA, hmEnd⟩ :=
    tr_exec_prologueArgs (cfg := cfg) (callees := callees) (readable := init.readable)
      (writable := writable) (havoc := havoc) hwfPlan hlim hfit hstkDisj
      0 raArgGprs c1 c2 r1 r2 pc1 pc2 [] valid0
      (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } stf
      hargsF (fun _ h => by cases h) hrelF hmF hconArgs
  exact ⟨np + nf + na, stEnd, tr_trans_nil_left (tr_trans_nil_left hexP hexF) hexA, hrelA, hmEnd⟩

private theorem tr_exec_pop_list {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {init : MemAbiInitState} {stackLimit : Nat}
    (hlim : stackLimit + 8 < 2 ^ 64)
    (hstkDisj : ProtectedRegionsDisjointFromStack cfg.protectedRegions init.rsp0 stackLimit) :
    ∀ (rs : List Gpr)
      (cur c1 : List UInt8) (rest r1 : List (List UInt8)) (pc pc1 : Nat) (st : RALinkedState),
      (∀ r ∈ rs, r ≠ .rsp) →
      8 * rs.length ≤ stackLimit →
      st.halted = false →
      st.pc = pc →
      st.regs .rsp = init.rsp0 - BitVec.ofNat 64 (8 * rs.length) →
      st.stackDepth = 8 * rs.length →
      CursorMatches image cur rest pc →
      consumeLinkedInsts (rs.map (fun r => LinkedX86Inst.base (.popReg r))) cur rest pc = .ok c1 r1 pc1 →
      ∃ (n : Nat) (st' : RALinkedState),
        ExecRALinkedWithEvents cfg image callees readable writable havoc n [] st st' ∧
        st'.halted = false ∧
        st'.pc = pc1 ∧
        st'.regs .rsp = init.rsp0 ∧
        CursorMatches image c1 r1 pc1 := by
  intro rs
  induction rs with
  | nil =>
    intro cur c1 rest r1 pc pc1 st _ _ hrun hpc hrsp _ hm hcon
    simp only [List.map_nil, consumeLinkedInsts, ScanResPc.ok.injEq] at hcon
    rcases hcon with ⟨rfl, rfl, rfl⟩
    have hrsp0 : st.regs .rsp = init.rsp0 := by simpa using hrsp
    exact ⟨0, st, .refl st, hrun, hpc, hrsp0, hm⟩
  | cons r tl ih =>
    intro cur c1 rest r1 pc pc1 st hneRsp hfit hrun hpc hrsp hdep hm hcon
    simp only [List.map_cons, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (.base (.popReg r))) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok cm rm pcm =>
      rw [hc] at hcon
      have hfitLen : 8 * (tl.length + 1) ≤ stackLimit := by simpa [List.length_cons] using hfit
      have hrspCons : st.regs .rsp = init.rsp0 - BitVec.ofNat 64 (8 * (tl.length + 1)) := by
        simpa [List.length_cons] using hrsp
      have hdepCons : st.stackDepth = 8 * (tl.length + 1) := by simpa [List.length_cons] using hdep
      have hrspNext : st.regs .rsp + 8#64 = init.rsp0 - BitVec.ofNat 64 (8 * tl.length) := by
        rw [hrspCons, show 8 * (tl.length + 1) = 8 * tl.length + 8 by omega,
          ← tr_bv64_sub_ofNat_sub_ofNat, show BitVec.ofNat 64 8 = (8#64 : BitVec 64) from rfl,
          BitVec.sub_add_cancel]
      have hge8 : st.stackDepth ≥ 8 := by omega
      let v := readMem64Le st.mem (st.regs .rsp)
      let st1 : RALinkedState := {
        st with
        regs := updateReg (updateReg st.regs .rsp (init.rsp0 - BitVec.ofNat 64 (8 * tl.length))) r v
        pc := pcm
        stackDepth := 8 * tl.length
      }
      have hevNil : raNonCallStepEvents cfg (.base (.popReg r)) st = [] := by
        dsimp only [raNonCallStepEvents]; rw [hrspCons]
        exact tr_protectedReadEvents_stackSlot_nil hlim hfitLen hstkDisj
      obtain ⟨hstep, hmm⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := readable) (writable := writable) (havoc := havoc) (st := st) (st' := st1)
        hm hc trivial hrun hpc (by
          dsimp only [stepRANonCall]
          simp only [hge8, ↓reduceIte]
          rw [hrspNext, show st.stackDepth - 8 = 8 * tl.length by omega]) hevNil
      have hrNe : Gpr.rsp ≠ r := Ne.symm (hneRsp r (List.mem_cons_self ..))
      have hrsp1 : st1.regs .rsp = init.rsp0 - BitVec.ofNat 64 (8 * tl.length) := by
        dsimp only [st1]; rw [updateReg_ne _ _ hrNe, updateReg_eq]
      obtain ⟨n2, st2, hex2, hr2, hpc2, hrsp2, hm2⟩ :=
        ih cm c1 rm r1 pcm pc1 st1 (fun g hg => hneRsp g (List.mem_cons_of_mem _ hg))
          (by omega) hrun rfl hrsp1 rfl hmm hcon
      exact ⟨n2 + 1, st2, tr_step_nil hstep hex2, hr2, hpc2, hrsp2, hm2⟩

private theorem tr_exec_epilogue {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {writable : List MemRange} {havoc : RAHavoc}
    {prog : StoreWorldProg} {plan : RALinkedPlan}
    {init : MemAbiInitState} {stackLimit : Nat}
    {c3 c4 : List UInt8} {r3 r4 : List (List UInt8)} {pc3 pc4 : Nat}
    {validEnd : List Nat} {env : SlotEnv} {w : World} {st : RALinkedState}
    {retLoc : RALinkedSlotLoc}
    (hwfPlan : wfRALinkedPlan plan prog = true)
    (hlim : stackLimit + 8 < 2 ^ 64)
    (hfit : raPlanCallerStack plan ≤ stackLimit)
    (hstkDisj : ProtectedRegionsDisjointFromStack cfg.protectedRegions init.rsp0 stackLimit)
    (hretValid : prog.retSlot ∈ validEnd)
    (hretLoc : plan.loc? prog.retSlot = some retLoc)
    (hrel : RATraceRel plan init stackLimit pc3 validEnd env w st)
    (hm : CursorMatches image c3 r3 pc3)
    (hcon : consumeLinkedInsts (epilogueRestoreInsts plan retLoc) c3 r3 pc3 = .ok c4 r4 pc4) :
    ∃ (n : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents cfg image callees init.readable writable havoc n [] st post ∧
      post.halted = true := by
  have hwfU := tr_wfRALinkedPlan_unpack hwfPlan
  unfold epilogueRestoreInsts at hcon
  obtain ⟨cA, rA, pcA, hcon123, hconRet⟩ := tr_consumeLinkedInsts_append hcon
  obtain ⟨cB, rB, pcB, hcon12, hconPop⟩ := tr_consumeLinkedInsts_append hcon123
  obtain ⟨cC, rC, pcC, hconLoad, hconFrame⟩ := tr_consumeLinkedInsts_append hcon12
  -- 1. Load return value into `rax`
  obtain ⟨n1, f1, hex1, hmC⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
    (readable := init.readable) (writable := writable) (havoc := havoc)
    hwfPlan hlim hfit hstkDisj (by decide) hretValid hretLoc hrel hm hconLoad
  let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (env prog.retSlot), flags := f1, pc := pcC }
  have hrsp1 : st1.regs .rsp = init.rsp0 - BitVec.ofNat 64 (raPlanCallerStack plan) := by
    dsimp only [st1]; rw [updateReg_ne _ _ (by decide)]; exact hrel.rspEq
  -- 2. Optional `add rsp, frameBytes; pop rbp`
  have hframeDone :
      ∃ (n2 : Nat) (st2 : RALinkedState),
        ExecRALinkedWithEvents cfg image callees init.readable writable havoc n2 [] st1 st2 ∧
        st2.halted = false ∧
        st2.pc = pcB ∧
        st2.regs .rsp = init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length) ∧
        st2.stackDepth = 8 * plan.savedRegs.length ∧
        CursorMatches image cB rB pcB := by
    by_cases hfb : plan.frameBytes > 0
    · simp only [hfb, ↓reduceIte, consumeLinkedInsts] at hconFrame
      cases hc1 : consumeBytesAt (encodeLinkedInst (addRspInst plan.frameBytes)) cC rC pcC with
      | err => rw [hc1] at hconFrame; cases hconFrame
      | ok ca ra pca =>
        rw [hc1] at hconFrame; dsimp only at hconFrame
        cases hc2 : consumeBytesAt (encodeLinkedInst (.base (.popReg .rbp))) ca ra pca with
        | err => rw [hc2] at hconFrame; cases hconFrame
        | ok cb rb pcb =>
          rw [hc2] at hconFrame; injection hconFrame with he1 he2 he3; subst he1 he2 he3
          have hdep1 : st1.stackDepth = 8 * plan.savedRegs.length + 8 + plan.frameBytes := by
            dsimp only [st1]; rw [hrel.stackDepthEq]; unfold raPlanCallerStack; simp only [hfb, ↓reduceIte]; omega
          have hrspAfterAdd : st1.regs .rsp + BitVec.ofNat 64 plan.frameBytes =
              init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8) := by
            rw [hrsp1]; unfold raPlanCallerStack; simp only [hfb, ↓reduceIte]
            rw [show 8 * plan.savedRegs.length + (8 + plan.frameBytes) = (8 * plan.savedRegs.length + 8) + plan.frameBytes by omega,
              ← tr_bv64_sub_ofNat_sub_ofNat, BitVec.sub_add_cancel]
          let stA : RALinkedState := {
            st1 with
            regs := updateReg st1.regs .rsp (init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8))
            pc := pca
            stackDepth := 8 * plan.savedRegs.length + 8
          }
          have hstepAdd := tr_stepRANonCall_addRspInst init.readable writable plan.frameBytes hwfU.2.2.2.2.2.2.2.1 st1 pca (by omega)
          rw [hrspAfterAdd, show st1.stackDepth - plan.frameBytes = 8 * plan.savedRegs.length + 8 by omega] at hstepAdd
          obtain ⟨hsA, hmA⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
            (readable := init.readable) (writable := writable) (havoc := havoc) (st := st1) (st' := stA)
            hmC hc1 (tr_wfLinkedInst_addRspInst plan.frameBytes) hrel.notHalted rfl hstepAdd
            (tr_raNonCallStepEvents_addRspInst cfg plan.frameBytes st1)
          have hrbpOffLe : 8 * plan.savedRegs.length + 8 ≤ stackLimit := by
            unfold raPlanCallerStack at hfit; simp only [hfb, ↓reduceIte] at hfit; omega
          have hrspA : stA.regs .rsp = init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8) := by
            dsimp only [stA]; exact updateReg_eq _ _ _
          have hrspAfterPop : stA.regs .rsp + 8#64 = init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length) := by
            rw [hrspA, ← tr_bv64_sub_ofNat_sub_ofNat, show BitVec.ofNat 64 8 = (8#64 : BitVec 64) from rfl,
              BitVec.sub_add_cancel]
          have hevPop : raNonCallStepEvents cfg (.base (.popReg .rbp)) stA = [] := by
            dsimp only [raNonCallStepEvents]; rw [hrspA]
            exact tr_protectedReadEvents_stackSlot_nil hlim hrbpOffLe hstkDisj
          let vRbp := readMem64Le stA.mem (stA.regs .rsp)
          let stB : RALinkedState := {
            stA with
            regs := updateReg (updateReg stA.regs .rsp (init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length))) .rbp vRbp
            pc := pcb
            stackDepth := 8 * plan.savedRegs.length
          }
          obtain ⟨hsB, hmB⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
            (readable := init.readable) (writable := writable) (havoc := havoc) (st := stA) (st' := stB)
            hmA hc2 trivial hrel.notHalted rfl (by
              dsimp only [stepRANonCall]
              have hge : stA.stackDepth ≥ 8 := by dsimp only [stA]; omega
              simp only [hge, ↓reduceIte]
              rw [hrspAfterPop, show stA.stackDepth - 8 = 8 * plan.savedRegs.length by dsimp only [stA]; omega]) hevPop
          refine ⟨2, stB, tr_step_nil hsA (.single hsB), hrel.notHalted, rfl, ?_, rfl, hmB⟩
          dsimp only [stB]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
    · simp only [hfb, ↓reduceIte, consumeLinkedInsts, ScanResPc.ok.injEq] at hconFrame
      rcases hconFrame with ⟨rfl, rfl, rfl⟩
      have hcsEq : raPlanCallerStack plan = 8 * plan.savedRegs.length := by
        unfold raPlanCallerStack; simp only [hfb, ↓reduceIte, Nat.add_zero]
      exact ⟨0, st1, .refl st1, hrel.notHalted, rfl, by rw [← hcsEq]; exact hrsp1,
        by dsimp only [st1]; rw [hrel.stackDepthEq, hcsEq], hmC⟩
  obtain ⟨n2, st2, hex2, hrun2, hpc2, hrsp2, hdep2, hmB⟩ := hframeDone
  -- 3. Pop `savedRegs.reverse`
  have hrevLen : plan.savedRegs.reverse.length = plan.savedRegs.length := List.length_reverse
  have hrevFit : 8 * plan.savedRegs.reverse.length ≤ stackLimit := by
    rw [hrevLen]; unfold raPlanCallerStack at hfit; split at hfit <;> omega
  have hrevNeRsp : ∀ r ∈ plan.savedRegs.reverse, r ≠ .rsp := fun r hr =>
    (tr_isSavedAllocGpr_props (hwfU.2.2.2.2.2.2.1 r (List.mem_reverse.mp hr))).2.2.1
  obtain ⟨n3, st3, hex3, hrun3, hpc3, hrsp3, hmA⟩ :=
    tr_exec_pop_list (cfg := cfg) (callees := callees) (readable := init.readable)
      (writable := writable) (havoc := havoc) hlim hstkDisj plan.savedRegs.reverse
      cB cA rB rA pcB pcA st2 hrevNeRsp hrevFit hrun2 hpc2 (by rw [hrevLen]; exact hrsp2)
      (by rw [hrevLen]; exact hdep2) hmB hconPop
  -- 4. Execute `.ret`
  simp only [consumeLinkedInsts] at hconRet
  cases hcRet : consumeBytesAt (encodeLinkedInst (.base .ret)) cA rA pcA with
  | err => rw [hcRet] at hconRet; cases hconRet
  | ok cF rF pcF =>
    rw [hcRet] at hconRet; injection hconRet with he1 he2 he3; subst he1 he2 he3
    have hevRet : raNonCallStepEvents cfg (.base .ret) st3 = [] := by
      dsimp only [raNonCallStepEvents]; rw [hrsp3]
      have h0 : init.rsp0 = init.rsp0 - BitVec.ofNat 64 0 := by simp
      rw [h0]
      exact tr_protectedReadEvents_stackSlot_nil hlim (Nat.zero_le stackLimit) hstkDisj
    let post : RALinkedState := {
      st3 with
      regs := updateReg st3.regs .rsp (st3.regs .rsp + 8#64)
      pc := pcF
      halted := true
      retPc := readMem64Le st3.mem (st3.regs .rsp)
    }
    obtain ⟨hsRet, _⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
      (readable := init.readable) (writable := writable) (havoc := havoc) (st := st3) (st' := post)
      hmA hcRet trivial hrun3 hpc3 (by simp [stepRANonCall, post]) hevRet
    exact ⟨n1 + n2 + n3 + 1, post,
      tr_trans_nil_left (tr_trans_nil_left (tr_trans_nil_left hex1 hex2) hex3) (.single hsRet), rfl⟩

/-! ### Section 4D: Factored Logged Statement Simulation (`tr_validateRALinkedStmt_logged`) -/

private theorem tr_exec_load_step {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {writable : List MemRange} {havoc : RAHavoc}
    {init : MemAbiInitState} {stackLimit : Nat}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {lw : LoadWidth} {addr : BitVec 64} {w : World} {st : RALinkedState}
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hauth : inAnyRangeSpanB addr lw.byteWidth init.readable = true)
    (hrun : st.halted = false) (hpc : st.pc = pc)
    (haddr : st.regs .rax + st.regs .rcx = addr)
    (hheap : ∀ a : BitVec 64, ¬ inStackRegion init.rsp0 stackLimit a → st.mem a = w.mem a)
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeBytesAt (encodeLinkedInst (loadMemCoreInst lw)) cur rest pc = .ok c1 r1 pc1) :
    StepRALinkedWithEvents cfg image callees init.readable writable havoc
      (protectedReadEvents cfg.protectedRegions addr lw.byteWidth) st
      { st with regs := updateReg st.regs .rax (readLoadWidth w.mem addr lw), pc := pc1 } ∧
    CursorMatches image c1 r1 pc1 := by
  have hreadEq := readLoadWidth_congr_outside_stack hdisj hheap hauth
  cases lw with
  | u8 =>
    have hwf : wfLinkedInst (loadMemCoreInst .u8) := by simp [loadMemCoreInst, wfLinkedInst]
    obtain ⟨hs, hm1⟩ := tr_exec_single_nonCall (cfg := cfg) (callees := callees)
      (readable := init.readable) (writable := writable) (havoc := havoc)
      (st' := { st with regs := updateReg st.regs .rax (readLoadWidth w.mem addr .u8), pc := pc1 })
      hm hcon hwf hrun hpc (by
        simp only [loadMemCoreInst, stepRANonCall, SubWidth.toLoadWidth, haddr, hauth, hreadEq]
        rfl)
    simpa [loadMemCoreInst, raNonCallStepEvents, SubWidth.toLoadWidth, haddr] using And.intro hs hm1
  | u16 =>
    have hwf : wfLinkedInst (loadMemCoreInst .u16) := by simp [loadMemCoreInst, wfLinkedInst]
    obtain ⟨hs, hm1⟩ := tr_exec_single_nonCall (cfg := cfg) (callees := callees)
      (readable := init.readable) (writable := writable) (havoc := havoc)
      (st' := { st with regs := updateReg st.regs .rax (readLoadWidth w.mem addr .u16), pc := pc1 })
      hm hcon hwf hrun hpc (by
        simp only [loadMemCoreInst, stepRANonCall, SubWidth.toLoadWidth, haddr, hauth, hreadEq]
        rfl)
    simpa [loadMemCoreInst, raNonCallStepEvents, SubWidth.toLoadWidth, haddr] using And.intro hs hm1
  | u32 =>
    have hwf : wfLinkedInst (loadMemCoreInst .u32) := by simp [loadMemCoreInst, wfLinkedInst]
    obtain ⟨hs, hm1⟩ := tr_exec_single_nonCall (cfg := cfg) (callees := callees)
      (readable := init.readable) (writable := writable) (havoc := havoc)
      (st' := { st with regs := updateReg st.regs .rax (readLoadWidth w.mem addr .u32), pc := pc1 })
      hm hcon hwf hrun hpc (by
        simp only [loadMemCoreInst, stepRANonCall, SubWidth.toLoadWidth, haddr, hauth, hreadEq]
        rfl)
    simpa [loadMemCoreInst, raNonCallStepEvents, SubWidth.toLoadWidth, haddr] using And.intro hs hm1
  | u64 =>
    have hwf : wfLinkedInst (loadMemCoreInst .u64) := by simp [loadMemCoreInst, wfLinkedInst, wfInst]
    have hreadU64 : readMem64Le st.mem addr = readLoadWidth w.mem addr .u64 := by
      rw [readMem64Le_eq_readU64]; exact hreadEq
    have hauth8 : inAnyRangeSpanB addr 8 init.readable = true := hauth
    obtain ⟨hs, hm1⟩ := tr_exec_single_nonCall (cfg := cfg) (callees := callees)
      (readable := init.readable) (writable := writable) (havoc := havoc)
      (st' := { st with regs := updateReg st.regs .rax (readLoadWidth w.mem addr .u64), pc := pc1 })
      hm hcon hwf hrun hpc (by
        simp only [loadMemCoreInst, stepRANonCall, haddr, hauth8, hreadU64]
        rfl)
    simpa [loadMemCoreInst, raNonCallStepEvents, LoadWidth.byteWidth, haddr] using And.intro hs hm1

private theorem tr_exec_store_step {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {writable : List MemRange} {havoc : RAHavoc}
    {prog : StoreWorldProg} {plan : RALinkedPlan}
    {init : MemAbiInitState} {stackLimit : Nat}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {valid : List Nat} {env : SlotEnv} {w : World}
    {sw : StoreWidth} {addr val : BitVec 64} {st : RALinkedState}
    (hwfPlan : wfRALinkedPlan plan prog = true)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hfit : raPlanCallerStack plan ≤ stackLimit)
    (hauth : inAnyRangeSpanB addr sw.byteWidth writable = true)
    (haddr : st.regs .rax + st.regs .rcx = addr)
    (hval : st.regs .rdx = val)
    (hrel : RATraceRel plan init stackLimit pc valid env w st)
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeBytesAt (encodeLinkedInst (storeMemCoreInst sw)) cur rest pc = .ok c1 r1 pc1) :
    StepRALinkedWithEvents cfg image callees init.readable writable havoc
      (protectedWriteEvents cfg.protectedRegions addr sw.byteWidth val) st
      { st with mem := writeStoreWidth st.mem addr sw val, pc := pc1 } ∧
    RATraceRel plan init stackLimit pc1 valid env { mem := writeStoreWidth w.mem addr sw val }
      { st with mem := writeStoreWidth st.mem addr sw val, pc := pc1 } ∧
    CursorMatches image c1 r1 pc1 := by
  have hwfU := tr_wfRALinkedPlan_unpack hwfPlan
  have hlim := hdisj.1
  have hunif := writeStoreWidth_unified_step hdisj hrel.heapAgree (val := val) hauth
  have hstepPair :
      StepRALinkedWithEvents cfg image callees init.readable writable havoc
        (protectedWriteEvents cfg.protectedRegions addr sw.byteWidth val) st
        { st with mem := writeStoreWidth st.mem addr sw val, pc := pc1 } ∧
      CursorMatches image c1 r1 pc1 := by
    cases sw with
    | u8 =>
      have hwf : wfLinkedInst (storeMemCoreInst .u8) := by simp [storeMemCoreInst, wfLinkedInst]
      obtain ⟨hs, hm1⟩ := tr_exec_single_nonCall (cfg := cfg) (callees := callees)
        (readable := init.readable) (writable := writable) (havoc := havoc)
        (st' := { st with mem := writeStoreWidth st.mem addr .u8 val, pc := pc1 })
        hm hcon hwf hrel.notHalted hrel.pcEq (by
          simp only [storeMemCoreInst, stepRANonCall, SubWidth.toStoreWidth, haddr, hauth, hval]
          rfl)
      simpa [storeMemCoreInst, raNonCallStepEvents, SubWidth.toStoreWidth, haddr, hval] using And.intro hs hm1
    | u16 =>
      have hwf : wfLinkedInst (storeMemCoreInst .u16) := by simp [storeMemCoreInst, wfLinkedInst]
      obtain ⟨hs, hm1⟩ := tr_exec_single_nonCall (cfg := cfg) (callees := callees)
        (readable := init.readable) (writable := writable) (havoc := havoc)
        (st' := { st with mem := writeStoreWidth st.mem addr .u16 val, pc := pc1 })
        hm hcon hwf hrel.notHalted hrel.pcEq (by
          simp only [storeMemCoreInst, stepRANonCall, SubWidth.toStoreWidth, haddr, hauth, hval]
          rfl)
      simpa [storeMemCoreInst, raNonCallStepEvents, SubWidth.toStoreWidth, haddr, hval] using And.intro hs hm1
    | u32 =>
      have hwf : wfLinkedInst (storeMemCoreInst .u32) := by simp [storeMemCoreInst, wfLinkedInst]
      obtain ⟨hs, hm1⟩ := tr_exec_single_nonCall (cfg := cfg) (callees := callees)
        (readable := init.readable) (writable := writable) (havoc := havoc)
        (st' := { st with mem := writeStoreWidth st.mem addr .u32 val, pc := pc1 })
        hm hcon hwf hrel.notHalted hrel.pcEq (by
          simp only [storeMemCoreInst, stepRANonCall, SubWidth.toStoreWidth, haddr, hauth, hval]
          rfl)
      simpa [storeMemCoreInst, raNonCallStepEvents, SubWidth.toStoreWidth, haddr, hval] using And.intro hs hm1
    | u64 =>
      have hwf : wfLinkedInst (storeMemCoreInst .u64) := by simp [storeMemCoreInst, wfLinkedInst, wfInst]
      have hwrU64 : writeMem64Le st.mem addr val = writeStoreWidth st.mem addr .u64 val :=
        writeMem64Le_eq_writeU64 st.mem addr val
      have hauth8 : inAnyRangeSpanB addr 8 writable = true := hauth
      obtain ⟨hs, hm1⟩ := tr_exec_single_nonCall (cfg := cfg) (callees := callees)
        (readable := init.readable) (writable := writable) (havoc := havoc)
        (st' := { st with mem := writeStoreWidth st.mem addr .u64 val, pc := pc1 })
        hm hcon hwf hrel.notHalted hrel.pcEq (by
          simp only [storeMemCoreInst, stepRANonCall, haddr, hauth8, hval, hwrU64]
          rfl)
      simpa [storeMemCoreInst, raNonCallStepEvents, StoreWidth.byteWidth, haddr, hval] using And.intro hs hm1
  refine ⟨hstepPair.1, ?_, hstepPair.2⟩
  refine {
    notHalted := hrel.notHalted
    pcEq := rfl
    rspEq := hrel.rspEq
    stackDepthEq := hrel.stackDepthEq
    rbpEq := hrel.rbpEq
    slotsMatch := by
      intro s hs
      have hsm := hrel.slotsMatch s hs
      cases hloc : plan.loc? s with
      | none => rw [hloc] at hsm; exact hsm
      | some loc =>
        rw [hloc] at hsm
        cases loc with
        | reg _ | const _ => exact hsm
        | spill d =>
          dsimp only at hsm ⊢
          have hwl := hwfU.2.2.2.2.2.2.2.2.2.1 s (.spill d) hloc
          simp only [wfRALinkedSlotLoc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwl
          rcases hwl with ⟨⟨⟨hd8, hdfb⟩, _⟩, _⟩
          have hfbPos : plan.frameBytes > 0 := by omega
          have hrbp : st.regs .rbp = init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8) := by
            have hr := hrel.rbpEq; simp only [hfbPos, ↓reduceIte] at hr; exact hr
          have haddrD : st.regs .rbp - BitVec.ofNat 64 d =
              init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8 + d) := by
            rw [hrbp, tr_bv64_sub_ofNat_sub_ofNat]
          have hoffLe : 8 * plan.savedRegs.length + 8 + d ≤ stackLimit := by
            unfold raPlanCallerStack at hfit; simp only [hfbPos, ↓reduceIte] at hfit; omega
          have hcongr : ∀ k : Nat, k < 8 →
              writeStoreWidth st.mem addr sw val (st.regs .rbp - BitVec.ofNat 64 d + BitVec.ofNat 64 k) =
              st.mem (st.regs .rbp - BitVec.ofNat 64 d + BitVec.ofNat 64 k) := fun k hk => by
            rw [haddrD]
            exact hunif.1 _ (tr_stackSlot_in_stackRegion init.rsp0 hlim hoffLe k hk)
          rw [readMem64Le_congr hcongr]
          exact hsm
    heapAgree := fun a hout => hunif.2 a hout
  }

private theorem tr_exec_callSite {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {writable : List MemRange} {havoc : RAHavoc}
    {prog : StoreWorldProg} {plan : RALinkedPlan}
    {init : MemAbiInitState} {stackLimit maxCalleeBudget : Nat}
    {cur cEnd : List UInt8} {rest rEnd : List (List UInt8)} {pc pcEnd : Nat}
    {valid validEnd : List Nat} {env : SlotEnv} {w : World} {st : RALinkedState}
    {dst calleeIdx : Nat} {calleeHash : String} {args : List Nat}
    (hwfPlan : wfRALinkedPlan plan prog = true)
    (halignEntry : init.rsp0.toNat % 16 = 8)
    (hcallerAlign : raPlanCallerStack plan % 16 = 8)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hbudgetLe : raPlanCallerStack plan + maxCalleeBudget ≤ stackLimit)
    (hplaced : ∀ lc ∈ callees, hasBytesAt image lc.targetOff lc.calleeBytes)
    (hiface : ∀ lc ∈ callees, CalleeInterfaceHolds lc)
    (hcfg : RAConfigOK cfg callees init writable stackLimit)
    (hcalStack : match (callees.map RALinkedCallee.toLinkEntry)[calleeIdx]? with
                 | some e => 8 + e.contract.calleeStackBytes ≤ maxCalleeBudget
                 | none => True)
    (hsafe : ∃ e, (callees.map RALinkedCallee.toLinkEntry)[calleeIdx]? = some e ∧
      e.contract.precond
        (evalArgAt env args 0) (evalArgAt env args 1)
        (evalArgAt env args 2) (evalArgAt env args 3)
        w.mem init.readable writable)
    (hrel : RATraceRel plan init stackLimit pc valid env w st)
    (hm : CursorMatches image cur rest pc)
    (hval : validateRALinkedStmt plan (callees.map RALinkedCallee.toLinkEntry)
        (.callSW dst calleeIdx calleeHash args) cur rest pc valid = .ok cEnd rEnd pcEnd validEnd) :
    let rEv := evalStoreWorldStmtWithEvents cfg (callees.map RALinkedCallee.toLinkEntry)
        (.callSW dst calleeIdx calleeHash args) env w
    ∃ (n : Nat) (st' : RALinkedState),
      ExecRALinkedWithEvents cfg image callees init.readable writable havoc n rEv.2.2 st st' ∧
      RATraceRel plan init stackLimit pcEnd validEnd rEv.1 rEv.2.1 st' ∧
      CursorMatches image cEnd rEnd pcEnd := by
  dsimp only
  have hlim := hdisj.1
  have hrspGe := hdisj.2.1
  have hfit : raPlanCallerStack plan ≤ stackLimit := by omega
  have hwfU := tr_wfRALinkedPlan_unpack hwfPlan
  simp only [validateRALinkedStmt] at hval
  cases hget : (callees.map RALinkedCallee.toLinkEntry)[calleeIdx]? with
  | none => rw [hget] at hval; cases hval
  | some e =>
    rw [hget] at hval
    cases hlocD : plan.loc? dst with
    | none => rw [hlocD] at hval; cases hval
    | some locD =>
      rw [hlocD] at hval; dsimp only at hval
      split at hval
      · rename_i hmeta
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmeta
        rcases hmeta with ⟨⟨hhash, harity⟩, hargsLe4⟩
        cases hstI : storeRegToLocInsts .rax locD with
        | none => rw [hstI] at hval; cases hval
        | some stInsts =>
          rw [hstI] at hval; dsimp only at hval
          cases hargsVal : validateCallArgLoads plan valid raArgGprs args cur rest pc with
          | err => rw [hargsVal] at hval; cases hval
          | ok c1 r1 pc1 =>
            rw [hargsVal] at hval; dsimp only at hval
            split at hval
            · rename_i hrelOk
              simp only [beq_iff_eq] at hrelOk
              cases hcallBytes : consumeBytesAt (encodeLinkedInst (.callRel32 (BitVec.ofInt 32 ((e.targetOff : Int) - ((pc1 + 5 : Nat) : Int))))) c1 r1 pc1 with
              | err => rw [hcallBytes] at hval; cases hval
              | ok c2 r2 pc2 =>
                rw [hcallBytes] at hval; dsimp only at hval
                cases hstCon : consumeLinkedInsts stInsts c2 r2 pc2 with
                | err => rw [hstCon] at hval; cases hval
                | ok c3 r3 pc3 =>
                  rw [hstCon] at hval; simp only [ScanValRes.ok.injEq] at hval
                  rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                  have hgetMap : (callees.map RALinkedCallee.toLinkEntry)[calleeIdx]? =
                      Option.map RALinkedCallee.toLinkEntry callees[calleeIdx]? := List.getElem?_map ..
                  rw [hgetMap] at hget
                  cases hlcGet : callees[calleeIdx]? with
                  | none => rw [hlcGet] at hget; cases hget
                  | some lc =>
                    rw [hlcGet] at hget; injection hget with hlcEq; subst hlcEq
                    have hlcMem : lc ∈ callees := List.mem_of_getElem? hlcGet
                    obtain ⟨hresLc, hfrmLc, hlocLc⟩ := hiface lc hlcMem
                    have hbytesLc : hasBytesAt image lc.targetOff lc.calleeBytes := hplaced lc hlcMem
                    have hstackLc : 8 + lc.contract.calleeStackBytes ≤ maxCalleeBudget := by
                      rw [hgetMap, hlcGet] at hcalStack; exact hcalStack
                    -- 1. Argument loads (`[]` events)
                    obtain ⟨n1, st1, hex1, _, hargVals, hrel1, hm1⟩ :=
                      tr_exec_validateCallArgLoads (cfg := cfg) (callees := callees) (readable := init.readable)
                        (writable := writable) (havoc := havoc) hwfPlan hlim hfit hcfg.stackDisj
                        raArgGprs args cur c1 rest r1 pc pc1 st
                        rfl (by intro r hr; simp [raArgGprs] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide)
                        hrel hm hargsVal
                    -- 2. Logged `callRel32`
                    dsimp only [RALinkedCallee.toLinkEntry] at hcallBytes hrelOk hhash harity
                    obtain ⟨hbCall, hm2, hpc2Eq, _⟩ := tr_cursorMatches_consumeAt hm1 hcallBytes
                    have hlenCall : (encodeLinkedInst (.callRel32 (BitVec.ofInt 32 ((lc.targetOff : Int) - ((pc1 + 5 : Nat) : Int))))).length = 5 := rfl
                    rw [hlenCall] at hpc2Eq
                    have hdecCall : decodeLinkedAt image st1.pc =
                        some (.callRel32 (BitVec.ofInt 32 ((lc.targetOff : Int) - ((pc1 + 5 : Nat) : Int))), pc2) := by
                      rw [hrel1.pcEq, hpc2Eq, ← hlenCall]
                      exact decodeLinkedAt_of_hasBytesAt image pc1 _ trivial hbCall
                    have hrsp1Nat : (st1.regs .rsp).toNat = init.rsp0.toNat - raPlanCallerStack plan := by
                      rw [hrel1.rspEq, BitVec.toNat_sub, BitVec.toNat_ofNat]
                      have hmod : raPlanCallerStack plan % 2 ^ 64 = raPlanCallerStack plan := Nat.mod_eq_of_lt (by omega)
                      rw [hmod]; have := init.rsp0.isLt; omega
                    have halign1 : (st1.regs .rsp).toNat % 16 = 0 := by omega
                    let childRsp0 := st1.regs .rsp - 8#64
                    have hchildRsp0Eq : childRsp0 = init.rsp0 - BitVec.ofNat 64 (raPlanCallerStack plan + 8) := by
                      dsimp only [childRsp0]
                      rw [hrel1.rspEq, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, tr_bv64_sub_ofNat_sub_ofNat]
                    have hchildAlign : childRsp0.toNat % 16 = 8 := tr_sub8_mod16 (st1.regs .rsp) halign1
                    let memPushed := writeMem64Le st1.mem childRsp0 (BitVec.ofNat 64 pc2)
                    have hmemPushedOut : ∀ a : BitVec 64, ¬ inStackRegion init.rsp0 stackLimit a →
                        memPushed a = w.mem a := by
                      intro a hout; dsimp only [memPushed]
                      rw [hchildRsp0Eq, tr_writeStackSlot_outside_stack hlim (by omega) st1.mem _ a hout]
                      exact hrel1.heapAgree a hout
                    have hagRW : memAgreeOn (init.readable ++ writable) memPushed w.mem :=
                      memAgreeOn_rw_of_outside_stack hdisj hmemPushedOut
                    have hargEq : ∀ i : Nat, i < lc.contract.arity →
                        (match i with | 0 => st1.regs .rdi | 1 => st1.regs .rsi | 2 => st1.regs .rdx | _ => st1.regs .rcx) =
                        evalArgAt env args i := by
                      intro i hi
                      have hiA : i < args.length := by omega
                      have hv := hargVals i hiA
                      cases hgi : args[i]? with
                      | none => have hlt := List.getElem?_eq_none_iff.mp hgi; omega
                      | some s =>
                        have hev : evalArgAt env args i = env s := by simp [evalArgAt, hgi]
                        rw [hev]
                        cases i with
                        | zero => simpa [raArgGprs, hgi] using hv
                        | succ i1 =>
                          cases i1 with
                          | zero => simpa [raArgGprs, hgi] using hv
                          | succ i2 =>
                            cases i2 with
                            | zero => simpa [raArgGprs, hgi] using hv
                            | succ i3 =>
                              cases i3 with
                              | zero => simpa [raArgGprs, hgi] using hv
                              | succ i4 => omega
                    have harityOk := lc.contract.arity_ok
                      (st1.regs .rdi) (st1.regs .rsi) (st1.regs .rdx) (st1.regs .rcx)
                      (evalArgAt env args 0) (evalArgAt env args 1)
                      (evalArgAt env args 2) (evalArgAt env args 3)
                      w.mem init.readable writable
                      (fun h => hargEq 0 h) (fun h => hargEq 1 h)
                      (fun h => hargEq 2 h) (fun h => hargEq 3 h)
                    have hpreW : lc.contract.precond
                        (evalArgAt env args 0) (evalArgAt env args 1)
                        (evalArgAt env args 2) (evalArgAt env args 3)
                        w.mem init.readable writable := by
                      rcases hsafe with ⟨e', hget', hpre'⟩
                      rw [hgetMap, hlcGet] at hget'; injection hget' with heq; subst heq; exact hpre'
                    have hpreRegW : lc.contract.precond
                        (st1.regs .rdi) (st1.regs .rsi) (st1.regs .rdx) (st1.regs .rcx)
                        w.mem init.readable writable := harityOk.1.mpr hpreW
                    have hagRW_symm : ∀ a, (∃ r ∈ init.readable ++ writable, inRange a r) → w.mem a = memPushed a :=
                      fun a ha => (hagRW a ha).symm
                    obtain ⟨hprePushed, hretLoc, hmemLoc⟩ := hlocLc
                      (st1.regs .rdi) (st1.regs .rsi) (st1.regs .rdx) (st1.regs .rcx)
                      w.mem memPushed init.readable writable hagRW_symm hpreRegW
                    let cInit : MemAbiInitState := {
                      rdi := st1.regs .rdi, rsi := st1.regs .rsi, rdx := st1.regs .rdx, rcx := st1.regs .rcx,
                      rax0 := st1.regs .rax, rbx0 := st1.regs .rbx, rbp0 := st1.regs .rbp,
                      r8_0 := st1.regs .r8, r9_0 := st1.regs .r9, r10_0 := st1.regs .r10, r11_0 := st1.regs .r11,
                      r12_0 := st1.regs .r12, r13_0 := st1.regs .r13,
                      r14_0 := st1.regs .r14, r15_0 := st1.regs .r15,
                      zf0 := st1.flags.zf, sf0 := st1.flags.sf, of0 := st1.flags.of_, cf0 := st1.flags.cf,
                      rsp0 := childRsp0, retAddr := BitVec.ofNat 64 pc2,
                      mem0 := memPushed, readable := init.readable }
                    have hchildDisj : StackMemDisjoint childRsp0 lc.contract.calleeStackBytes init.readable writable := by
                      rw [hchildRsp0Eq]; exact StackMemDisjoint.sub_child hdisj (by omega)
                    obtain ⟨fuel, childPeak, cPost, _, _, hexLc, hpkLc, hraxPost, hmemPost,
                      hrbxP, hrbpP, hr12P, hr13P, hr14P, hr15P, hrspPost, hretPost, _, _⟩ :=
                      hresLc cInit writable hchildAlign hchildDisj hprePushed
                    have hrspPostEq : cPost.rsp = st1.regs .rsp := by
                      rw [hrspPost]; dsimp only [cInit, childRsp0]; exact BitVec.sub_add_cancel _ _
                    -- Exact equality of `raCallStepEvents` and source `cfg.calleeEvents`!
                    have hltGet : (callees.map RALinkedCallee.toLinkEntry)[calleeIdx]? = some lc.toLinkEntry := by
                      rw [hgetMap, hlcGet]; rfl
                    have hcallEvEq : raCallStepEvents cfg calleeIdx pc2 st1 =
                        cfg.calleeEvents calleeIdx
                          (evalArgAt env args 0) (evalArgAt env args 1)
                          (evalArgAt env args 2) (evalArgAt env args 3) w.mem := by
                      unfold raCallStepEvents; dsimp only
                      have hpushNil : protectedWriteEvents cfg.protectedRegions (st1.regs .rsp - 8#64) 8 (BitVec.ofNat 64 pc2) = [] := by
                        have hcr : st1.regs .rsp - 8#64 = init.rsp0 - BitVec.ofNat 64 (raPlanCallerStack plan + 8) := hchildRsp0Eq
                        rw [hcr]
                        exact tr_protectedWriteEvents_stackSlot_nil hlim (by omega) _ hcfg.stackDisj
                      rw [hpushNil, List.nil_append]
                      have hmemEv := (hcfg.memLocal calleeIdx lc.toLinkEntry hltGet
                        (st1.regs .rdi) (st1.regs .rsi) (st1.regs .rdx) (st1.regs .rcx)
                        w.mem memPushed hagRW_symm hpreRegW).symm
                      have harEv := hcfg.arityOk calleeIdx lc.toLinkEntry hltGet
                        (st1.regs .rdi) (st1.regs .rsi) (st1.regs .rdx) (st1.regs .rcx)
                        (evalArgAt env args 0) (evalArgAt env args 1)
                        (evalArgAt env args 2) (evalArgAt env args 3) w.mem
                        (fun h => hargEq 0 h) (fun h => hargEq 1 h)
                        (fun h => hargEq 2 h) (fun h => hargEq 3 h)
                      exact hmemEv.trans harEv
                    let st2 : RALinkedState := {
                      regs := applyCallPostRegs cPost (havoc.callerSaved st1.callCount)
                      flags := havoc.flags st1.callCount
                      mem := fun a =>
                        if inStackRegionB childRsp0 lc.contract.calleeStackBytes a
                        then havoc.childStack st1.callCount a
                        else cPost.mem a
                      pc := pc2
                      halted := false
                      retPc := st1.retPc
                      stackDepth := st1.stackDepth
                      peakStack := Nat.max st1.peakStack (st1.stackDepth + 8 + childPeak)
                      callCount := st1.callCount + 1 }
                    have hstepCall : StepRALinkedWithEvents cfg image callees init.readable writable havoc
                        (cfg.calleeEvents calleeIdx
                          (evalArgAt env args 0) (evalArgAt env args 1)
                          (evalArgAt env args 2) (evalArgAt env args 3) w.mem) st1 st2 := by
                      rw [← hcallEvEq]
                      exact StepRALinkedWithEvents.callRel32 st1 _ pc2 lc.targetOff calleeIdx lc fuel childPeak cPost
                        hrel1.notHalted hdecCall halign1 (by rw [hpc2Eq]; exact hrelOk)
                        hlcGet rfl hbytesLc hchildDisj hprePushed ⟨hexLc, hpkLc, hretPost, hrspPostEq⟩
                    -- Caller frame intact across child call
                    have hchildDisjCF := childStack_disjoint_callerFrame (rsp0 := init.rsp0)
                      (callerStack := raPlanCallerStack plan) (childStack := lc.contract.calleeStackBytes) (stackLimit := stackLimit)
                      hlim (by omega)
                    rw [← hchildRsp0Eq] at hchildDisjCF
                    have hcallerFrameIntact : ∀ a : BitVec 64,
                        inAddrRange (init.rsp0 - BitVec.ofNat 64 (raPlanCallerStack plan))
                          (raPlanCallerStack plan + 8) a →
                        st2.mem a = st1.mem a := by
                      intro a hinCF; dsimp only [st2]
                      have hnotChild : inStackRegionB childRsp0 lc.contract.calleeStackBytes a = false := by
                        cases hb : inStackRegionB childRsp0 lc.contract.calleeStackBytes a with
                        | false => rfl
                        | true =>
                          have hinC := (inStackRegionB_iff childRsp0 lc.contract.calleeStackBytes (by omega) a).mp hb
                          exact absurd hinCF (hchildDisjCF.2 a hinC)
                      simp only [hnotChild, Bool.false_eq_true, ↓reduceIte]
                      rw [hmemPost a]
                      have hinStack := tr_callerFrame_sub_stackRegion hlim hfit hinCF
                      have hnotW := stackRegion_not_in_writable hdisj hinStack
                      rw [hfrmLc _ _ _ _ memPushed init.readable writable hprePushed a hnotW]
                      apply writeMem64Le_outside
                      intro k hk heq; subst heq
                      have hinChildRet : inStackRegion childRsp0 lc.contract.calleeStackBytes (childRsp0 + BitVec.ofNat 64 k) := by
                        refine ⟨lc.contract.calleeStackBytes + k, by omega, ?_⟩
                        have hsum : BitVec.ofNat 64 (lc.contract.calleeStackBytes + k) = BitVec.ofNat 64 lc.contract.calleeStackBytes + BitVec.ofNat 64 k := by
                          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [← Nat.add_mod]
                        rw [hsum, ← BitVec.add_assoc, BitVec.sub_add_cancel]
                      exact hchildDisjCF.2 _ hinChildRet hinCF
                    have hheap2 : ∀ a : BitVec 64, ¬ inStackRegion init.rsp0 stackLimit a →
                        st2.mem a = lc.contract.specMem
                          (evalArgAt env args 0) (evalArgAt env args 1)
                          (evalArgAt env args 2) (evalArgAt env args 3) w.mem a := by
                      intro a hout; dsimp only [st2]
                      have hnotChild : inStackRegionB childRsp0 lc.contract.calleeStackBytes a = false := by
                        cases hb : inStackRegionB childRsp0 lc.contract.calleeStackBytes a with
                        | false => rfl
                        | true =>
                          have hinC := (inStackRegionB_iff childRsp0 lc.contract.calleeStackBytes (by omega) a).mp hb
                          exact absurd (hchildDisjCF.1 a hinC) hout
                      simp only [hnotChild, Bool.false_eq_true, ↓reduceIte]
                      rw [hmemPost a]
                      by_cases hinW : ∃ r ∈ writable, inRange a r
                      · have h1 := (hmemLoc a hinW).symm
                        have h2 := congrFun harityOk.2.2 a
                        exact h1.trans h2
                      · have hnotW : ∀ r ∈ writable, ¬ inRange a r := fun r hr h => hinW ⟨r, hr, h⟩
                        rw [hfrmLc _ _ _ _ memPushed init.readable writable hprePushed a hnotW,
                            hfrmLc _ _ _ _ w.mem init.readable writable hpreW a hnotW]
                        exact hmemPushedOut a hout
                    have hrel2 : RATraceRel plan init stackLimit pc2 (filterCallPreserved plan valid) env
                        { mem := lc.contract.specMem (evalArgAt env args 0) (evalArgAt env args 1)
                            (evalArgAt env args 2) (evalArgAt env args 3) w.mem } st2 := by
                      refine {
                        notHalted := rfl
                        pcEq := rfl
                        rspEq := by dsimp only [st2, applyCallPostRegs]; rw [hrspPostEq]; exact hrel1.rspEq
                        stackDepthEq := hrel1.stackDepthEq
                        rbpEq := by dsimp only [st2, applyCallPostRegs]; rw [hrbpP]; exact hrel1.rbpEq
                        slotsMatch := by
                          intro s hs
                          rcases tr_mem_filterCallPreserved.mp hs with ⟨hsV, sLoc, hsLoc, hcp⟩
                          have hsm := hrel1.slotsMatch s hsV; rw [hsLoc] at hsm ⊢
                          cases sLoc with
                          | reg rs =>
                            dsimp only [RALinkedSlotLoc.isCallPreserved] at hcp
                            dsimp only [st2, applyCallPostRegs]
                            cases rs with
                            | rbx => exact hrbxP.trans hsm
                            | r12 => exact hr12P.trans hsm
                            | r13 => exact hr13P.trans hsm
                            | r14 => exact hr14P.trans hsm
                            | r15 => exact hr15P.trans hsm
                            | rax | rcx | rdx | rsp | rbp | rsi | rdi | r8 | r9 | r10 | r11 =>
                              cases hcp
                          | spill ds =>
                            dsimp only at hsm ⊢
                            have hws := hwfU.2.2.2.2.2.2.2.2.2.1 s (.spill ds) hsLoc
                            simp only [wfRALinkedSlotLoc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hws
                            rcases hws with ⟨⟨⟨hd8, hdfb⟩, _⟩, _⟩
                            have hfbPos : plan.frameBytes > 0 := by omega
                            have hrbp1 : st1.regs .rbp = init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8) := by
                              have hr := hrel1.rbpEq; simp only [hfbPos, ↓reduceIte] at hr; exact hr
                            have hrbp2 : st2.regs .rbp = st1.regs .rbp := by dsimp only [st2, applyCallPostRegs]; exact hrbpP
                            have haddrD : st1.regs .rbp - BitVec.ofNat 64 ds =
                                init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8 + ds) := by
                              rw [hrbp1, tr_bv64_sub_ofNat_sub_ofNat]
                            have hoffLe : 8 * plan.savedRegs.length + 8 + ds ≤ raPlanCallerStack plan := by
                              unfold raPlanCallerStack; simp only [hfbPos, ↓reduceIte]; omega
                            rw [hrbp2, haddrD]
                            rw [readMem64Le_congr (fun k hk => hcallerFrameIntact _
                              (tr_stackSlot_in_callerFrame init.rsp0 (by omega) hoffLe k hk)), ← haddrD]
                            exact hsm
                          | const _ => exact hsm
                        heapAgree := hheap2
                      }
                    -- 3. Post-call store `rax -> dst` (`[]` events)
                    have hraxEq : st2.regs .rax = lc.contract.specRet
                        (evalArgAt env args 0) (evalArgAt env args 1)
                        (evalArgAt env args 2) (evalArgAt env args 3) w.mem := by
                      dsimp only [st2, applyCallPostRegs]
                      rw [hraxPost, ← hretLoc, harityOk.2.1]
                    obtain ⟨n3, st3, hex3, _, hrel3, hm3⟩ :=
                      tr_exec_storeRegToLocInsts (cfg := cfg) (callees := callees)
                        (readable := init.readable) (writable := writable) (havoc := havoc)
                        hwfPlan hlim hfit hcfg.stackDisj ⟨rfl, by decide, by decide⟩ hraxEq hlocD hstI hrel2 hm2 hstCon
                    have hexAll := tr_trans_nil_left hex1 (tr_trans_nil_right (.single hstepCall) hex3)
                    refine ⟨n1 + (1 + n3), st3, ?_, ?_, hm3⟩
                    · simp only [evalStoreWorldStmtWithEvents, hltGet]; exact hexAll
                    · simp only [evalStoreWorldStmtWithEvents, hltGet]; exact hrel3
            · cases hval
      · cases hval

private theorem tr_exec_forLoop_iter {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {writable : List MemRange} {havoc : RAHavoc}
    {prog : StoreWorldProg} {plan : RALinkedPlan}
    {init : MemAbiInitState} {stackLimit : Nat}
    {body : StoreWorldStmt} {countSlot iterSlot : Nat} {locCnt locIter : RALinkedSlotLoc}
    {pcHead pc2 pcBodyStart pcInc pcExit : Nat}
    {cHead c2 cBody cInc : List UInt8} {rHead r2 rBody rInc : List (List UInt8)}
    {relExit relBack : BitVec 32} {loopInv : List Nat} {incInsts : List LinkedX86Inst}
    (hwfPlan : wfRALinkedPlan plan prog = true)
    (hlim : stackLimit + 8 < 2 ^ 64)
    (hfit : raPlanCallerStack plan ≤ stackLimit)
    (hstkDisj : ProtectedRegionsDisjointFromStack cfg.protectedRegions init.rsp0 stackLimit)
    (hcntNotW : swSlotNotWritten countSlot body = true)
    (hiterNotW : swSlotNotWritten iterSlot body = true)
    (hneCI : countSlot ≠ iterSlot)
    (hlocCnt : plan.loc? countSlot = some locCnt)
    (hlocIter : plan.loc? iterSlot = some locIter)
    (hcntMem : countSlot ∈ loopInv) (hiterMem : iterSlot ∈ loopInv)
    (hiterUnaliased : ∀ s ∈ loopInv, s ≠ iterSlot →
      ∃ sLoc, plan.loc? s = some sLoc ∧ locIter.samePhysicalLoc sLoc = false)
    (hincDef : incInsts = match locIter with
      | .reg r => [.base (.incReg r)]
      | .spill d => [loadSpillInst .rax d, .base (.incReg .rax), storeSpillInst d .rax]
      | .const _ => [])
    (hnotConst : ∀ imm, locIter ≠ .const imm)
    (hmHead : CursorMatches image cHead rHead pcHead)
    (hcmp : consumeLinkedInsts (loadLocToRegInsts .rax locIter ++ loadLocToRegInsts .rcx locCnt ++
        [.base (.cmpRR .rax .rcx)]) cHead rHead pcHead = .ok c2 r2 pc2)
    (hbJae : hasBytesAt image pc2 (encodeLinkedInst (.base (.jccRel32 .uge relExit))))
    (hpcBodyEq : pcBodyStart = pc2 + 6)
    (hrelExit : applyRel32 pcBodyStart relExit = some pcExit)
    (hmInc : CursorMatches image cInc rInc pcInc)
    (hincCon : consumeLinkedInsts incInsts cInc rInc pcInc = .ok cBody rBody (pcExit - 5))
    (hbJmp : hasBytesAt image (pcExit - 5) (encodeLinkedInst (.base (.jmpRel32 relBack))))
    (hpcExitGe5 : 5 ≤ pcExit)
    (hrelBack : applyRel32 pcExit relBack = some pcHead)
    (hbodyExec : ∀ (e : SlotEnv) (w0 : World) (st0 : RALinkedState),
      SWStmtSafe (callees.map RALinkedCallee.toLinkEntry) init.readable writable body e w0 →
      RATraceRel plan init stackLimit pcBodyStart loopInv e w0 st0 →
      let rB := evalStoreWorldStmtWithEvents cfg (callees.map RALinkedCallee.toLinkEntry) body e w0
      ∃ (nb : Nat) (stB : RALinkedState),
        ExecRALinkedWithEvents cfg image callees init.readable writable havoc nb rB.2.2 st0 stB ∧
        RATraceRel plan init stackLimit pcInc loopInv rB.1 rB.2.1 stB) :
    let linkTable := callees.map RALinkedCallee.toLinkEntry
    let stepEval := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1) := evalStoreWorldStmt linkTable body e w0
      (updateSlot e1 iterSlot (i + 1#64), w1)
    let stepEvalEv := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1, ev1) := evalStoreWorldStmtWithEvents cfg linkTable body e w0
      (updateSlot e1 iterSlot (i + 1#64), w1, ev1)
    let stepSafe := fun (_ : BitVec 64) (e : SlotEnv) (w0 : World) =>
      SWStmtSafe linkTable init.readable writable body e w0
    ∀ (k base : Nat) (e : SlotEnv) (w0 : World) (st : RALinkedState),
      base + k = (e countSlot).toNat →
      (e countSlot).toNat < 2 ^ 62 →
      e iterSlot = BitVec.ofNat 64 base →
      SWForIterSafe stepEval stepSafe base k e w0 →
      RATraceRel plan init stackLimit pcHead loopInv e w0 st →
      let rL := evalSWForIterWithEvents stepEvalEv base k e w0
      ∃ (n : Nat) (st' : RALinkedState),
        ExecRALinkedWithEvents cfg image callees init.readable writable havoc n rL.2.2 st st' ∧
        RATraceRel plan init stackLimit pcExit loopInv rL.1 rL.2.1 st' := by
  intro linkTable stepEval stepEvalEv stepSafe k
  induction k with
  | zero =>
    intro base e w0 st hsum hlt hiter _ hrel
    dsimp only [evalSWForIterWithEvents]
    obtain ⟨cA, rA, pcA, hcmp1, hcmpRest⟩ := tr_consumeLinkedInsts_append hcmp
    obtain ⟨cI, rI, pcI, hloadI, hloadC⟩ := tr_consumeLinkedInsts_append hcmp1
    obtain ⟨n1, f1, hex1, hmI⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
      (readable := init.readable) (writable := writable) (havoc := havoc)
      hwfPlan hlim hfit hstkDisj (by decide) hiterMem hlocIter hrel hmHead hloadI
    let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (e iterSlot), flags := f1, pc := pcI }
    have hrel1 : RATraceRel plan init stackLimit pcI loopInv e w0 st1 :=
      tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel
    obtain ⟨n2, f2, hex2, hmA⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
      (readable := init.readable) (writable := writable) (havoc := havoc)
      hwfPlan hlim hfit hstkDisj (by decide) hcntMem hlocCnt hrel1 hmI hloadC
    let st2 : RALinkedState := { st1 with regs := updateReg st1.regs .rcx (e countSlot), flags := f2, pc := pcA }
    have hrel2 : RATraceRel plan init stackLimit pcA loopInv e w0 st2 :=
      tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel1
    simp only [consumeLinkedInsts] at hcmpRest
    cases hcCmp : consumeBytesAt (encodeLinkedInst (.base (.cmpRR .rax .rcx))) cA rA pcA with
    | err => rw [hcCmp] at hcmpRest; cases hcmpRest
    | ok ca ra pca =>
      rw [hcCmp] at hcmpRest; injection hcmpRest with h1 h2 h3; subst h1 h2 h3
      have hrax2 : st2.regs .rax = e iterSlot := by dsimp only [st2, st1]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
      have hrcx2 : st2.regs .rcx = e countSlot := by dsimp only [st2]; exact updateReg_eq _ _ _
      let st3 : RALinkedState := { st2 with flags := flagsOfSub (e iterSlot) (e countSlot), pc := pca }
      obtain ⟨hs3, _⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := init.readable) (writable := writable) (havoc := havoc) (st := st2) (st' := st3)
        hmA hcCmp trivial hrel2.notHalted hrel2.pcEq (by simp [stepRANonCall, st3, hrax2, hrcx2]) rfl
      have hcondTrue : evalCond .uge (flagsOfSub (e iterSlot) (e countSlot)) = true := by
        unfold evalCond flagsOfSub
        have hnat : (e iterSlot).toNat = (e countSlot).toNat := by
          rw [hiter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        simp [hnat]
      have hdecJae : decodeLinkedAt image st3.pc = some (.base (.jccRel32 .uge relExit), pcBodyStart) := by
        dsimp only [st3]; rw [hpcBodyEq]
        exact decodeLinkedAt_of_hasBytesAt image pca (.base (.jccRel32 .uge relExit)) trivial hbJae
      let st4 : RALinkedState := { st3 with pc := pcExit }
      have hs4 : StepRALinkedWithEvents cfg image callees init.readable writable havoc [] st3 st4 :=
        StepRALinkedWithEvents.nonCall st3 st4 (.base (.jccRel32 .uge relExit)) pcBodyStart
          hrel2.notHalted hdecJae (by simp [stepRANonCall, st3, st4, hcondTrue, hrelExit])
      exact ⟨n1 + n2 + 1 + 1, st4,
        tr_trans_nil_left (tr_trans_nil_left (tr_trans_nil_left hex1 hex2) (.single hs3)) (.single hs4),
        { hrel2 with pcEq := rfl }⟩
  | succ k ih =>
    intro base e w0 st hsum hlt hiter ⟨hsBody, hrestSafe⟩ hrel
    dsimp only [evalSWForIterWithEvents]
    obtain ⟨cA, rA, pcA, hcmp1, hcmpRest⟩ := tr_consumeLinkedInsts_append hcmp
    obtain ⟨cI, rI, pcI, hloadI, hloadC⟩ := tr_consumeLinkedInsts_append hcmp1
    obtain ⟨n1, f1, hex1, hmI⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
      (readable := init.readable) (writable := writable) (havoc := havoc)
      hwfPlan hlim hfit hstkDisj (by decide) hiterMem hlocIter hrel hmHead hloadI
    let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (e iterSlot), flags := f1, pc := pcI }
    have hrel1 : RATraceRel plan init stackLimit pcI loopInv e w0 st1 :=
      tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel
    obtain ⟨n2, f2, hex2, hmA⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
      (readable := init.readable) (writable := writable) (havoc := havoc)
      hwfPlan hlim hfit hstkDisj (by decide) hcntMem hlocCnt hrel1 hmI hloadC
    let st2 : RALinkedState := { st1 with regs := updateReg st1.regs .rcx (e countSlot), flags := f2, pc := pcA }
    have hrel2 : RATraceRel plan init stackLimit pcA loopInv e w0 st2 :=
      tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel1
    simp only [consumeLinkedInsts] at hcmpRest
    cases hcCmp : consumeBytesAt (encodeLinkedInst (.base (.cmpRR .rax .rcx))) cA rA pcA with
    | err => rw [hcCmp] at hcmpRest; cases hcmpRest
    | ok ca ra pca =>
      rw [hcCmp] at hcmpRest; injection hcmpRest with h1 h2 h3; subst h1 h2 h3
      have hrax2 : st2.regs .rax = e iterSlot := by dsimp only [st2, st1]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
      have hrcx2 : st2.regs .rcx = e countSlot := by dsimp only [st2]; exact updateReg_eq _ _ _
      let st3 : RALinkedState := { st2 with flags := flagsOfSub (e iterSlot) (e countSlot), pc := pca }
      obtain ⟨hs3, _⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
        (readable := init.readable) (writable := writable) (havoc := havoc) (st := st2) (st' := st3)
        hmA hcCmp trivial hrel2.notHalted hrel2.pcEq (by simp [stepRANonCall, st3, hrax2, hrcx2]) rfl
      have hcondFalse : evalCond .uge (flagsOfSub (e iterSlot) (e countSlot)) = false := by
        unfold evalCond flagsOfSub
        have hnat : (e iterSlot).toNat < (e countSlot).toNat := by
          rw [hiter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        simp [hnat]
      have hdecJae : decodeLinkedAt image st3.pc = some (.base (.jccRel32 .uge relExit), pcBodyStart) := by
        dsimp only [st3]; rw [hpcBodyEq]
        exact decodeLinkedAt_of_hasBytesAt image pca (.base (.jccRel32 .uge relExit)) trivial hbJae
      let st4 : RALinkedState := { st3 with pc := pcBodyStart }
      have hs4 : StepRALinkedWithEvents cfg image callees init.readable writable havoc [] st3 st4 :=
        StepRALinkedWithEvents.nonCall st3 st4 (.base (.jccRel32 .uge relExit)) pcBodyStart
          hrel2.notHalted hdecJae (by simp [stepRANonCall, st3, st4, hcondFalse])
      have hrel4 : RATraceRel plan init stackLimit pcBodyStart loopInv e w0 st4 := { hrel2 with pcEq := rfl }
      -- Execute body
      obtain ⟨nb, stB, hexB, hrelB⟩ := hbodyExec e w0 st4 hsBody hrel4
      have hbodyErase := tr_evalStoreWorldStmtWithEvents_erases cfg linkTable body e w0
      have hB1 : (evalStoreWorldStmtWithEvents cfg linkTable body e w0).1 = (evalStoreWorldStmt linkTable body e w0).1 :=
        congrArg Prod.fst hbodyErase
      have hB2 : (evalStoreWorldStmtWithEvents cfg linkTable body e w0).2.1 = (evalStoreWorldStmt linkTable body e w0).2 :=
        congrArg Prod.snd hbodyErase
      let res1 := evalStoreWorldStmtWithEvents cfg linkTable body e w0
      have hcntPres : res1.1 countSlot = e countSlot := by
        dsimp only [res1]; rw [hB1]
        exact evalStoreWorldStmt_preserves_unwritten linkTable body countSlot hcntNotW e w0
      have hiterPres : res1.1 iterSlot = BitVec.ofNat 64 base := by
        dsimp only [res1]; rw [hB1, evalStoreWorldStmt_preserves_unwritten linkTable body iterSlot hiterNotW e w0, hiter]
      -- Increment `iterSlot` (`[]` events)
      have hsubEv : ∀ s ∈ loopInv, s ∈ addUniqueNat iterSlot (evictSameLoc plan iterSlot loopInv) := by
        intro s hs
        by_cases hsi : s = iterSlot
        · subst hsi; exact tr_mem_addUniqueNat.mpr (Or.inl rfl)
        · exact tr_mem_addUniqueNat.mpr (Or.inr ((tr_mem_evictSameLoc hlocIter).mpr ⟨hs, hiterUnaliased s hs hsi⟩))
      have hwfU := tr_wfRALinkedPlan_unpack hwfPlan
      have hincExec :
          ∃ (ni : Nat) (stI : RALinkedState),
            ExecRALinkedWithEvents cfg image callees init.readable writable havoc ni [] stB stI ∧
            RATraceRel plan init stackLimit (pcExit - 5) loopInv
              (updateSlot res1.1 iterSlot (BitVec.ofNat 64 base + 1#64)) res1.2.1 stI := by
        cases locIter with
        | const imm => exact absurd rfl (hnotConst imm)
        | reg rIter =>
          subst hincDef; simp only [consumeLinkedInsts] at hincCon
          cases hcInc : consumeBytesAt (encodeLinkedInst (.base (.incReg rIter))) cInc rInc pcInc with
          | err => rw [hcInc] at hincCon; cases hincCon
          | ok ca ra pca =>
            rw [hcInc] at hincCon; injection hincCon with h1 h2 h3; subst h1 h2 h3
            have hwl := hwfU.2.2.2.2.2.2.2.2.2.1 iterSlot (.reg rIter) hlocIter
            simp only [wfRALinkedSlotLoc, Bool.and_eq_true] at hwl
            have hneRsp : (rIter == .rsp) = false := beq_false_of_ne (tr_allocatable_ne_scratch_arg hwl.1).1
            have hcur : stB.regs rIter = BitVec.ofNat 64 base := by
              have hsm := hrelB.slotsMatch iterSlot hiterMem
              rw [hlocIter] at hsm; exact hsm.trans hiterPres
            let stI : RALinkedState := { stB with regs := updateReg stB.regs rIter (BitVec.ofNat 64 base + 1#64), pc := pcExit - 5 }
            obtain ⟨hsI, _⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
              (readable := init.readable) (writable := writable) (havoc := havoc) (st := stB) (st' := stI)
              hmInc hcInc trivial hrelB.notHalted hrelB.pcEq (by simp [stepRANonCall, hneRsp, hcur, stI]) rfl
            have hrelEv := tr_raTraceRel_write_reg (pc' := pcExit - 5) (val := BitVec.ofNat 64 base + 1#64) (f' := stB.flags) hwfPlan hlocIter hrelB
            exact ⟨1, stI, .single hsI, tr_raTraceRel_subset_valid hsubEv hrelEv⟩
        | spill dIter =>
          subst hincDef; simp only [consumeLinkedInsts] at hincCon
          cases hc1 : consumeBytesAt (encodeLinkedInst (loadSpillInst .rax dIter)) cInc rInc pcInc with
          | err => rw [hc1] at hincCon; cases hincCon
          | ok cA rA pcA =>
            rw [hc1] at hincCon; dsimp only at hincCon
            cases hc2 : consumeBytesAt (encodeLinkedInst (.base (.incReg .rax))) cA rA pcA with
            | err => rw [hc2] at hincCon; cases hincCon
            | ok cB rB pcB =>
              rw [hc2] at hincCon; dsimp only at hincCon
              cases hc3 : consumeBytesAt (encodeLinkedInst (storeSpillInst dIter .rax)) cB rB pcB with
              | err => rw [hc3] at hincCon; cases hincCon
              | ok cC rC pcC =>
                rw [hc3] at hincCon; dsimp only at hincCon; injection hincCon with h1 h2 h3; subst h1 h2 h3
                have hwl := hwfU.2.2.2.2.2.2.2.2.2.1 iterSlot (.spill dIter) hlocIter
                simp only [wfRALinkedSlotLoc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwl
                rcases hwl with ⟨⟨⟨hd8, hdfb⟩, hdmod⟩, hdmax⟩
                have hwfL := tr_wfLinkedInst_loadSpillInst .rax dIter hd8 hdmax hdmod
                have hcur : readMem64Le stB.mem (stB.regs .rbp - BitVec.ofNat 64 dIter) = BitVec.ofNat 64 base := by
                  have hsm := hrelB.slotsMatch iterSlot hiterMem
                  rw [hlocIter] at hsm; exact hsm.trans hiterPres
                have hfbPos : plan.frameBytes > 0 := by omega
                have hrbpB : stB.regs .rbp = init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8) := by
                  have hr := hrelB.rbpEq; simp only [hfbPos, ↓reduceIte] at hr; exact hr
                have haddrD : stB.regs .rbp - BitVec.ofNat 64 dIter =
                    init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8 + dIter) := by
                  rw [hrbpB, tr_bv64_sub_ofNat_sub_ofNat]
                have hoffLe : 8 * plan.savedRegs.length + 8 + dIter ≤ stackLimit := by
                  unfold raPlanCallerStack at hfit; simp only [hfbPos, ↓reduceIte] at hfit; omega
                have hevL : raNonCallStepEvents cfg (loadSpillInst .rax dIter) stB = [] := by
                  rw [tr_raNonCallStepEvents_loadSpillInst cfg .rax dIter hdmax stB, haddrD]
                  exact tr_protectedReadEvents_stackSlot_nil hlim hoffLe hstkDisj
                let stA : RALinkedState := { stB with regs := updateReg stB.regs .rax (BitVec.ofNat 64 base), pc := pcA }
                have hstepA := tr_stepRANonCall_loadSpillInst init.readable writable .rax (by decide) dIter hd8 hdmax hdmod stB pcA
                rw [hcur] at hstepA
                obtain ⟨hsA, hmA⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
                  (readable := init.readable) (writable := writable) (havoc := havoc) (st := stB) (st' := stA)
                  hmInc hc1 hwfL hrelB.notHalted hrelB.pcEq hstepA hevL
                let stInc : RALinkedState := { stA with regs := updateReg stA.regs .rax (BitVec.ofNat 64 base + 1#64), pc := pcB }
                obtain ⟨hsInc, hmB⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
                  (readable := init.readable) (writable := writable) (havoc := havoc) (st := stA) (st' := stInc)
                  hmA hc2 trivial hrelB.notHalted rfl (by simp [stepRANonCall, stA, stInc]) rfl
                have hrelA : RATraceRel plan init stackLimit pcA loopInv res1.1 res1.2.1 stA :=
                  tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrelB
                have hrelInc : RATraceRel plan init stackLimit pcB loopInv res1.1 res1.2.1 stInc :=
                  tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrelA
                have hconStore : consumeLinkedInsts [storeSpillInst dIter .rax] cB rB pcB = .ok cC rC (pcExit - 5) := by
                  simp [consumeLinkedInsts, hc3]
                obtain ⟨nS, stI, hexS, _, hrelS, _⟩ :=
                  tr_exec_storeRegToLocInsts (cfg := cfg) (callees := callees) (readable := init.readable)
                    (writable := writable) (havoc := havoc) (val := BitVec.ofNat 64 base + 1#64)
                    hwfPlan hlim hfit hstkDisj ⟨rfl, by decide, by decide⟩ (by dsimp only [stInc]; exact updateReg_eq _ _ _) hlocIter rfl hrelInc hmB hconStore
                exact ⟨2 + nS, stI, tr_trans_nil_left (tr_step_nil hsA (.single hsInc)) hexS, tr_raTraceRel_subset_valid hsubEv hrelS⟩
      obtain ⟨ni, stI, hexI, hrelI⟩ := hincExec
      -- Backedge jump (`[]` events)
      have hdecJmp : decodeLinkedAt image stI.pc = some (.base (.jmpRel32 relBack), pcExit) := by
        rw [hrelI.pcEq]
        have hlen5 : (encodeLinkedInst (.base (.jmpRel32 relBack))).length = 5 := rfl
        have hpcAdd : pcExit - 5 + (encodeLinkedInst (.base (.jmpRel32 relBack))).length = pcExit := by rw [hlen5]; omega
        rw [← hpcAdd]
        exact decodeLinkedAt_of_hasBytesAt image (pcExit - 5) (.base (.jmpRel32 relBack)) trivial hbJmp
      let stBack : RALinkedState := { stI with pc := pcHead }
      have hsBack : StepRALinkedWithEvents cfg image callees init.readable writable havoc [] stI stBack :=
        StepRALinkedWithEvents.nonCall stI stBack (.base (.jmpRel32 relBack)) pcExit
          hrelI.notHalted hdecJmp (by simp [stepRANonCall, stBack, hrelBack])
      have hrelBackSt : RATraceRel plan init stackLimit pcHead loopInv
          (updateSlot res1.1 iterSlot (BitVec.ofNat 64 base + 1#64)) res1.2.1 stBack :=
        { hrelI with pcEq := rfl }
      have hcnt1 : updateSlot res1.1 iterSlot (BitVec.ofNat 64 base + 1#64) countSlot = e countSlot := by
        simp [updateSlot, beq_false_of_ne hneCI, hcntPres]
      have hiter1 : updateSlot res1.1 iterSlot (BitVec.ofNat 64 base + 1#64) iterSlot = BitVec.ofNat 64 (base + 1) := by
        simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hrestSafe' : SWForIterSafe stepEval stepSafe (base + 1) k
          (updateSlot res1.1 iterSlot (BitVec.ofNat 64 base + 1#64)) res1.2.1 := by
        dsimp only [res1, stepEval] at hrestSafe ⊢
        rw [hB1, hB2]; exact hrestSafe
      obtain ⟨nRest, stEnd, hexRest, hrelEnd⟩ :=
        ih (base + 1) (updateSlot res1.1 iterSlot (BitVec.ofNat 64 base + 1#64)) res1.2.1 stBack
          (by rw [hcnt1]; omega) (by rw [hcnt1]; omega) hiter1 hrestSafe' hrelBackSt
      have hexPre : ExecRALinkedWithEvents cfg image callees init.readable writable havoc (n1 + n2 + 1 + 1) [] st st4 :=
        tr_trans_nil_left (tr_trans_nil_left (tr_trans_nil_left hex1 hex2) (.single hs3)) (.single hs4)
      have hexIter : ExecRALinkedWithEvents cfg image callees init.readable writable havoc
          ((n1 + n2 + 1 + 1 + nb + ni + 1) + nRest) (res1.2.2 ++ _) st stEnd :=
        (tr_trans_nil_right (tr_trans_nil_right (tr_trans_nil_left hexPre hexB) hexI) (.single hsBack)).trans hexRest
      have hstepEvMatch : stepEvalEv (BitVec.ofNat 64 base) e w0 =
          (updateSlot res1.1 iterSlot (BitVec.ofNat 64 base + 1#64), res1.2.1, res1.2.2) := rfl
      refine ⟨(n1 + n2 + 1 + 1 + nb + ni + 1) + nRest, stEnd, ?_, ?_⟩
      · simpa [hstepEvMatch] using hexIter
      · simpa [hstepEvMatch] using hrelEnd

/-- General logged statement simulation theorem (`tr_validateRALinkedStmt_logged`):
for ANY validated `StoreWorldStmt`, executes in `ExecRALinkedWithEvents` emitting the EXACT
source protected-event trace `(evalStoreWorldStmtWithEvents cfg linkTable stmt env w).2.2`! -/
private theorem tr_validateRALinkedStmt_logged {cfg : ProtectedEventConfig}
    {image : List UInt8} {callees : List RALinkedCallee}
    {writable : List MemRange} {havoc : RAHavoc}
    {prog : StoreWorldProg} {plan : RALinkedPlan}
    {init : MemAbiInitState} {stackLimit maxCalleeBudget : Nat}
    (hwfPlan : wfRALinkedPlan plan prog = true)
    (halignEntry : init.rsp0.toNat % 16 = 8)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hbudgetLe : raPlanCallerStack plan + maxCalleeBudget ≤ stackLimit)
    (hplaced : ∀ lc ∈ callees, hasBytesAt image lc.targetOff lc.calleeBytes)
    (hiface : ∀ lc ∈ callees, CalleeInterfaceHolds lc)
    (hcfg : RAConfigOK cfg callees init writable stackLimit) :
    ∀ (stmt : StoreWorldStmt)
      (cur cEnd : List UInt8) (rest rEnd : List (List UInt8)) (pc pcEnd : Nat)
      (valid validEnd : List Nat) (env : SlotEnv) (w : World) (st : RALinkedState),
      (raStmtHasCall stmt = true → raPlanCallerStack plan % 16 = 8) →
      raMaxCalleeCallStack (callees.map RALinkedCallee.toLinkEntry) stmt ≤ maxCalleeBudget →
      SWStmtSafe (callees.map RALinkedCallee.toLinkEntry) init.readable writable stmt env w →
      RATraceRel plan init stackLimit pc valid env w st →
      CursorMatches image cur rest pc →
      validateRALinkedStmt plan (callees.map RALinkedCallee.toLinkEntry) stmt cur rest pc valid = .ok cEnd rEnd pcEnd validEnd →
      let rEv := evalStoreWorldStmtWithEvents cfg (callees.map RALinkedCallee.toLinkEntry) stmt env w
      ∃ (n : Nat) (st' : RALinkedState),
        ExecRALinkedWithEvents cfg image callees init.readable writable havoc n rEv.2.2 st st' ∧
        RATraceRel plan init stackLimit pcEnd validEnd rEv.1 rEv.2.1 st' ∧
        CursorMatches image cEnd rEnd pcEnd := by
  have hlim := hdisj.1
  have hfit : raPlanCallerStack plan ≤ stackLimit := by omega
  have hwfU := tr_wfRALinkedPlan_unpack hwfPlan
  intro stmt
  induction stmt with
  | nop =>
    intro cur cEnd rest rEnd pc pcEnd valid validEnd env w st _ _ _ hrel hm hval
    simp only [validateRALinkedStmt, ScanValRes.ok.injEq] at hval
    rcases hval with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨0, st, .refl st, hrel, hm⟩
  | setConst dst imm =>
    intro cur cEnd rest rEnd pc pcEnd valid validEnd env w st _ _ _ hrel hm hval
    simp only [validateRALinkedStmt] at hval
    cases hloc : plan.loc? dst with
    | none => rw [hloc] at hval; cases hval
    | some loc =>
      rw [hloc] at hval
      cases loc with
      | const imm' =>
        dsimp only at hval; split at hval
        · rename_i heq; have hEq : imm = imm' := eq_of_beq heq; subst hEq
          simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨0, st, .refl st, ?_, hm⟩
          exact {
            hrel with
            slotsMatch := by
              intro s hs
              dsimp only [evalStoreWorldStmtWithEvents]
              rcases tr_mem_addUniqueNat.mp hs with rfl | hsV
              · rw [hloc]; simp [updateSlot]
              · by_cases hsd : s = dst
                · subst hsd; rw [hloc]; simp [updateSlot]
                · simp only [updateSlot, beq_false_of_ne hsd, Bool.false_eq_true, ↓reduceIte]
                  exact hrel.slotsMatch s hsV
          }
        · cases hval
      | reg r =>
        dsimp only at hval
        cases hc : consumeLinkedInsts (emitMovImmInsts r imm) cur rest pc with
        | err => rw [hc] at hval; cases hval
        | ok c1 r1 pc1 =>
          rw [hc] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
          have hwl := hwfU.2.2.2.2.2.2.2.2.2.1 dst (.reg r) hloc
          simp only [wfRALinkedSlotLoc, Bool.and_eq_true] at hwl
          obtain ⟨f', hex, hm1⟩ := tr_exec_emitMovImmInsts (cfg := cfg) (callees := callees)
            (readable := init.readable) (writable := writable) (havoc := havoc)
            (tr_allocatable_ne_scratch_arg hwl.1).1 hm hc hrel.notHalted hrel.pcEq
          exact ⟨1, _, hex, tr_raTraceRel_write_reg hwfPlan hloc hrel, hm1⟩
      | spill d =>
        dsimp only at hval
        cases hc : consumeLinkedInsts (emitMovImmInsts .rax imm ++ [storeSpillInst d .rax]) cur rest pc with
        | err => rw [hc] at hval; cases hval
        | ok c1 r1 pc1 =>
          rw [hc] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
          obtain ⟨cm, rm, pcm, hcon1, hcon2⟩ := tr_consumeLinkedInsts_append hc
          obtain ⟨f', hex1, hmm⟩ := tr_exec_emitMovImmInsts (cfg := cfg) (callees := callees)
            (readable := init.readable) (writable := writable) (havoc := havoc)
            (by decide) hm hcon1 hrel.notHalted hrel.pcEq
          let st1 : RALinkedState := { st with regs := updateReg st.regs .rax imm, flags := f', pc := pcm }
          have hrel1 : RATraceRel plan init stackLimit pcm valid env w st1 :=
            tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel
          obtain ⟨n2, st2, hex2, _, hrel2, hm2⟩ := tr_exec_storeRegToLocInsts (cfg := cfg) (callees := callees)
            (readable := init.readable) (writable := writable) (havoc := havoc) (val := imm)
            hwfPlan hlim hfit hcfg.stackDisj ⟨rfl, by decide, by decide⟩
            (by dsimp only [st1]; exact updateReg_eq _ _ _) hloc rfl hrel1 hmm hcon2
          exact ⟨1 + n2, st2, tr_trans_nil_left hex1 hex2, hrel2, hm2⟩
  | copy dst src =>
    intro cur cEnd rest rEnd pc pcEnd valid validEnd env w st _ _ _ hrel hm hval
    simp only [validateRALinkedStmt] at hval; split at hval
    · rename_i hvs
      have hsV : src ∈ valid := List.contains_iff_mem.mp hvs
      cases hS : plan.loc? src with
      | none => rw [hS] at hval; cases hval
      | some lS =>
        rw [hS] at hval
        cases hD : plan.loc? dst with
        | none => rw [hD] at hval; cases hval
        | some lD =>
          rw [hD] at hval
          cases lD with
          | const _ => cases hval
          | reg rD =>
            dsimp only at hval
            cases hc : consumeLinkedInsts (loadLocToRegInsts rD lS) cur rest pc with
            | err => rw [hc] at hval; cases hval
            | ok c1 r1 pc1 =>
              rw [hc] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
              have hwl := hwfU.2.2.2.2.2.2.2.2.2.1 dst (.reg rD) hD
              simp only [wfRALinkedSlotLoc, Bool.and_eq_true] at hwl
              obtain ⟨n1, f1, hex1, hm1⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                (readable := init.readable) (writable := writable) (havoc := havoc)
                hwfPlan hlim hfit hcfg.stackDisj (tr_allocatable_ne_scratch_arg hwl.1).1 hsV hS hrel hm hc
              exact ⟨n1, _, hex1, tr_raTraceRel_write_reg hwfPlan hD hrel, hm1⟩
          | spill dD =>
            dsimp only at hval
            cases hc : consumeLinkedInsts (loadLocToRegInsts .rax lS ++ [storeSpillInst dD .rax]) cur rest pc with
            | err => rw [hc] at hval; cases hval
            | ok c1 r1 pc1 =>
              rw [hc] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
              obtain ⟨cm, rm, pcm, hcon1, hcon2⟩ := tr_consumeLinkedInsts_append hc
              obtain ⟨n1, f1, hex1, hmm⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                (readable := init.readable) (writable := writable) (havoc := havoc)
                hwfPlan hlim hfit hcfg.stackDisj (by decide) hsV hS hrel hm hcon1
              let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (env src), flags := f1, pc := pcm }
              have hrel1 : RATraceRel plan init stackLimit pcm valid env w st1 :=
                tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel
              obtain ⟨n2, st2, hex2, _, hrel2, hm2⟩ := tr_exec_storeRegToLocInsts (cfg := cfg) (callees := callees)
                (readable := init.readable) (writable := writable) (havoc := havoc) (val := env src)
                hwfPlan hlim hfit hcfg.stackDisj ⟨rfl, by decide, by decide⟩
                (by dsimp only [st1]; exact updateReg_eq _ _ _) hD rfl hrel1 hmm hcon2
              exact ⟨n1 + n2, st2, tr_trans_nil_left hex1 hex2, hrel2, hm2⟩
    · cases hval
  | binOp op dst lhs rhs =>
    intro cur cEnd rest rEnd pc pcEnd valid validEnd env w st _ _ _ hrel hm hval
    simp only [validateRALinkedStmt] at hval; split at hval
    · rename_i hlr
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hlr
      cases hL : plan.loc? lhs with
      | none => rw [hL] at hval; cases hval
      | some lL =>
        rw [hL] at hval
        cases hR : plan.loc? rhs with
        | none => rw [hR] at hval; cases hval
        | some lR =>
          rw [hR] at hval
          cases hD : plan.loc? dst with
          | none => rw [hD] at hval; cases hval
          | some lD =>
            rw [hD] at hval; dsimp only at hval
            cases hstI : storeRegToLocInsts .rax lD with
            | none => rw [hstI] at hval; cases hval
            | some stInsts =>
              rw [hstI] at hval; dsimp only at hval
              cases hc : consumeLinkedInsts (loadLocToRegInsts .rax lL ++ loadLocToRegInsts .rcx lR ++ binOpCoreInsts op ++ stInsts) cur rest pc with
              | err => rw [hc] at hval; cases hval
              | ok cF rF pcF =>
                rw [hc] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                obtain ⟨c3, r3, pc3, hc123, hc4⟩ := tr_consumeLinkedInsts_append hc
                obtain ⟨c2, r2, pc2, hc12, hc3⟩ := tr_consumeLinkedInsts_append hc123
                obtain ⟨c1, r1, pc1, hc1, hc2⟩ := tr_consumeLinkedInsts_append hc12
                obtain ⟨n1, f1, hex1, hm1⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                  (readable := init.readable) (writable := writable) (havoc := havoc)
                  hwfPlan hlim hfit hcfg.stackDisj (by decide) hlr.1 hL hrel hm hc1
                let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (env lhs), flags := f1, pc := pc1 }
                have hrel1 : RATraceRel plan init stackLimit pc1 valid env w st1 :=
                  tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel
                obtain ⟨n2, f2, hex2, hm2⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                  (readable := init.readable) (writable := writable) (havoc := havoc)
                  hwfPlan hlim hfit hcfg.stackDisj (by decide) hlr.2 hR hrel1 hm1 hc2
                let st2 : RALinkedState := { st1 with regs := updateReg st1.regs .rcx (env rhs), flags := f2, pc := pc2 }
                have hrel2 : RATraceRel plan init stackLimit pc2 valid env w st2 :=
                  tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel1
                have hrax2 : st2.regs .rax = env lhs := by dsimp only [st2, st1]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
                have hrcx2 : st2.regs .rcx = env rhs := by dsimp only [st2]; exact updateReg_eq _ _ _
                obtain ⟨n3, f3, hex3, hm3⟩ := tr_exec_binOpCoreInsts (cfg := cfg) (callees := callees)
                  (readable := init.readable) (writable := writable) (havoc := havoc) hm2 hc3 hrel2.notHalted hrel2.pcEq
                rw [hrax2, hrcx2] at hex3
                let st3 : RALinkedState := { st2 with regs := updateReg st2.regs .rax (evalScalarBinOp op (env lhs) (env rhs)), flags := f3, pc := pc3 }
                have hrel3 : RATraceRel plan init stackLimit pc3 valid env w st3 :=
                  tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel2
                obtain ⟨n4, st4, hex4, _, hrel4, hm4⟩ := tr_exec_storeRegToLocInsts (cfg := cfg) (callees := callees)
                  (readable := init.readable) (writable := writable) (havoc := havoc)
                  (val := evalScalarBinOp op (env lhs) (env rhs))
                  hwfPlan hlim hfit hcfg.stackDisj ⟨rfl, by decide, by decide⟩
                  (by dsimp only [st3]; exact updateReg_eq _ _ _) hD hstI hrel3 hm3 hc4
                exact ⟨n1 + n2 + n3 + n4, st4,
                  tr_trans_nil_left (tr_trans_nil_left (tr_trans_nil_left hex1 hex2) hex3) hex4, hrel4, hm4⟩
    · cases hval
  | load rc lw dst base idx =>
    intro cur cEnd rest rEnd pc pcEnd valid validEnd env w st _ _ hsafe hrel hm hval
    simp only [validateRALinkedStmt] at hval; split at hval
    · rename_i hmeta
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hmeta
      rcases hmeta with ⟨⟨_, hbV⟩, hiV⟩
      cases hB : plan.loc? base with
      | none => rw [hB] at hval; cases hval
      | some lB =>
        rw [hB] at hval
        cases hI : plan.loc? idx with
        | none => rw [hI] at hval; cases hval
        | some lI =>
          rw [hI] at hval
          cases hD : plan.loc? dst with
          | none => rw [hD] at hval; cases hval
          | some lD =>
            rw [hD] at hval; dsimp only at hval
            cases hstI : storeRegToLocInsts .rax lD with
            | none => rw [hstI] at hval; cases hval
            | some stInsts =>
              rw [hstI] at hval; dsimp only at hval
              cases hc : consumeLinkedInsts (loadLocToRegInsts .rax lB ++ loadLocToRegInsts .rcx lI ++ [loadMemCoreInst lw] ++ stInsts) cur rest pc with
              | err => rw [hc] at hval; cases hval
              | ok cF rF pcF =>
                rw [hc] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                obtain ⟨c3, r3, pc3, hc123, hc4⟩ := tr_consumeLinkedInsts_append hc
                obtain ⟨c2, r2, pc2, hc12, hc3⟩ := tr_consumeLinkedInsts_append hc123
                obtain ⟨c1, r1, pc1, hc1, hc2⟩ := tr_consumeLinkedInsts_append hc12
                obtain ⟨n1, f1, hex1, hm1⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                  (readable := init.readable) (writable := writable) (havoc := havoc)
                  hwfPlan hlim hfit hcfg.stackDisj (by decide) hbV hB hrel hm hc1
                let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (env base), flags := f1, pc := pc1 }
                have hrel1 : RATraceRel plan init stackLimit pc1 valid env w st1 :=
                  tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel
                obtain ⟨n2, f2, hex2, hm2⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                  (readable := init.readable) (writable := writable) (havoc := havoc)
                  hwfPlan hlim hfit hcfg.stackDisj (by decide) hiV hI hrel1 hm1 hc2
                let st2 : RALinkedState := { st1 with regs := updateReg st1.regs .rcx (env idx), flags := f2, pc := pc2 }
                have hrel2 : RATraceRel plan init stackLimit pc2 valid env w st2 :=
                  tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel1
                have haddr2 : st2.regs .rax + st2.regs .rcx = env base + env idx := by
                  dsimp only [st2, st1]; rw [updateReg_ne _ _ (by decide), updateReg_eq, updateReg_eq]
                simp only [consumeLinkedInsts] at hc3
                cases hcm : consumeBytesAt (encodeLinkedInst (loadMemCoreInst lw)) c2 r2 pc2 with
                | err => rw [hcm] at hc3; cases hc3
                | ok ca ra pca =>
                  rw [hcm] at hc3; injection hc3 with he1 he2 he3; subst he1 he2 he3
                  obtain ⟨hs3, hm3⟩ := tr_exec_load_step (cfg := cfg) (callees := callees)
                    (writable := writable) (havoc := havoc) hdisj hsafe.2 hrel2.notHalted hrel2.pcEq haddr2 hrel2.heapAgree hm2 hcm
                  let st3 : RALinkedState := { st2 with regs := updateReg st2.regs .rax (readLoadWidth w.mem (env base + env idx) lw), pc := pca }
                  have hrel3 : RATraceRel plan init stackLimit pca valid env w st3 :=
                    tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel2
                  obtain ⟨n4, st4, hex4, _, hrel4, hm4⟩ := tr_exec_storeRegToLocInsts (cfg := cfg) (callees := callees)
                    (readable := init.readable) (writable := writable) (havoc := havoc)
                    (val := readLoadWidth w.mem (env base + env idx) lw)
                    hwfPlan hlim hfit hcfg.stackDisj ⟨rfl, by decide, by decide⟩
                    (by dsimp only [st3]; exact updateReg_eq _ _ _) hD hstI hrel3 hm3 hc4
                  exact ⟨n1 + n2 + 1 + n4, st4,
                    tr_trans_nil_right (tr_trans_nil_left (tr_trans_nil_left hex1 hex2) (.single hs3)) hex4, hrel4, hm4⟩
    · cases hval
  | loadBE rc lw dst base idx =>
    intro cur cEnd rest rEnd pc pcEnd valid validEnd env w st _ _ hsafe hrel hm hval
    simp only [validateRALinkedStmt] at hval; split at hval
    · rename_i hmeta
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hmeta
      rcases hmeta with ⟨⟨_, hbV⟩, hiV⟩
      cases hB : plan.loc? base with
      | none => rw [hB] at hval; cases hval
      | some lB =>
        rw [hB] at hval
        cases hI : plan.loc? idx with
        | none => rw [hI] at hval; cases hval
        | some lI =>
          rw [hI] at hval
          cases hD : plan.loc? dst with
          | none => rw [hD] at hval; cases hval
          | some lD =>
            rw [hD] at hval; dsimp only at hval
            cases hstI : storeRegToLocInsts .rax lD with
            | none => rw [hstI] at hval; cases hval
            | some stInsts =>
              rw [hstI] at hval; dsimp only at hval
              cases hc : consumeLinkedInsts (loadLocToRegInsts .rax lB ++ loadLocToRegInsts .rcx lI ++ [loadMemCoreInst lw] ++ bswapLoadInsts lw .rax ++ stInsts) cur rest pc with
              | err => rw [hc] at hval; cases hval
              | ok cF rF pcF =>
                rw [hc] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                obtain ⟨c4, r4, pc4, hc1234, hc5⟩ := tr_consumeLinkedInsts_append hc
                obtain ⟨c3, r3, pc3, hc123, hc4⟩ := tr_consumeLinkedInsts_append hc1234
                obtain ⟨c2, r2, pc2, hc12, hc3⟩ := tr_consumeLinkedInsts_append hc123
                obtain ⟨c1, r1, pc1, hc1, hc2⟩ := tr_consumeLinkedInsts_append hc12
                obtain ⟨n1, f1, hex1, hm1⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                  (readable := init.readable) (writable := writable) (havoc := havoc)
                  hwfPlan hlim hfit hcfg.stackDisj (by decide) hbV hB hrel hm hc1
                let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (env base), flags := f1, pc := pc1 }
                have hrel1 : RATraceRel plan init stackLimit pc1 valid env w st1 :=
                  tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel
                obtain ⟨n2, f2, hex2, hm2⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                  (readable := init.readable) (writable := writable) (havoc := havoc)
                  hwfPlan hlim hfit hcfg.stackDisj (by decide) hiV hI hrel1 hm1 hc2
                let st2 : RALinkedState := { st1 with regs := updateReg st1.regs .rcx (env idx), flags := f2, pc := pc2 }
                have hrel2 : RATraceRel plan init stackLimit pc2 valid env w st2 :=
                  tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel1
                have haddr2 : st2.regs .rax + st2.regs .rcx = env base + env idx := by
                  dsimp only [st2, st1]; rw [updateReg_ne _ _ (by decide), updateReg_eq, updateReg_eq]
                simp only [consumeLinkedInsts] at hc3
                cases hcm : consumeBytesAt (encodeLinkedInst (loadMemCoreInst lw)) c2 r2 pc2 with
                | err => rw [hcm] at hc3; cases hc3
                | ok ca ra pca =>
                  rw [hcm] at hc3; injection hc3 with he1 he2 he3; subst he1 he2 he3
                  obtain ⟨hs3, hm3⟩ := tr_exec_load_step (cfg := cfg) (callees := callees)
                    (writable := writable) (havoc := havoc) hdisj hsafe.2 hrel2.notHalted hrel2.pcEq haddr2 hrel2.heapAgree hm2 hcm
                  let st3 : RALinkedState := { st2 with regs := updateReg st2.regs .rax (readLoadWidth w.mem (env base + env idx) lw), pc := pca }
                  have hrel3 : RATraceRel plan init stackLimit pca valid env w st3 :=
                    tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel2
                  obtain ⟨n4, hex4, hm4⟩ := tr_exec_bswapLoadInsts (cfg := cfg) (callees := callees)
                    (readable := init.readable) (writable := writable) (havoc := havoc)
                    (m := w.mem) (addr := env base + env idx)
                    hm3 hc4 hrel3.notHalted hrel3.pcEq (by dsimp only [st3]; exact updateReg_eq _ _ _)
                  let st4 : RALinkedState := { st3 with regs := updateReg st3.regs .rax (readLoadWidthBE w.mem (env base + env idx) lw), pc := pc4 }
                  have hrel4 : RATraceRel plan init stackLimit pc4 valid env w st4 :=
                    tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel3
                  obtain ⟨n5, st5, hex5, _, hrel5, hm5⟩ := tr_exec_storeRegToLocInsts (cfg := cfg) (callees := callees)
                    (readable := init.readable) (writable := writable) (havoc := havoc)
                    (val := readLoadWidthBE w.mem (env base + env idx) lw)
                    hwfPlan hlim hfit hcfg.stackDisj ⟨rfl, by decide, by decide⟩
                    (by dsimp only [st4]; exact updateReg_eq _ _ _) hD hstI hrel4 hm4 hc5
                  exact ⟨n1 + n2 + 1 + n4 + n5, st5,
                    tr_trans_nil_right (tr_trans_nil_right (tr_trans_nil_left (tr_trans_nil_left hex1 hex2) (.single hs3)) hex4) hex5, hrel5, hm5⟩
    · cases hval
  | store rc sw base idx val =>
    intro cur cEnd rest rEnd pc pcEnd valid validEnd env w st _ _ hsafe hrel hm hval
    simp only [validateRALinkedStmt] at hval; split at hval
    · rename_i hmeta
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hmeta
      rcases hmeta with ⟨⟨⟨_, hbV⟩, hiV⟩, hvV⟩
      cases hB : plan.loc? base with
      | none => rw [hB] at hval; cases hval
      | some lB =>
        rw [hB] at hval
        cases hI : plan.loc? idx with
        | none => rw [hI] at hval; cases hval
        | some lI =>
          rw [hI] at hval
          cases hV : plan.loc? val with
          | none => rw [hV] at hval; cases hval
          | some lV =>
            rw [hV] at hval; dsimp only at hval
            cases hc : consumeLinkedInsts (loadLocToRegInsts .rax lB ++ loadLocToRegInsts .rcx lI ++ loadLocToRegInsts .rdx lV ++ [storeMemCoreInst sw]) cur rest pc with
            | err => rw [hc] at hval; cases hval
            | ok cF rF pcF =>
              rw [hc] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
              obtain ⟨c3, r3, pc3, hc123, hc4⟩ := tr_consumeLinkedInsts_append hc
              obtain ⟨c2, r2, pc2, hc12, hc3⟩ := tr_consumeLinkedInsts_append hc123
              obtain ⟨c1, r1, pc1, hc1, hc2⟩ := tr_consumeLinkedInsts_append hc12
              obtain ⟨n1, f1, hex1, hm1⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                (readable := init.readable) (writable := writable) (havoc := havoc)
                hwfPlan hlim hfit hcfg.stackDisj (by decide) hbV hB hrel hm hc1
              let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (env base), flags := f1, pc := pc1 }
              have hrel1 : RATraceRel plan init stackLimit pc1 valid env w st1 :=
                tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel
              obtain ⟨n2, f2, hex2, hm2⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                (readable := init.readable) (writable := writable) (havoc := havoc)
                hwfPlan hlim hfit hcfg.stackDisj (by decide) hiV hI hrel1 hm1 hc2
              let st2 : RALinkedState := { st1 with regs := updateReg st1.regs .rcx (env idx), flags := f2, pc := pc2 }
              have hrel2 : RATraceRel plan init stackLimit pc2 valid env w st2 :=
                tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel1
              obtain ⟨n3, f3, hex3, hm3⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                (readable := init.readable) (writable := writable) (havoc := havoc)
                hwfPlan hlim hfit hcfg.stackDisj (by decide) hvV hV hrel2 hm2 hc3
              let st3 : RALinkedState := { st2 with regs := updateReg st2.regs .rdx (env val), flags := f3, pc := pc3 }
              have hrel3 : RATraceRel plan init stackLimit pc3 valid env w st3 :=
                tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel2
              have haddr3 : st3.regs .rax + st3.regs .rcx = env base + env idx := by
                dsimp only [st3, st2, st1]
                rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq,
                    updateReg_ne _ _ (by decide), updateReg_eq]
              simp only [consumeLinkedInsts] at hc4
              cases hcm : consumeBytesAt (encodeLinkedInst (storeMemCoreInst sw)) c3 r3 pc3 with
              | err => rw [hcm] at hc4; cases hc4
              | ok ca ra pca =>
                rw [hcm] at hc4; injection hc4 with he1 he2 he3; subst he1 he2 he3
                obtain ⟨hs4, hrel4, hm4⟩ := tr_exec_store_step (cfg := cfg) (callees := callees)
                  (writable := writable) (havoc := havoc) (val := env val)
                  hwfPlan hdisj hfit hsafe.2 haddr3 (by dsimp only [st3]; exact updateReg_eq _ _ _) hrel3 hm3 hcm
                exact ⟨n1 + n2 + n3 + 1, _,
                  tr_trans_nil_left (tr_trans_nil_left (tr_trans_nil_left hex1 hex2) hex3) (.single hs4), hrel4, hm4⟩
    · cases hval
  | storeBE rc sw base idx val =>
    intro cur cEnd rest rEnd pc pcEnd valid validEnd env w st _ _ hsafe hrel hm hval
    simp only [validateRALinkedStmt] at hval; split at hval
    · rename_i hmeta
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hmeta
      rcases hmeta with ⟨⟨⟨_, hbV⟩, hiV⟩, hvV⟩
      cases hB : plan.loc? base with
      | none => rw [hB] at hval; cases hval
      | some lB =>
        rw [hB] at hval
        cases hI : plan.loc? idx with
        | none => rw [hI] at hval; cases hval
        | some lI =>
          rw [hI] at hval
          cases hV : plan.loc? val with
          | none => rw [hV] at hval; cases hval
          | some lV =>
            rw [hV] at hval; dsimp only at hval
            cases hc : consumeLinkedInsts (loadLocToRegInsts .rax lB ++ loadLocToRegInsts .rcx lI ++ loadLocToRegInsts .rdx lV ++ bswapStoreInsts sw .rdx ++ [storeMemCoreInst sw]) cur rest pc with
            | err => rw [hc] at hval; cases hval
            | ok cF rF pcF =>
              rw [hc] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
              obtain ⟨c4, r4, pc4, hc1234, hc5⟩ := tr_consumeLinkedInsts_append hc
              obtain ⟨c3, r3, pc3, hc123, hc4⟩ := tr_consumeLinkedInsts_append hc1234
              obtain ⟨c2, r2, pc2, hc12, hc3⟩ := tr_consumeLinkedInsts_append hc123
              obtain ⟨c1, r1, pc1, hc1, hc2⟩ := tr_consumeLinkedInsts_append hc12
              obtain ⟨n1, f1, hex1, hm1⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                (readable := init.readable) (writable := writable) (havoc := havoc)
                hwfPlan hlim hfit hcfg.stackDisj (by decide) hbV hB hrel hm hc1
              let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (env base), flags := f1, pc := pc1 }
              have hrel1 : RATraceRel plan init stackLimit pc1 valid env w st1 :=
                tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel
              obtain ⟨n2, f2, hex2, hm2⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                (readable := init.readable) (writable := writable) (havoc := havoc)
                hwfPlan hlim hfit hcfg.stackDisj (by decide) hiV hI hrel1 hm1 hc2
              let st2 : RALinkedState := { st1 with regs := updateReg st1.regs .rcx (env idx), flags := f2, pc := pc2 }
              have hrel2 : RATraceRel plan init stackLimit pc2 valid env w st2 :=
                tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel1
              obtain ⟨n3, f3, hex3, hm3⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                (readable := init.readable) (writable := writable) (havoc := havoc)
                hwfPlan hlim hfit hcfg.stackDisj (by decide) hvV hV hrel2 hm2 hc3
              let st3 : RALinkedState := { st2 with regs := updateReg st2.regs .rdx (env val), flags := f3, pc := pc3 }
              have hrel3 : RATraceRel plan init stackLimit pc3 valid env w st3 :=
                tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel2
              obtain ⟨n4, hbeEq, hex4, hm4⟩ := tr_exec_bswapStoreInsts (cfg := cfg) (callees := callees)
                (readable := init.readable) (writable := writable) (havoc := havoc) (val := env val)
                hm3 hc4 hrel3.notHalted hrel3.pcEq (by dsimp only [st3]; exact updateReg_eq _ _ _)
              let st4 : RALinkedState := { st3 with regs := updateReg st3.regs .rdx (storeBEWrittenVal sw (env val)), pc := pc4 }
              have hrel4 : RATraceRel plan init stackLimit pc4 valid env w st4 :=
                tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel3
              have haddr4 : st4.regs .rax + st4.regs .rcx = env base + env idx := by
                dsimp only [st4, st3, st2, st1]
                rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq,
                    updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq]
              simp only [consumeLinkedInsts] at hc5
              cases hcm : consumeBytesAt (encodeLinkedInst (storeMemCoreInst sw)) c4 r4 pc4 with
              | err => rw [hcm] at hc5; cases hc5
              | ok ca ra pca =>
                rw [hcm] at hc5; injection hc5 with he1 he2 he3; subst he1 he2 he3
                obtain ⟨hs5, hrel5, hm5⟩ := tr_exec_store_step (cfg := cfg) (callees := callees)
                  (writable := writable) (havoc := havoc) (val := storeBEWrittenVal sw (env val))
                  hwfPlan hdisj hfit hsafe.2 haddr4 (by dsimp only [st4]; exact updateReg_eq _ _ _) hrel4 hm4 hcm
                have hwBe : { mem := writeStoreWidth w.mem (env base + env idx) sw (storeBEWrittenVal sw (env val)) } =
                    ({ mem := writeStoreWidthBE w.mem (env base + env idx) sw (env val) } : World) := by
                  rw [hbeEq]
                rw [hwBe] at hrel5
                exact ⟨n1 + n2 + n3 + n4 + 1, _,
                  tr_trans_nil_left (tr_trans_nil_left (tr_trans_nil_left (tr_trans_nil_left hex1 hex2) hex3) hex4) (.single hs5), hrel5, hm5⟩
    · cases hval
  | call dst calleeIdx calleeHash args | callSW dst calleeIdx calleeHash args =>
    intro cur cEnd rest rEnd pc pcEnd valid validEnd env w st hcallAl hcalSt hsafe hrel hm hval
    have hcalAl' : raPlanCallerStack plan % 16 = 8 := hcallAl rfl
    have hcalStack : match (callees.map RALinkedCallee.toLinkEntry)[calleeIdx]? with
        | some e => 8 + e.contract.calleeStackBytes ≤ maxCalleeBudget
        | none => True := by
      simp only [raMaxCalleeCallStack] at hcalSt
      cases hg : (callees.map RALinkedCallee.toLinkEntry)[calleeIdx]? with
      | none => trivial
      | some e => rw [hg] at hcalSt; exact hcalSt
    exact tr_exec_callSite (cfg := cfg) (callees := callees) (writable := writable) (havoc := havoc)
      hwfPlan halignEntry hcalAl' hdisj hbudgetLe hplaced hiface hcfg hcalStack hsafe hrel hm hval
  | ifNz cond thenBody elseBody iht ihe =>
    intro cur cEnd rest rEnd pc pcEnd valid validEnd env w st hcallAl hcalSt hsafe hrel hm hval
    simp only [validateRALinkedStmt] at hval; split at hval
    · rename_i hcV_b
      have hcV : cond ∈ valid := List.contains_iff_mem.mp hcV_b
      cases hC : plan.loc? cond with
      | none => rw [hC] at hval; cases hval
      | some lC =>
        rw [hC] at hval; dsimp only at hval
        cases hTest : consumeLinkedInsts (raTestInsts lC) cur rest pc with
        | err => rw [hTest] at hval; cases hval
        | ok c1 r1 pc1 =>
          rw [hTest] at hval; dsimp only at hval
          cases hJeOp : consumeBytesAt [0x0f, 0x84] c1 r1 pc1 with
          | err => rw [hJeOp] at hval; cases hval
          | ok c2 r2 pc2 =>
            rw [hJeOp] at hval; dsimp only at hval
            cases hJeRel : readRel32At c2 r2 pc2 with
            | err => rw [hJeRel] at hval; cases hval
            | ok c3 r3 pcThenStart relToElse =>
              rw [hJeRel] at hval; dsimp only at hval
              cases hThen : validateRALinkedStmt plan (callees.map RALinkedCallee.toLinkEntry) thenBody c3 r3 pcThenStart valid with
              | err => rw [hThen] at hval; cases hval
              | ok c4 r4 pcThenEnd validT =>
                rw [hThen] at hval; dsimp only at hval
                cases hJmpOp : consumeBytesAt [0xe9] c4 r4 pcThenEnd with
                | err => rw [hJmpOp] at hval; cases hval
                | ok c5 r5 pc5 =>
                  rw [hJmpOp] at hval; dsimp only at hval
                  cases hJmpRel : readRel32At c5 r5 pc5 with
                  | err => rw [hJmpRel] at hval; cases hval
                  | ok c6 r6 pcElseStart relToJoin =>
                    rw [hJmpRel] at hval; dsimp only at hval
                    split at hval
                    · rename_i hrelElseB; have hrelElse : applyRel32 pcThenStart relToElse = some pcElseStart := eq_of_beq hrelElseB
                      cases hElse : validateRALinkedStmt plan (callees.map RALinkedCallee.toLinkEntry) elseBody c6 r6 pcElseStart valid with
                      | err => rw [hElse] at hval; cases hval
                      | ok c7 r7 pcJoin validE =>
                        rw [hElse] at hval; dsimp only at hval
                        split at hval
                        · rename_i hrelJoinB; have hrelJoin : applyRel32 pcElseStart relToJoin = some pcJoin := eq_of_beq hrelJoinB
                          simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                          -- Execute `raTestInsts lC` (`[]` events)
                          have htestExec :
                              ∃ (nt : Nat) (stT : RALinkedState),
                                ExecRALinkedWithEvents cfg image callees init.readable writable havoc nt [] st stT ∧
                                stT.flags = flagsOfTest (env cond) ∧
                                RATraceRel plan init stackLimit pc1 valid env w stT ∧
                                CursorMatches image c1 r1 pc1 := by
                            cases lC with
                            | reg rC =>
                              simp only [raTestInsts, consumeLinkedInsts] at hTest
                              cases hcT : consumeBytesAt (encodeLinkedInst (.base (.testSelf rC))) cur rest pc with
                              | err => rw [hcT] at hTest; cases hTest
                              | ok ca ra pca =>
                                rw [hcT] at hTest; injection hTest with he1 he2 he3; subst he1 he2 he3
                                have hsm := hrel.slotsMatch cond hcV; rw [hC] at hsm
                                let stT : RALinkedState := { st with flags := flagsOfTest (env cond), pc := pca }
                                obtain ⟨hsT, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
                                  (readable := init.readable) (writable := writable) (havoc := havoc) (st' := stT)
                                  hm hcT trivial hrel.notHalted hrel.pcEq (by simp [stepRANonCall, hsm, stT]) rfl
                                exact ⟨1, stT, .single hsT, rfl, { hrel with pcEq := rfl }, hm1⟩
                            | spill dC =>
                              simp only [raTestInsts] at hTest
                              obtain ⟨cm, rm, pcm, hconL, hconT⟩ := tr_consumeLinkedInsts_append hTest
                              obtain ⟨nL, fL, hexL, hmm⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                                (readable := init.readable) (writable := writable) (havoc := havoc)
                                hwfPlan hlim hfit hcfg.stackDisj (by decide) hcV hC hrel hm hconL
                              let stL : RALinkedState := { st with regs := updateReg st.regs .rax (env cond), flags := fL, pc := pcm }
                              have hrelL : RATraceRel plan init stackLimit pcm valid env w stL :=
                                tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel
                              simp only [consumeLinkedInsts] at hconT
                              cases hcT : consumeBytesAt (encodeLinkedInst (.base (.testSelf .rax))) cm rm pcm with
                              | err => rw [hcT] at hconT; cases hconT
                              | ok ca ra pca =>
                                rw [hcT] at hconT; injection hconT with he1 he2 he3; subst he1 he2 he3
                                let stT : RALinkedState := { stL with flags := flagsOfTest (env cond), pc := pca }
                                obtain ⟨hsT, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
                                  (readable := init.readable) (writable := writable) (havoc := havoc) (st := stL) (st' := stT)
                                  hmm hcT trivial hrelL.notHalted hrelL.pcEq (by simp [stepRANonCall, stL, stT]) rfl
                                exact ⟨nL + 1, stT, tr_trans_nil_left hexL (.single hsT), rfl, { hrelL with pcEq := rfl }, hm1⟩
                            | const immC =>
                              simp only [raTestInsts] at hTest
                              obtain ⟨cm, rm, pcm, hconL, hconT⟩ := tr_consumeLinkedInsts_append hTest
                              obtain ⟨nL, fL, hexL, hmm⟩ := tr_exec_loadLocToRegInsts (cfg := cfg) (callees := callees)
                                (readable := init.readable) (writable := writable) (havoc := havoc)
                                hwfPlan hlim hfit hcfg.stackDisj (by decide) hcV hC hrel hm hconL
                              let stL : RALinkedState := { st with regs := updateReg st.regs .rax (env cond), flags := fL, pc := pcm }
                              have hrelL : RATraceRel plan init stackLimit pcm valid env w stL :=
                                tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel
                              simp only [consumeLinkedInsts] at hconT
                              cases hcT : consumeBytesAt (encodeLinkedInst (.base (.testSelf .rax))) cm rm pcm with
                              | err => rw [hcT] at hconT; cases hconT
                              | ok ca ra pca =>
                                rw [hcT] at hconT; injection hconT with he1 he2 he3; subst he1 he2 he3
                                let stT : RALinkedState := { stL with flags := flagsOfTest (env cond), pc := pca }
                                obtain ⟨hsT, hm1⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
                                  (readable := init.readable) (writable := writable) (havoc := havoc) (st := stL) (st' := stT)
                                  hmm hcT trivial hrelL.notHalted hrelL.pcEq (by simp [stepRANonCall, stL, stT]) rfl
                                exact ⟨nL + 1, stT, tr_trans_nil_left hexL (.single hsT), rfl, { hrelL with pcEq := rfl }, hm1⟩
                          obtain ⟨nt, stT, hexT, hflT, hrelT, hm1⟩ := htestExec
                          obtain ⟨hbJe, hm3, hpcThenEq⟩ := tr_hasBytesAt_jcc_of_readRel32 (cc := .eq) hm1 hJeOp hJeRel
                          have hm4 := tr_validateRALinkedStmt_cursor thenBody hm3 hThen
                          obtain ⟨hbJmp, hm6, hpcElseEq⟩ := tr_hasBytesAt_jmp_of_readRel32 hm4 hJmpOp hJmpRel
                          have hm7 := tr_validateRALinkedStmt_cursor elseBody hm6 hElse
                          have hdecJe : decodeLinkedAt image stT.pc = some (.base (.jccRel32 .eq relToElse), pcThenStart) := by
                            rw [hrelT.pcEq, hpcThenEq]
                            exact decodeLinkedAt_of_hasBytesAt image pc1 (.base (.jccRel32 .eq relToElse)) trivial hbJe
                          have hcalAlT : raStmtHasCall thenBody = true → raPlanCallerStack plan % 16 = 8 :=
                            fun h => hcallAl (by simp [raStmtHasCall, h])
                          have hcalAlE : raStmtHasCall elseBody = true → raPlanCallerStack plan % 16 = 8 :=
                            fun h => hcallAl (by simp [raStmtHasCall, h])
                          have hcalStT : raMaxCalleeCallStack (callees.map RALinkedCallee.toLinkEntry) thenBody ≤ maxCalleeBudget := by
                            simp only [raMaxCalleeCallStack] at hcalSt; simp only [Nat.max] at hcalSt; omega
                          have hcalStE : raMaxCalleeCallStack (callees.map RALinkedCallee.toLinkEntry) elseBody ≤ maxCalleeBudget := by
                            simp only [raMaxCalleeCallStack] at hcalSt; simp only [Nat.max] at hcalSt; omega
                          by_cases hcond : (env cond != 0#64) = true
                          · -- Then-branch
                            have hzf : evalCond .eq stT.flags = false := by
                              rw [hflT]; simp only [evalCond, flagsOfTest]
                              cases hb : (env cond == 0#64)
                              · rfl
                              · simp [bne, hb] at hcond
                            let stTh0 : RALinkedState := { stT with pc := pcThenStart }
                            have hsJe : StepRALinkedWithEvents cfg image callees init.readable writable havoc [] stT stTh0 :=
                              StepRALinkedWithEvents.nonCall stT stTh0 (.base (.jccRel32 .eq relToElse)) pcThenStart
                                hrelT.notHalted hdecJe (by simp [stepRANonCall, hzf, stTh0])
                            have hsafeT : SWStmtSafe (callees.map RALinkedCallee.toLinkEntry) init.readable writable thenBody env w := by
                              simp only [SWStmtSafe, hcond, ↓reduceIte] at hsafe; exact hsafe
                            obtain ⟨nB, stB, hexB, hrelB, _⟩ :=
                              iht c3 c4 r3 r4 pcThenStart pcThenEnd valid validT env w stTh0
                                hcalAlT hcalStT hsafeT { hrelT with pcEq := rfl } hm3 hThen
                            have hdecJmp : decodeLinkedAt image stB.pc = some (.base (.jmpRel32 relToJoin), pcElseStart) := by
                              rw [hrelB.pcEq, hpcElseEq]
                              exact decodeLinkedAt_of_hasBytesAt image pcThenEnd (.base (.jmpRel32 relToJoin)) trivial hbJmp
                            let stJ : RALinkedState := { stB with pc := pcJoin }
                            have hsJmp : StepRALinkedWithEvents cfg image callees init.readable writable havoc [] stB stJ :=
                              StepRALinkedWithEvents.nonCall stB stJ (.base (.jmpRel32 relToJoin)) pcElseStart
                                hrelB.notHalted hdecJmp (by simp [stepRANonCall, hrelJoin, stJ])
                            have hrelJ : RATraceRel plan init stackLimit pcJoin (listInterNat validT validE) _ _ stJ :=
                              tr_raTraceRel_subset_valid (fun _ hx => (tr_mem_listInterNat.mp hx).1) { hrelB with pcEq := rfl }
                            refine ⟨nt + 1 + nB + 1, stJ, ?_, ?_, hm7⟩
                            · simp only [evalStoreWorldStmtWithEvents, hcond, ↓reduceIte]
                              exact tr_trans_nil_right (tr_trans_nil_left (tr_trans_nil_left hexT (.single hsJe)) hexB) (.single hsJmp)
                            · simp only [evalStoreWorldStmtWithEvents, hcond, ↓reduceIte]; exact hrelJ
                          · -- Else-branch
                            have hcondF : (env cond != 0#64) = false := Bool.eq_false_iff.mpr hcond
                            have hzf : evalCond .eq stT.flags = true := by
                              rw [hflT]; simp only [evalCond, flagsOfTest]
                              cases hb : (env cond == 0#64)
                              · simp [bne, hb] at hcondF
                              · rfl
                            let stEl0 : RALinkedState := { stT with pc := pcElseStart }
                            have hsJe : StepRALinkedWithEvents cfg image callees init.readable writable havoc [] stT stEl0 :=
                              StepRALinkedWithEvents.nonCall stT stEl0 (.base (.jccRel32 .eq relToElse)) pcThenStart
                                hrelT.notHalted hdecJe (by simp [stepRANonCall, hzf, hrelElse, stEl0])
                            have hsafeE : SWStmtSafe (callees.map RALinkedCallee.toLinkEntry) init.readable writable elseBody env w := by
                              simp only [SWStmtSafe, hcondF, Bool.false_eq_true, ↓reduceIte] at hsafe; exact hsafe
                            obtain ⟨nB, stB, hexB, hrelB, _⟩ :=
                              ihe c6 c7 r6 r7 pcElseStart pcJoin valid validE env w stEl0
                                hcalAlE hcalStE hsafeE { hrelT with pcEq := rfl } hm6 hElse
                            have hrelJ : RATraceRel plan init stackLimit pcJoin (listInterNat validT validE) _ _ stB :=
                              tr_raTraceRel_subset_valid (fun _ hx => (tr_mem_listInterNat.mp hx).2) hrelB
                            refine ⟨nt + 1 + nB, stB, ?_, ?_, hm7⟩
                            · simp only [evalStoreWorldStmtWithEvents, hcondF, Bool.false_eq_true, ↓reduceIte]
                              exact tr_trans_nil_left (tr_trans_nil_left hexT (.single hsJe)) hexB
                            · simp only [evalStoreWorldStmtWithEvents, hcondF, Bool.false_eq_true, ↓reduceIte]; exact hrelJ
                        · cases hval
                    · cases hval
    · cases hval
  | forLoop countSlot iterSlot body ihb =>
    intro cur cEnd rest rEnd pc pcEnd valid validEnd env w st hcallAl hcalSt hsafe hrel hm hval
    simp only [validateRALinkedStmt] at hval; split at hval
    · rename_i hmeta
      simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq] at hmeta
      rcases hmeta with ⟨⟨⟨hcntV, hcntNotW⟩, hiterNotW⟩, hneCI⟩
      cases hC : plan.loc? countSlot with
      | none => rw [hC] at hval; cases hval
      | some locCnt =>
        rw [hC] at hval
        cases hI : plan.loc? iterSlot with
        | none => rw [hI] at hval; cases hval
        | some locIter =>
          rw [hI] at hval; dsimp only at hval
          cases hLocIter : locIter with
          | const _ => subst hLocIter; cases hval
          | reg rIter =>
            subst hLocIter; dsimp only at hval
            cases hInit : consumeLinkedInsts [.base (.xorSelf32 rIter)] cur rest pc with
            | err => rw [hInit] at hval; cases hval
            | ok c1 r1 pcHead =>
              rw [hInit] at hval; dsimp only at hval; split at hval
              · rename_i hloopMem
                simp only [Bool.and_eq_true, List.contains_iff_mem] at hloopMem
                let valid0 := addUniqueNat iterSlot (evictSameLoc plan iterSlot valid)
                let loopInv := raLoopInv plan body valid0
                cases hCmp : consumeLinkedInsts (loadLocToRegInsts .rax (.reg rIter) ++ loadLocToRegInsts .rcx locCnt ++ [.base (.cmpRR .rax .rcx)]) c1 r1 pcHead with
                | err => rw [hCmp] at hval; cases hval
                | ok c2 r2 pc2 =>
                  rw [hCmp] at hval; dsimp only at hval
                  cases hJaeOp : consumeBytesAt [0x0f, 0x83] c2 r2 pc2 with
                  | err => rw [hJaeOp] at hval; cases hval
                  | ok c3 r3 pc3 =>
                    rw [hJaeOp] at hval; dsimp only at hval
                    cases hJaeRel : readRel32At c3 r3 pc3 with
                    | err => rw [hJaeRel] at hval; cases hval
                    | ok c4 r4 pcBodyStart relExit =>
                      rw [hJaeRel] at hval; dsimp only at hval
                      cases hBodyVal : validateRALinkedStmt plan (callees.map RALinkedCallee.toLinkEntry) body c4 r4 pcBodyStart loopInv with
                      | err => rw [hBodyVal] at hval; cases hval
                      | ok c5 r5 pcInc validBodyOut =>
                        rw [hBodyVal] at hval; dsimp only at hval; split at hval
                        · rename_i hsubOut
                          cases hInc : consumeLinkedInsts [.base (.incReg rIter)] c5 r5 pcInc with
                          | err => rw [hInc] at hval; cases hval
                          | ok c6 r6 pc6 =>
                            rw [hInc] at hval; dsimp only at hval
                            cases hJmpOp : consumeBytesAt [0xe9] c6 r6 pc6 with
                            | err => rw [hJmpOp] at hval; cases hval
                            | ok c7 r7 pc7 =>
                              rw [hJmpOp] at hval; dsimp only at hval
                              cases hJmpRel : readRel32At c7 r7 pc7 with
                              | err => rw [hJmpRel] at hval; cases hval
                              | ok c8 r8 pcExit relBack =>
                                rw [hJmpRel] at hval; dsimp only at hval; split at hval
                                · rename_i htgts
                                  simp only [Bool.and_eq_true, beq_iff_eq] at htgts
                                  simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                                  rcases hsafe with ⟨hcntBound, hiterSafe⟩
                                  simp only [consumeLinkedInsts] at hInit
                                  cases hcX : consumeBytesAt (encodeLinkedInst (.base (.xorSelf32 rIter))) cur rest pc with
                                  | err => rw [hcX] at hInit; cases hInit
                                  | ok ca ra pca =>
                                    rw [hcX] at hInit; injection hInit with he1 he2 he3; subst he1 he2 he3
                                    have hwl := hwfU.2.2.2.2.2.2.2.2.2.1 iterSlot (.reg rIter) hI
                                    simp only [wfRALinkedSlotLoc, Bool.and_eq_true] at hwl
                                    have hneRsp : (rIter == .rsp) = false := beq_false_of_ne (tr_allocatable_ne_scratch_arg hwl.1).1
                                    let st0 : RALinkedState := { st with regs := updateReg st.regs rIter 0#64, flags := flagsOfTest 0#64, pc := pca }
                                    obtain ⟨hs0, hmHead⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
                                      (readable := init.readable) (writable := writable) (havoc := havoc) (st' := st0)
                                      hm hcX trivial hrel.notHalted hrel.pcEq (by simp [stepRANonCall, hneRsp, st0]) rfl
                                    have hsubInv0 : ∀ s ∈ loopInv, s ∈ valid0 := by
                                      intro s hs; dsimp only [loopInv, raLoopInv] at hs; split at hs
                                      · exact (tr_mem_filterCallPreserved.mp hs).1
                                      · exact hs
                                    have hrel0 : RATraceRel plan init stackLimit pca loopInv (updateSlot env iterSlot 0#64) w st0 :=
                                      tr_raTraceRel_subset_valid hsubInv0 (tr_raTraceRel_write_reg hwfPlan hI hrel)
                                    have hiterUnal : ∀ s ∈ loopInv, s ≠ iterSlot →
                                        ∃ sLoc, plan.loc? s = some sLoc ∧ (RALinkedSlotLoc.reg rIter).samePhysicalLoc sLoc = false := by
                                      intro s hs hne
                                      rcases tr_mem_addUniqueNat.mp (hsubInv0 s hs) with rfl | hev
                                      · exact absurd rfl hne
                                      · exact ((tr_mem_evictSameLoc hI).mp hev).2
                                    have hm2 := tr_consumeLinkedInsts_cursor hmHead hCmp
                                    obtain ⟨hbJae, hm4, hpcBodyEq⟩ := tr_hasBytesAt_jcc_of_readRel32 (cc := .uge) hm2 hJaeOp hJaeRel
                                    have hm5 := tr_validateRALinkedStmt_cursor body hm4 hBodyVal
                                    have hm6 := tr_consumeLinkedInsts_cursor hm5 hInc
                                    obtain ⟨hbJmp, hm8, hpcExitEq⟩ := tr_hasBytesAt_jmp_of_readRel32 hm6 hJmpOp hJmpRel
                                    have hbodyExec : ∀ (e : SlotEnv) (w0 : World) (stB0 : RALinkedState),
                                        SWStmtSafe (callees.map RALinkedCallee.toLinkEntry) init.readable writable body e w0 →
                                        RATraceRel plan init stackLimit pcBodyStart loopInv e w0 stB0 →
                                        let rB := evalStoreWorldStmtWithEvents cfg (callees.map RALinkedCallee.toLinkEntry) body e w0
                                        ∃ (nb : Nat) (stB : RALinkedState),
                                          ExecRALinkedWithEvents cfg image callees init.readable writable havoc nb rB.2.2 stB0 stB ∧
                                          RATraceRel plan init stackLimit pcInc loopInv rB.1 rB.2.1 stB := by
                                      intro e w0 stB0 hsB hrelB0
                                      obtain ⟨nb, stB, hexB, hrelB, _⟩ :=
                                        ihb c4 c5 r4 r5 pcBodyStart pcInc loopInv validBodyOut e w0 stB0
                                          (fun h => hcallAl h) hcalSt hsB hrelB0 hm4 hBodyVal
                                      exact ⟨nb, stB, hexB, tr_raTraceRel_subset_valid (tr_mem_of_listSubsetNat hsubOut) hrelB⟩
                                    have hcntUpd : updateSlot env iterSlot 0#64 countSlot = env countSlot := by
                                      simp [updateSlot, beq_false_of_ne hneCI]
                                    obtain ⟨nLoop, stEnd, hexLoop, hrelEnd⟩ :=
                                      tr_exec_forLoop_iter (cfg := cfg) (callees := callees) (writable := writable) (havoc := havoc)
                                        hwfPlan hlim hfit hcfg.stackDisj hcntNotW hiterNotW hneCI hC hI hloopMem.1 hloopMem.2 hiterUnal
                                        rfl (fun _ h => by cases h) hmHead hCmp hbJae hpcBodyEq htgts.1 hm5
                                        (by rw [show pcExit - 5 = pc6 by omega]; exact hInc)
                                        (by rw [show pcExit - 5 = pc6 by omega]; exact hbJmp) (by omega) htgts.2 hbodyExec
                                        (env countSlot).toNat 0 (updateSlot env iterSlot 0#64) w st0
                                        (by rw [hcntUpd]; omega) (by rw [hcntUpd]; omega) (by simp [updateSlot]) hiterSafe hrel0
                                    exact ⟨1 + nLoop, stEnd, tr_trans_nil_left (.single hs0) hexLoop, hrelEnd, hm8⟩
                                · cases hval
                        · cases hval
              · cases hval
          | spill dIter =>
            subst hLocIter; dsimp only at hval
            cases hInit : consumeLinkedInsts [.base (.xorSelf32 .rax), storeSpillInst dIter .rax] cur rest pc with
            | err => rw [hInit] at hval; cases hval
            | ok c1 r1 pcHead =>
              rw [hInit] at hval; dsimp only at hval; split at hval
              · rename_i hloopMem
                simp only [Bool.and_eq_true, List.contains_iff_mem] at hloopMem
                let valid0 := addUniqueNat iterSlot (evictSameLoc plan iterSlot valid)
                let loopInv := raLoopInv plan body valid0
                cases hCmp : consumeLinkedInsts (loadLocToRegInsts .rax (.spill dIter) ++ loadLocToRegInsts .rcx locCnt ++ [.base (.cmpRR .rax .rcx)]) c1 r1 pcHead with
                | err => rw [hCmp] at hval; cases hval
                | ok c2 r2 pc2 =>
                  rw [hCmp] at hval; dsimp only at hval
                  cases hJaeOp : consumeBytesAt [0x0f, 0x83] c2 r2 pc2 with
                  | err => rw [hJaeOp] at hval; cases hval
                  | ok c3 r3 pc3 =>
                    rw [hJaeOp] at hval; dsimp only at hval
                    cases hJaeRel : readRel32At c3 r3 pc3 with
                    | err => rw [hJaeRel] at hval; cases hval
                    | ok c4 r4 pcBodyStart relExit =>
                      rw [hJaeRel] at hval; dsimp only at hval
                      cases hBodyVal : validateRALinkedStmt plan (callees.map RALinkedCallee.toLinkEntry) body c4 r4 pcBodyStart loopInv with
                      | err => rw [hBodyVal] at hval; cases hval
                      | ok c5 r5 pcInc validBodyOut =>
                        rw [hBodyVal] at hval; dsimp only at hval; split at hval
                        · rename_i hsubOut
                          cases hInc : consumeLinkedInsts [loadSpillInst .rax dIter, .base (.incReg .rax), storeSpillInst dIter .rax] c5 r5 pcInc with
                          | err => rw [hInc] at hval; cases hval
                          | ok c6 r6 pc6 =>
                            rw [hInc] at hval; dsimp only at hval
                            cases hJmpOp : consumeBytesAt [0xe9] c6 r6 pc6 with
                            | err => rw [hJmpOp] at hval; cases hval
                            | ok c7 r7 pc7 =>
                              rw [hJmpOp] at hval; dsimp only at hval
                              cases hJmpRel : readRel32At c7 r7 pc7 with
                              | err => rw [hJmpRel] at hval; cases hval
                              | ok c8 r8 pcExit relBack =>
                                rw [hJmpRel] at hval; dsimp only at hval; split at hval
                                · rename_i htgts
                                  simp only [Bool.and_eq_true, beq_iff_eq] at htgts
                                  simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                                  rcases hsafe with ⟨hcntBound, hiterSafe⟩
                                  simp only [consumeLinkedInsts] at hInit
                                  cases hcX : consumeBytesAt (encodeLinkedInst (.base (.xorSelf32 .rax))) cur rest pc with
                                  | err => rw [hcX] at hInit; cases hInit
                                  | ok ca ra pca =>
                                    rw [hcX] at hInit; dsimp only at hInit
                                    cases hcS : consumeBytesAt (encodeLinkedInst (storeSpillInst dIter .rax)) ca ra pca with
                                    | err => rw [hcS] at hInit; cases hInit
                                    | ok cb rb pcb =>
                                      rw [hcS] at hInit; dsimp only at hInit; injection hInit with he1 he2 he3; subst he1 he2 he3
                                      let stX : RALinkedState := { st with regs := updateReg st.regs .rax 0#64, flags := flagsOfTest 0#64, pc := pca }
                                      obtain ⟨hsX, hma⟩ := tr_exec_single_nonCall_nil (cfg := cfg) (callees := callees)
                                        (readable := init.readable) (writable := writable) (havoc := havoc) (st := st) (st' := stX)
                                        hm hcX trivial hrel.notHalted hrel.pcEq (by simp [stepRANonCall, stX]) rfl
                                      have hrelX : RATraceRel plan init stackLimit pca valid env w stX :=
                                        tr_raTraceRel_update_scratch hwfPlan ⟨rfl, by decide, by decide⟩ hrel
                                      have hconS : consumeLinkedInsts [storeSpillInst dIter .rax] ca ra pca = .ok cb rb pcb := by
                                        simp [consumeLinkedInsts, hcS]
                                      obtain ⟨nS, st0, hexS, _, hrel0Full, hmHead⟩ :=
                                        tr_exec_storeRegToLocInsts (cfg := cfg) (callees := callees) (readable := init.readable)
                                          (writable := writable) (havoc := havoc) (val := 0#64) hwfPlan hlim hfit hcfg.stackDisj
                                          ⟨rfl, by decide, by decide⟩ (by dsimp only [stX]; exact updateReg_eq _ _ _) hI rfl hrelX hma hconS
                                      have hsubInv0 : ∀ s ∈ loopInv, s ∈ valid0 := by
                                        intro s hs; dsimp only [loopInv, raLoopInv] at hs; split at hs
                                        · exact (tr_mem_filterCallPreserved.mp hs).1
                                        · exact hs
                                      have hrel0 : RATraceRel plan init stackLimit pcb loopInv (updateSlot env iterSlot 0#64) w st0 :=
                                        tr_raTraceRel_subset_valid hsubInv0 hrel0Full
                                      have hiterUnal : ∀ s ∈ loopInv, s ≠ iterSlot →
                                          ∃ sLoc, plan.loc? s = some sLoc ∧ (RALinkedSlotLoc.spill dIter).samePhysicalLoc sLoc = false := by
                                        intro s hs hne
                                        rcases tr_mem_addUniqueNat.mp (hsubInv0 s hs) with rfl | hev
                                        · exact absurd rfl hne
                                        · exact ((tr_mem_evictSameLoc hI).mp hev).2
                                      have hm2 := tr_consumeLinkedInsts_cursor hmHead hCmp
                                      obtain ⟨hbJae, hm4, hpcBodyEq⟩ := tr_hasBytesAt_jcc_of_readRel32 (cc := .uge) hm2 hJaeOp hJaeRel
                                      have hm5 := tr_validateRALinkedStmt_cursor body hm4 hBodyVal
                                      have hm6 := tr_consumeLinkedInsts_cursor hm5 hInc
                                      obtain ⟨hbJmp, hm8, hpcExitEq⟩ := tr_hasBytesAt_jmp_of_readRel32 hm6 hJmpOp hJmpRel
                                      have hbodyExec : ∀ (e : SlotEnv) (w0 : World) (stB0 : RALinkedState),
                                          SWStmtSafe (callees.map RALinkedCallee.toLinkEntry) init.readable writable body e w0 →
                                          RATraceRel plan init stackLimit pcBodyStart loopInv e w0 stB0 →
                                          let rB := evalStoreWorldStmtWithEvents cfg (callees.map RALinkedCallee.toLinkEntry) body e w0
                                          ∃ (nb : Nat) (stB : RALinkedState),
                                            ExecRALinkedWithEvents cfg image callees init.readable writable havoc nb rB.2.2 stB0 stB ∧
                                            RATraceRel plan init stackLimit pcInc loopInv rB.1 rB.2.1 stB := by
                                        intro e w0 stB0 hsB hrelB0
                                        obtain ⟨nb, stB, hexB, hrelB, _⟩ :=
                                          ihb c4 c5 r4 r5 pcBodyStart pcInc loopInv validBodyOut e w0 stB0
                                            (fun h => hcallAl h) hcalSt hsB hrelB0 hm4 hBodyVal
                                        exact ⟨nb, stB, hexB, tr_raTraceRel_subset_valid (tr_mem_of_listSubsetNat hsubOut) hrelB⟩
                                      have hcntUpd : updateSlot env iterSlot 0#64 countSlot = env countSlot := by
                                        simp [updateSlot, beq_false_of_ne hneCI]
                                      obtain ⟨nLoop, stEnd, hexLoop, hrelEnd⟩ :=
                                        tr_exec_forLoop_iter (cfg := cfg) (callees := callees) (writable := writable) (havoc := havoc)
                                          hwfPlan hlim hfit hcfg.stackDisj hcntNotW hiterNotW hneCI hC hI hloopMem.1 hloopMem.2 hiterUnal
                                          rfl (fun _ h => by cases h) hmHead hCmp hbJae hpcBodyEq htgts.1 hm5
                                          (by rw [show pcExit - 5 = pc6 by omega]; exact hInc)
                                          (by rw [show pcExit - 5 = pc6 by omega]; exact hbJmp) (by omega) htgts.2 hbodyExec
                                          (env countSlot).toNat 0 (updateSlot env iterSlot 0#64) w st0
                                          (by rw [hcntUpd]; omega) (by rw [hcntUpd]; omega) (by simp [updateSlot]) hiterSafe hrel0
                                      exact ⟨1 + nS + nLoop, stEnd,
                                        tr_trans_nil_left (tr_trans_nil_left (.single hsX) hexS) hexLoop, hrelEnd, hm8⟩
                                · cases hval
                        · cases hval
              · cases hval
    · cases hval
  | pair s1 s2 ih1 ih2 =>
    intro cur cEnd rest rEnd pc pcEnd valid validEnd env w st hcallAl hcalSt ⟨hs1, hs2⟩ hrel hm hval
    simp only [validateRALinkedStmt] at hval
    cases hv1 : validateRALinkedStmt plan (callees.map RALinkedCallee.toLinkEntry) s1 cur rest pc valid with
    | err => rw [hv1] at hval; cases hval
    | ok c1 r1 pc1 v1 =>
      rw [hv1] at hval; dsimp only at hval
      have hcalAl1 : raStmtHasCall s1 = true → raPlanCallerStack plan % 16 = 8 :=
        fun h => hcallAl (by simp [raStmtHasCall, h])
      have hcalAl2 : raStmtHasCall s2 = true → raPlanCallerStack plan % 16 = 8 :=
        fun h => hcallAl (by simp [raStmtHasCall, h])
      have hcalSt1 : raMaxCalleeCallStack (callees.map RALinkedCallee.toLinkEntry) s1 ≤ maxCalleeBudget := by
        simp only [raMaxCalleeCallStack] at hcalSt; simp only [Nat.max] at hcalSt; omega
      have hcalSt2 : raMaxCalleeCallStack (callees.map RALinkedCallee.toLinkEntry) s2 ≤ maxCalleeBudget := by
        simp only [raMaxCalleeCallStack] at hcalSt; simp only [Nat.max] at hcalSt; omega
      obtain ⟨n1, st1, hex1, hrel1, hm1⟩ :=
        ih1 cur c1 rest r1 pc pc1 valid v1 env w st hcalAl1 hcalSt1 hs1 hrel hm hv1
      have her1 := tr_evalStoreWorldStmtWithEvents_erases cfg (callees.map RALinkedCallee.toLinkEntry) s1 env w
      have h1e : (evalStoreWorldStmtWithEvents cfg (callees.map RALinkedCallee.toLinkEntry) s1 env w).1 =
          (evalStoreWorldStmt (callees.map RALinkedCallee.toLinkEntry) s1 env w).1 := congrArg Prod.fst her1
      have h1w : (evalStoreWorldStmtWithEvents cfg (callees.map RALinkedCallee.toLinkEntry) s1 env w).2.1 =
          (evalStoreWorldStmt (callees.map RALinkedCallee.toLinkEntry) s1 env w).2 := congrArg Prod.snd her1
      have hs2' : SWStmtSafe (callees.map RALinkedCallee.toLinkEntry) init.readable writable s2
          (evalStoreWorldStmtWithEvents cfg (callees.map RALinkedCallee.toLinkEntry) s1 env w).1
          (evalStoreWorldStmtWithEvents cfg (callees.map RALinkedCallee.toLinkEntry) s1 env w).2.1 := by
        rw [h1e, h1w]; exact hs2
      obtain ⟨n2, st2, hex2, hrel2, hm2⟩ :=
        ih2 c1 cEnd r1 rEnd pc1 pcEnd v1 validEnd _ _ st1 hcalAl2 hcalSt2 hs2' hrel1 hm1 hval
      exact ⟨n1 + n2, st2, hex1.trans hex2, hrel2, hm2⟩

/-! ============================================================================
    SECTION 5: General Trace Soundness Theorems (Theorems 3 & 4) &
               Wave 2 Instantiation Combinator
    ============================================================================ -/

private theorem tr_validateRALinked_linkTableWellFormed
    {prog : StoreWorldProg} {plan : RALinkedPlan}
    {callees : List RALinkedCallee} {imageChunks : List (List UInt8)}
    (hval : validateRALinked prog plan callees imageChunks = true) :
    linkTableWellFormed (callees.map RALinkedCallee.toLinkEntry) = true := by
  unfold validateRALinked at hval; dsimp only at hval
  split at hval
  · rename_i hwfAndLink; simp only [Bool.and_eq_true] at hwfAndLink; exact hwfAndLink.2
  · cases hval

private theorem tr_validateRALinked_halting_witness
    (cfg : ProtectedEventConfig)
    (prog : StoreWorldProg) (plan : RALinkedPlan) (callees : List RALinkedCallee)
    (imageChunks : List (List UInt8))
    (hval : validateRALinked prog plan callees imageChunks = true)
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hentry : EntryOK prog plan callees init writable stackLimit)
    (hcfg : RAConfigOK cfg callees init writable stackLimit) :
    let linkTable := callees.map RALinkedCallee.toLinkEntry
    let srcEvs := (evalWithEvents cfg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).2.2
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents cfg imageChunks.flatten callees init.readable writable havoc
        steps srcEvs (mkInitialRAState init stackLimit stackMem0) post ∧
      post.halted = true := by
  dsimp only
  obtain ⟨halignEntry, hbudgetLe, hdisj, hsafe, hiface⟩ := hentry
  unfold validateRALinked at hval; dsimp only at hval
  split at hval
  · rename_i hwfAndLink; simp only [Bool.and_eq_true] at hwfAndLink
    obtain ⟨hwfPlan, _⟩ := hwfAndLink
    cases hProSave : consumeLinkedInsts (prologueSaveInsts plan) [] imageChunks 0 with
    | err => rw [hProSave] at hval; cases hval
    | ok c1 r1 pc1 =>
      rw [hProSave] at hval; dsimp only at hval
      cases hProArgs : validatePrologueArgs plan 0 raArgGprs c1 r1 pc1 [] with
      | err => rw [hProArgs] at hval; cases hval
      | ok c2 r2 pc2 valid0 =>
        rw [hProArgs] at hval; dsimp only at hval
        cases hBody : validateRALinkedStmt plan (callees.map RALinkedCallee.toLinkEntry) prog.body c2 r2 pc2 valid0 with
        | err => rw [hBody] at hval; cases hval
        | ok c3 r3 pc3 validEnd =>
          rw [hBody] at hval; dsimp only at hval
          split at hval
          · rename_i hretValidB
            have hretValid : prog.retSlot ∈ validEnd := List.contains_iff_mem.mp hretValidB
            cases hretLoc : plan.loc? prog.retSlot with
            | none => rw [hretLoc] at hval; cases hval
            | some retLoc =>
              rw [hretLoc] at hval; dsimp only at hval
              cases hEpi : consumeLinkedInsts (epilogueRestoreInsts plan retLoc) c3 r3 pc3 with
              | err => rw [hEpi] at hval; cases hval
              | ok c4 r4 pc4 =>
                rw [hEpi] at hval; dsimp only at hval
                have hcallerFit : raPlanCallerStack plan ≤ stackLimit := by
                  unfold raStaticStackBound at hbudgetLe; omega
                obtain ⟨nPro, st0, hexPro, hrel0, hm2⟩ :=
                  tr_exec_prologue (cfg := cfg) (callees := callees) (writable := writable) (havoc := havoc)
                    hwfPlan hdisj hcallerFit hcfg.stackDisj hProSave hProArgs
                have hm3 := tr_validateRALinkedStmt_cursor prog.body hm2 hBody
                have hm4 := tr_consumeLinkedInsts_cursor hm3 hEpi
                have hplaced : ∀ lc ∈ callees, hasBytesAt imageChunks.flatten lc.targetOff lc.calleeBytes :=
                  tr_validatePlacedCallees_sound callees c4 r4 pc4 hm4 hval
                have hwfU := tr_wfRALinkedPlan_unpack hwfPlan
                obtain ⟨nBody, stEnd, hexBody, hrelEnd, _⟩ :=
                  tr_validateRALinkedStmt_logged (cfg := cfg) (callees := callees) (writable := writable) (havoc := havoc)
                    (maxCalleeBudget := raMaxCalleeCallStack (callees.map RALinkedCallee.toLinkEntry) prog.body)
                    hwfPlan halignEntry hdisj hbudgetLe hplaced hiface hcfg prog.body
                    c2 c3 r2 r3 pc2 pc3 valid0 validEnd
                    (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } st0
                    hwfU.2.2.2.2.2.2.2.2.2.2 (Nat.le_refl _) hsafe hrel0 hm2 hBody
                obtain ⟨nEpi, post, hexEpi, hhalt⟩ :=
                  tr_exec_epilogue (cfg := cfg) (callees := callees) (writable := writable) (havoc := havoc)
                    hwfPlan hdisj.1 hcallerFit hcfg.stackDisj hretValid hretLoc hrelEnd hm3 hEpi
                exact ⟨nPro + nBody + nEpi, post,
                  tr_trans_nil_right (tr_trans_nil_left hexPro hexBody) hexEpi, hhalt⟩
          · cases hval
  · cases hval

/-- **Constructive Logged Soundness Theorem (`validateRALinked_logged_sound`)**:
Combines `tr_validateRALinked_halting_witness` with `X86_64RegAllocLinkedSem.validateRALinked_sound`
via halting determinism, producing a halting logged execution with exact `srcEvs`, `raCallerStepBound`,
and full `LinkedPost`! -/
theorem validateRALinked_logged_sound
    (cfg : ProtectedEventConfig)
    (prog : StoreWorldProg) (plan : RALinkedPlan) (callees : List RALinkedCallee)
    (imageChunks : List (List UInt8))
    (hval : validateRALinked prog plan callees imageChunks = true)
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hentry : EntryOK prog plan callees init writable stackLimit)
    (hcfg : RAConfigOK cfg callees init writable stackLimit) :
    let linkTable := callees.map RALinkedCallee.toLinkEntry
    let srcEvs := (evalWithEvents cfg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).2.2
    ∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents cfg imageChunks.flatten callees init.readable writable havoc
        steps srcEvs (mkInitialRAState init stackLimit stackMem0) post ∧
      steps ≤ raCallerStepBound prog plan linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
      LinkedPost prog plan callees init writable stackLimit post := by
  dsimp only
  have hwf := tr_validateRALinked_linkTableWellFormed hval
  have hiface := hentry.2.2.2.2
  obtain ⟨n0, post0, hex0, hn0, hpost0⟩ :=
    validateRALinked_sound prog plan callees imageChunks hval init writable stackLimit stackMem0 havoc hentry
  obtain ⟨evs0, hex0Log⟩ := execRALinked_lift_events (cfg := cfg) hex0
  obtain ⟨n1, post1, hex1, hhalt1⟩ :=
    tr_validateRALinked_halting_witness cfg prog plan callees imageChunks hval init writable stackLimit stackMem0 havoc hentry hcfg
  obtain ⟨hnEq, _, hpEq⟩ := execRALinkedWithEvents_halted_det hwf hiface hex0Log hpost0.1 hex1 hhalt1
  rw [← hnEq, ← hpEq] at hex1
  exact ⟨n0, post0, hex1, hn0, hpost0⟩

/-- **Theorem 3 — Halted Trace Equality (`validateRALinked_halted_trace_eq`)**:
For EVERY halted execution under `validateRALinked = true`, `EntryOK`, and `RAConfigOK`,
the instruction-derived machine event trace `machEvs` is **IDENTICALLY EQUAL** to `srcEvs`! -/
theorem validateRALinked_halted_trace_eq
    (cfg : ProtectedEventConfig)
    (prog : StoreWorldProg) (plan : RALinkedPlan) (callees : List RALinkedCallee)
    (imageChunks : List (List UInt8))
    (hval : validateRALinked prog plan callees imageChunks = true)
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hentry : EntryOK prog plan callees init writable stackLimit)
    (hcfg : RAConfigOK cfg callees init writable stackLimit)
    {steps : Nat} {machEvs : List ProtectedEvent} {post : RALinkedState}
    (hex : ExecRALinkedWithEvents cfg imageChunks.flatten callees init.readable writable havoc
      steps machEvs (mkInitialRAState init stackLimit stackMem0) post)
    (hhalt : post.halted = true) :
    machEvs = (evalWithEvents cfg prog (callees.map RALinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0).2.2 := by
  have hwf := tr_validateRALinked_linkTableWellFormed hval
  have hiface := hentry.2.2.2.2
  obtain ⟨_, postH, hexH, _, hpostH⟩ :=
    validateRALinked_logged_sound cfg prog plan callees imageChunks hval init writable stackLimit stackMem0 havoc hentry hcfg
  exact (execRALinkedWithEvents_halted_det hwf hiface hex hhalt hexH hpostH.1).2.1

/-- Strengthened Theorem 3 bundling `machEvs = srcEvs`, `steps ≤ raCallerStepBound`, and full
`LinkedPost` for EVERY halted `ExecRALinkedWithEvents` execution. -/
theorem validateRALinked_halted_full
    (cfg : ProtectedEventConfig)
    (prog : StoreWorldProg) (plan : RALinkedPlan) (callees : List RALinkedCallee)
    (imageChunks : List (List UInt8))
    (hval : validateRALinked prog plan callees imageChunks = true)
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hentry : EntryOK prog plan callees init writable stackLimit)
    (hcfg : RAConfigOK cfg callees init writable stackLimit)
    {steps : Nat} {machEvs : List ProtectedEvent} {post : RALinkedState}
    (hex : ExecRALinkedWithEvents cfg imageChunks.flatten callees init.readable writable havoc
      steps machEvs (mkInitialRAState init stackLimit stackMem0) post)
    (hhalt : post.halted = true) :
    let linkTable := callees.map RALinkedCallee.toLinkEntry
    machEvs = (evalWithEvents cfg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).2.2 ∧
    steps ≤ raCallerStepBound prog plan linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
    LinkedPost prog plan callees init writable stackLimit post := by
  dsimp only
  have hwf := tr_validateRALinked_linkTableWellFormed hval
  have hiface := hentry.2.2.2.2
  obtain ⟨nH, postH, hexH, hnH, hpostH⟩ :=
    validateRALinked_logged_sound cfg prog plan callees imageChunks hval init writable stackLimit stackMem0 havoc hentry hcfg
  obtain ⟨hnEq, hevEq, hpEq⟩ := execRALinkedWithEvents_halted_det hwf hiface hex hhalt hexH hpostH.1
  subst hnEq; subst hpEq
  exact ⟨hevEq, hnH, hpostH⟩

/-- **Theorem 4 — Prefix Correspondence & Authorization (`validateRALinked_prefix_trace_authorized`)**:
For EVERY partial (including 0-step `ExecRALinkedWithEvents.refl`) or halted execution under
`validateRALinked = true`, `EntryOK`, and `RAConfigOK`:
1. `machEvs` is a prefix of `srcEvs` (`∃ rest, machEvs ++ rest = srcEvs`), AND
2. `EventTraceAuthorized policy machEvs` holds whenever `EventTraceAuthorized policy srcEvs` holds! -/
theorem validateRALinked_prefix_trace_authorized
    (cfg : ProtectedEventConfig)
    (prog : StoreWorldProg) (plan : RALinkedPlan) (callees : List RALinkedCallee)
    (imageChunks : List (List UInt8))
    (hval : validateRALinked prog plan callees imageChunks = true)
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hentry : EntryOK prog plan callees init writable stackLimit)
    (hcfg : RAConfigOK cfg callees init writable stackLimit)
    {steps : Nat} {machEvs : List ProtectedEvent} {st : RALinkedState}
    (hex : ExecRALinkedWithEvents cfg imageChunks.flatten callees init.readable writable havoc
      steps machEvs (mkInitialRAState init stackLimit stackMem0) st) :
    let srcEvs := (evalWithEvents cfg prog (callees.map RALinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0).2.2
    (∃ rest : List ProtectedEvent, machEvs ++ rest = srcEvs) ∧
    (∀ policy : AuthorityPolicy,
      EventTraceAuthorized policy srcEvs → EventTraceAuthorized policy machEvs) := by
  dsimp only
  have hwf := tr_validateRALinked_linkTableWellFormed hval
  have hiface := hentry.2.2.2.2
  obtain ⟨_, postH, hexH, _, hpostH⟩ :=
    validateRALinked_logged_sound cfg prog plan callees imageChunks hval init writable stackLimit stackMem0 havoc hentry hcfg
  obtain ⟨rest, hpref⟩ := execRALinkedWithEvents_prefix_of_halting hwf hiface hexH hpostH.1 hex
  refine ⟨⟨rest, hpref⟩, fun policy hauth => ?_⟩
  rw [← hpref] at hauth
  exact eventTraceAuthorized_prefix policy machEvs rest hauth

/-- **Wave 2 Instantiation Combinator (`validateRALinked_all_execs_trace_authorized`)**:
Single reusable entry point for `NobleComposedNvmeAuthE2E.lean` (and any future composed RA root).
Given ANY validated `(prog, plan, callees, imageChunks)` (`validateRALinked = true`), `EntryOK`,
`RAConfigOK`, `policy`, and source-level `EventTraceAuthorized policy srcEvs`, immediately yields
for arbitrary initial `stackMem0 : Mem` and universal `havoc : RAHavoc`:
1. Halting logged execution witness with exact `srcEvs`, `raCallerStepBound`, and `LinkedPost`,
2. Unconditional `EventTraceAuthorized policy machEvs`, prefix correspondence, AND exact
   `machEvs = srcEvs` + `LinkedPost` on halt for EVERY logged execution (halted OR partial,
   including 0-step `refl`), AND
3. Unconditional auditing for EVERY unlogged `ExecRALinked` execution via Theorem 1 lifting
   (ZERO unlogged executions escape trace auditing)! -/
theorem validateRALinked_all_execs_trace_authorized
    (cfg : ProtectedEventConfig) (policy : AuthorityPolicy)
    (prog : StoreWorldProg) (plan : RALinkedPlan) (callees : List RALinkedCallee)
    (imageChunks : List (List UInt8))
    (hval : validateRALinked prog plan callees imageChunks = true)
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hentry : EntryOK prog plan callees init writable stackLimit)
    (hcfg : RAConfigOK cfg callees init writable stackLimit)
    (hSrcAuth : EventTraceAuthorized policy
      (evalWithEvents cfg prog (callees.map RALinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0).2.2) :
    let linkTable := callees.map RALinkedCallee.toLinkEntry
    let srcEvs := (evalWithEvents cfg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).2.2
    let s0 := mkInitialRAState init stackLimit stackMem0
    -- (1) Halting execution existence with exact trace & full ABI/heap/stack postcondition
    (∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents cfg imageChunks.flatten callees init.readable writable havoc
        steps srcEvs s0 post ∧
      steps ≤ raCallerStepBound prog plan linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
      LinkedPost prog plan callees init writable stackLimit post ∧
      EventTraceAuthorized policy srcEvs) ∧
    -- (2) ALL logged executions (halted AND partial, including 0-step `refl`)
    (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents cfg imageChunks.flatten callees init.readable writable havoc
        steps machEvs s0 st →
      (∃ rest : List ProtectedEvent, machEvs ++ rest = srcEvs) ∧
      EventTraceAuthorized policy machEvs ∧
      (st.halted = true →
        machEvs = srcEvs ∧
        steps ≤ raCallerStepBound prog plan linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
        LinkedPost prog plan callees init writable stackLimit st)) ∧
    -- (3) ALL unlogged `ExecRALinked` executions lifted into logged trace auditing
    (∀ (steps : Nat) (st : RALinkedState),
      ExecRALinked imageChunks.flatten callees init.readable writable havoc steps s0 st →
      ∃ machEvs : List ProtectedEvent,
        ExecRALinkedWithEvents cfg imageChunks.flatten callees init.readable writable havoc
          steps machEvs s0 st ∧
        (∃ rest : List ProtectedEvent, machEvs ++ rest = srcEvs) ∧
        EventTraceAuthorized policy machEvs ∧
        (st.halted = true →
          machEvs = srcEvs ∧
          steps ≤ raCallerStepBound prog plan linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
          LinkedPost prog plan callees init writable stackLimit st)) := by
  dsimp only
  obtain ⟨nH, postH, hexH, hnH, hpostH⟩ :=
    validateRALinked_logged_sound cfg prog plan callees imageChunks hval init writable stackLimit stackMem0 havoc hentry hcfg
  have hAllLogged :
      ∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg imageChunks.flatten callees init.readable writable havoc
          steps machEvs (mkInitialRAState init stackLimit stackMem0) st →
        (∃ rest : List ProtectedEvent, machEvs ++ rest =
          (evalWithEvents cfg prog (callees.map RALinkedCallee.toLinkEntry)
            init.rdi init.rsi init.rdx init.rcx init.mem0).2.2) ∧
        EventTraceAuthorized policy machEvs ∧
        (st.halted = true →
          machEvs = (evalWithEvents cfg prog (callees.map RALinkedCallee.toLinkEntry)
            init.rdi init.rsi init.rdx init.rcx init.mem0).2.2 ∧
          steps ≤ raCallerStepBound prog plan (callees.map RALinkedCallee.toLinkEntry)
            init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
          LinkedPost prog plan callees init writable stackLimit st) := by
    intro steps machEvs st hex
    obtain ⟨hpref, hauthOf⟩ :=
      validateRALinked_prefix_trace_authorized cfg prog plan callees imageChunks hval
        init writable stackLimit stackMem0 havoc hentry hcfg hex
    exact ⟨hpref, hauthOf policy hSrcAuth, fun hhalt =>
      validateRALinked_halted_full cfg prog plan callees imageChunks hval
        init writable stackLimit stackMem0 havoc hentry hcfg hex hhalt⟩
  refine ⟨⟨nH, postH, hexH, hnH, hpostH, hSrcAuth⟩, hAllLogged, ?_⟩
  intro steps st hexUnlogged
  obtain ⟨machEvs, hexLogged⟩ := execRALinked_lift_events (cfg := cfg) hexUnlogged
  exact ⟨machEvs, hexLogged, hAllLogged steps machEvs st hexLogged⟩

/-! ============================================================================
    SECTION 6: Concrete Non-Trivial `calleeEvents` Instantiation Witness &
               Fail-Closed Negative Control (Wave 2 Template)
    ============================================================================ -/

section ConcreteNonTrivialWitness

def demoAuthId : AuthorityId := 10
def demoSinkId : SinkId := 20
def demoRightWrite : BitVec 64 := 2#64

/-- Concrete non-trivial `calleeEvents` for `raScaleSmall` (`calleeIdx = 0` calls `raKvSlotCommit`):
emits a real authority invocation minting a matching permit followed by a protected sink commit
consuming that permit (NON-EMPTY trace bound to actual call arguments `a0, a1, a2, a3`)! -/
def demoScaleSmallCfg : ProtectedEventConfig where
  protectedRegions := []
  calleeEvents := fun idx a0 a1 a2 _ _ =>
    if idx == 0 then
      let req : AuthRequest := { principal := a1, objectId := a0, generation := a2, rights := demoRightWrite }
      let permit : AuthPermit := { authorityId := demoAuthId, principal := a1, objectId := a0, generation := a2, rights := demoRightWrite }
      [.invokeAuthority demoAuthId req (some permit),
       .commitProtectedSink demoSinkId a0 (some permit)]
    else []

def demoScaleSmallPolicy (obj gen : BitVec 64) : AuthorityPolicy where
  allowedReadRegions := []
  allowedWriteRegions := []
  allowedAuthorities := [demoAuthId]
  sinkRules := [{ sinkId := demoSinkId, requiredAuthority := demoAuthId, requiredRightsMask := demoRightWrite }]
  liveGeneration := fun o => if o == obj then some gen else none
  authorityApproves := fun aid _ => aid == demoAuthId

/-- Concrete non-trivial instantiation witness proving `validateRALinked_all_execs_trace_authorized`
works end-to-end on `X86_64RegAllocLinkedSem.raScaleSmall` with concrete non-empty `calleeEvents`,
arbitrary `stackMem0`, and universal `havoc`! -/
theorem demo_raScaleSmall_nontrivial_trace_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (havoc : RAHavoc)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 80 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : X86_64StoreWorldSem.SWEntryPreSat raScaleSmallPre init writable) :
    let key := readLoadWidthBE init.mem0 (init.rsi + 0#64) .u64
    let policy := demoScaleSmallPolicy init.rdi key
    let req : AuthRequest := { principal := 1#64, objectId := init.rdi, generation := key, rights := demoRightWrite }
    let permit : AuthPermit := { authorityId := demoAuthId, principal := 1#64, objectId := init.rdi, generation := key, rights := demoRightWrite }
    let expectedEvs : List ProtectedEvent :=
      [.invokeAuthority demoAuthId req (some permit),
       .commitProtectedSink demoSinkId init.rdi (some permit)]
    -- Every partial OR halted execution is authorized AND every halted execution emits `expectedEvs`!
    (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents demoScaleSmallCfg raScaleSmallImageChunks.flatten raScaleSmallCallees
        init.readable writable havoc steps machEvs (mkInitialRAState init stackLimit stackMem0) st →
      (∃ rest : List ProtectedEvent, machEvs ++ rest = expectedEvs) ∧
      EventTraceAuthorized policy machEvs ∧
      (st.halted = true → machEvs = expectedEvs)) ∧
    -- Every unlogged `ExecRALinked` execution lifts to an authorized logged execution!
    (∀ (steps : Nat) (st : RALinkedState),
      ExecRALinked raScaleSmallImageChunks.flatten raScaleSmallCallees
        init.readable writable havoc steps (mkInitialRAState init stackLimit stackMem0) st →
      ∃ machEvs : List ProtectedEvent,
        ExecRALinkedWithEvents demoScaleSmallCfg raScaleSmallImageChunks.flatten raScaleSmallCallees
          init.readable writable havoc steps machEvs (mkInitialRAState init stackLimit stackMem0) st ∧
        EventTraceAuthorized policy machEvs ∧
        (st.halted = true → machEvs = expectedEvs)) := by
  dsimp only
  have hsafeStmt := X86_64StoreWorldSem.checkStoreWorldSafeWithCallees_sound raScaleSmallProg
    (raScaleSmallCallees.map RALinkedCallee.toLinkEntry) raScaleSmallPre raScaleSmallSWPreMap
    raScaleSmall_safe raScaleSmall_swPreMap_sound init writable hpre
  have hentry : EntryOK raScaleSmallProg raScaleSmallPlan raScaleSmallCallees init writable stackLimit :=
    ⟨halign, hstack, hdisj, hsafeStmt.2, fun lc hlc => by
      rcases List.mem_singleton.mp hlc with rfl
      exact raKvSlotCommit_satisfies_interface 128⟩
  have hcfg : RAConfigOK demoScaleSmallCfg raScaleSmallCallees init writable stackLimit := {
    arityOk := by
      intro idx e hget a0 a1 a2 a3 b0 b1 b2 b3 mem h0 h1 h2 _
      cases idx with
      | zero =>
        simp only [raScaleSmallCallees, List.map_cons, List.map_nil, List.getElem?_cons_zero,
          Option.some.injEq] at hget
        subst hget
        have ha0 : a0 = b0 := h0 (by decide)
        have ha1 : a1 = b1 := h1 (by decide)
        have ha2 : a2 = b2 := h2 (by decide)
        subst ha0; subst ha1; subst ha2; rfl
      | succ k => simp [raScaleSmallCallees] at hget
    memLocal := by
      intro idx e hget a0 a1 a2 a3 m1 m2 _ _
      rfl
    stackDisj := protectedRegionsDisjointFromStack_nil init.rsp0 stackLimit
  }
  have hsrcEq :
      (evalWithEvents demoScaleSmallCfg raScaleSmallProg (raScaleSmallCallees.map RALinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0).2.2 =
      let key := readLoadWidthBE init.mem0 (init.rsi + 0#64) .u64
      let req : AuthRequest := { principal := 1#64, objectId := init.rdi, generation := key, rights := demoRightWrite }
      let permit : AuthPermit := { authorityId := demoAuthId, principal := 1#64, objectId := init.rdi, generation := key, rights := demoRightWrite }
      [.invokeAuthority demoAuthId req (some permit),
       .commitProtectedSink demoSinkId init.rdi (some permit)] := by
    simp [evalWithEvents, evalStoreWorldStmtWithEvents, raScaleSmallProg, raScaleSmallCallees,
      X86_64StoreWorldSem.seqSWStmts, X86_64StoreWorldSem.seqSWStmtsFuel,
      demoScaleSmallCfg, initSlotEnv, updateSlot, evalArgAt, protectedReadEvents]
  have hsrcAuth :
      EventTraceAuthorized (demoScaleSmallPolicy init.rdi (readLoadWidthBE init.mem0 (init.rsi + 0#64) .u64))
        (evalWithEvents demoScaleSmallCfg raScaleSmallProg (raScaleSmallCallees.map RALinkedCallee.toLinkEntry)
          init.rdi init.rsi init.rdx init.rcx init.mem0).2.2 := by
    rw [hsrcEq]
    simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
      stepEventTraceAuth, demoScaleSmallPolicy, consumeOnePermit, demoAuthId, demoSinkId,
      demoRightWrite]
  obtain ⟨_, hAllLogged, hAllUnlogged⟩ :=
    validateRALinked_all_execs_trace_authorized demoScaleSmallCfg
      (demoScaleSmallPolicy init.rdi (readLoadWidthBE init.mem0 (init.rsi + 0#64) .u64))
      raScaleSmallProg raScaleSmallPlan raScaleSmallCallees raScaleSmallImageChunks
      raScaleSmall_validated init writable stackLimit stackMem0 havoc hentry hcfg hsrcAuth
  rw [hsrcEq] at hAllLogged hAllUnlogged
  refine ⟨fun steps machEvs st hex => ?_, fun steps st hex => ?_⟩
  · obtain ⟨hpref, hauth, hhalt⟩ := hAllLogged steps machEvs st hex
    exact ⟨hpref, hauth, fun hh => (hhalt hh).1⟩
  · obtain ⟨machEvs, hexL, _, hauth, hhalt⟩ := hAllUnlogged steps st hex
    exact ⟨machEvs, hexL, hauth, fun hh => (hhalt hh).1⟩

/-- Fail-closed negative control: attempting `commitProtectedSink` WITHOUT a prior matching
`invokeAuthority` permit is strictly rejected (`= false`) by `checkEventTraceAuthorized`. -/
theorem neg_unpermitted_sink_commit_rejected (obj gen : BitVec 64) :
    let forgedPermit : AuthPermit :=
      { authorityId := demoAuthId, principal := 1#64, objectId := obj, generation := gen, rights := demoRightWrite }
    checkEventTraceAuthorized (demoScaleSmallPolicy obj gen)
      [.commitProtectedSink demoSinkId obj (some forgedPermit)] = false := by
  unfold checkEventTraceAuthorized checkEventTraceAuthFrom stepEventTraceAuth
    demoScaleSmallPolicy consumeOnePermit demoAuthId demoSinkId demoRightWrite
  simp

end ConcreteNonTrivialWitness

end NobleRegAllocTraceSem
