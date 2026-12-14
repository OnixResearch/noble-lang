/-
# Inclusive Native-Instruction Accounting & Built-in Callee Table (`X86_64InclusiveAccounting`)

Pure Lean 4.35 formal proof (`0 sorryAx`, `0` native `bv_decide`/`native_decide` axioms —
strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`, strict 8 MiB `nanoda_bin` +
`con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`) closing Step 5A of the
Noble instruction-layer plan:

1. **Fixed Inclusive Native-Instruction Accounting Convention (`StepRALinkedInclusive`,
   `ExecRALinkedInclusive`):**
   - Every non-call native instruction (`StepRALinked.nonCall`, including prologue, ALU, memory,
     branches, and `ret`) charges **`+1`** native instruction.
   - Every `callRel32` transition invoking callee `ic` with instruction-derived inclusive count
     `childInsns` (where `childInsns ≥ 1` ALREADY includes the callee's own body instructions,
     any nested descendants' instructions, AND its terminating `ret`) charges
     **`callInstructionCost + childInsns` (`= 1 + childInsns`)** native instructions.
2. **Two Required General Theorems:**
   - `execRALinkedInclusive_charges_call_child_ret`: every `callRel32` transition strictly adds
     `callInstructionCost (1) + childInclusiveInsns` (including child body + `ret`), and
     sequential execution adds inclusive counts (`execRALinkedInclusive_trans`).
   - `execRALinkedInclusive_corresponds_to_concrete_exec`: exact two-way correspondence with
     `ExecRALinked` and concrete execution functions (`execFn` / `runRALinkedDet`), proving
     that under `InclusiveCalleeInterface` on all callees, any `ExecRALinked` run lifts to an
     exact `ExecRALinkedInclusive` run with
     `totalNativeInsns ≤ outerNonCallInsns + sumCallSiteBounds callSites`
     (`= outerNonCallInsns + ∑ callSites (1 + childInclusiveBound)`).
3. **Uniform `InclusiveCalleeInterface` Across ALL 7 Built-in Callee Kinds:**
   - Covers `fnv1a_hash_u8`, `bytes_eq_avx512`, `rfc1071_cksum_u8`, `resp_index_lf_avx512`,
     `k1_base_scalar`, `k1_fast_bitmask`, and `k1_avx2_lut` with instruction-derived native
     instruction observers, concrete `peakStackFn`, `CalleeInterfaceHolds`, and a uniform
     `builtinInclusiveInterface` table.
4. **Concrete 2-Level Nested Caller (`nested_caller_inclusive_bound`) & Negative Control
   (`neg_outer_steps_undercounts_nested_call`):**
   - Concrete validated 2-level nested caller `outer -> mid -> rfc1071_cksum_u8` proving
     `totalNativeInsns ≤ outer_insns + 1 + (mid_insns + 1 + leaf_insns)` directly as an
     instance of `execRALinkedInclusive_corresponds_to_concrete_exec`.
   - Negative control proving raw outer `ExecRALinked` step count strictly undercounts
     `ExecRALinkedInclusive` whenever any invoked callee executes `> 0` body instructions
     (and concretely on `outer -> mid -> rfc1071_cksum_u8`).
-/

import X86_64RegAllocLinkedSem
import X86_64ContractSwapSem

set_option autoImplicit false

namespace X86_64InclusiveAccounting

open NobleMemSem (Mem MemRange inRange inRangeB inRangeSpanB inAnyRangeSpanB
  memFramePreserved memFramePreserved_refl readU8Bv writeU64)
open X86_64MemSem (MemAbiInitState MemAbiPostState MemState execMemLoop execX86MemAbi
  decodeProgram findInstr initMemStateFromAbi evalCond)
open X86_64Avx2Sem (Avx2State Avx2AbiInitState Avx2AbiPostState execAvx2Loop execX86Avx2Abi
  decodeAvx2Program findAvx2Instr initAvx2StateFromAbi countRespRange countPredRange)
open X86_64CallLinkSem (CalleeContract LinkEntry CalleeResourceSound CalleeFramePreserving
  StackMemDisjoint spanAuthorized linkTableWellFormed hasBytesAt
  fnv1aHashU8DefaultHash fnv1aHashU8Contract execFnv1aCallee execFnv1aPeakStack
  fnv1a_hash_u8_resource_sound fnv1a_frame_preserving
  bytesEqAvx512DefaultHash bytesEqAvx512Contract execBytesEqCallee execBytesEqPeakStack
  execMemEqLoopPeakStack bytes_eq_avx512_resource_sound bytesEq_frame_preserving
  rfc1071CksumU8DefaultHash rfc1071CksumU8Contract execCksumCallee execCksumPeakStack
  execCksumLoopPeakStack rfc1071_cksum_u8_resource_sound rfc1071_frame_preserving
  respIndexLfAvx512DefaultHash respIndexLfAvx512Contract execRespIndexCallee execRespIndexPeakStack
  execRespIndexLoopPeakStack resp_index_lf_avx512_resource_sound)
open X86_64ContractSwapSem (byteClassScannerContractHash byteClassScannerContract
  byteClassScanner_frame_preserving execK1MemCallee execK1MemPeakStack execMemLoopPeakStack
  k1_base_resource_sound k1_fast_resource_sound
  execK1Avx2Callee execK1Avx2PeakStack execAvx2LoopPeakStack k1_avx2_resource_sound)
open X86_64StoreWorldSem (StoreWorldProg StoreWorldStmt StoreWorldEntryPre
  SWEntryPreSat SWPreMapSound checkStoreWorldSafeWithCallees checkStoreWorldSafeWithCallees_sound
  swArityOkB)
open X86_64RegAllocSem (Gpr RegFile X86Flags applyRel32 writeMem64Le readMem64Le updateReg)
open X86_64RegAllocLinkedSem (LinkedX86Inst decodeLinkedAt encodeLinkedInst
  RALinkedState RALinkedCallee RAHavoc raDefaultHavoc applyCallPostRegs
  CalleeMemLocal CalleeResourceSoundUnified calleeResourceSound_to_unified
  CalleeInterfaceHolds stepRANonCall StepRALinked ExecRALinked
  RALinkedPlan RALinkedSlotLoc validateRALinked validateRALinked_sound
  emitRALinkedImageChunks mkInitialRAState EntryOK LinkedPost
  raStaticStackBound raCallerStepBound raCalleeStepBound
  stepRALinkedDet runRALinkedDet mkRegAllocCallee regallocCallee_satisfies_interface
  fnv1aRACallee builtinCallee_fnv1a_satisfies_interface inStackRegionB)

/-! ============================================================================
    SECTION 1: Fixed Accounting Convention & Weighted Execution Semantics
    ============================================================================ -/

/-- Fixed native-instruction cost of a `call rel32` instruction (`1` native x86-64 instruction). -/
abbrev callInstructionCost : Nat := 1

/-- Fixed native-instruction cost of a terminating `ret` instruction (`1` native x86-64 instruction). -/
abbrev retInstructionCost : Nat := 1

/-- Inclusive callee descriptor pairing a placed `RALinkedCallee` with its concrete
instruction-derived native-instruction observer `inclusiveInsnsFn` (which counts EVERY
native instruction executed by the callee and all its descendants, including its terminating
`ret`, under ONE fixed accounting convention) and its symbolic upper bound `inclusiveBoundFn`. -/
structure InclusiveCallee where
  callee           : RALinkedCallee
  inclusiveInsnsFn : List UInt8 → List MemRange → Nat → MemAbiInitState → Option Nat
  inclusiveBoundFn : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → Nat

/-- Record of one executed `callRel32` site during an inclusive linked execution:
- `targetOff`: placed callee byte offset,
- `childInsns`: exact observed inclusive native instructions executed by the child
  (including the child's body, all nested descendants, and its terminating `ret`),
- `childBound`: callee's declared symbolic inclusive upper bound evaluated on the call's entry inputs. -/
structure ExecutedCallSite where
  targetOff  : Nat
  childInsns : Nat
  childBound : Nat
  deriving DecidableEq, Repr

/-- Exact sum `∑ callSites (1 + childInsns)` across executed call sites. -/
def sumCallSiteActual (sites : List ExecutedCallSite) : Nat :=
  sites.foldr (fun cs acc => (callInstructionCost + cs.childInsns) + acc) 0

/-- Exact sum `∑ callSites (1 + childInclusiveBound)` across executed call sites. -/
def sumCallSiteBounds (sites : List ExecutedCallSite) : Nat :=
  sites.foldr (fun cs acc => (callInstructionCost + cs.childBound) + acc) 0

private theorem sumCallSiteActual_append (xs ys : List ExecutedCallSite) :
    sumCallSiteActual (xs ++ ys) = sumCallSiteActual xs + sumCallSiteActual ys := by
  induction xs with
  | nil => simp [sumCallSiteActual]
  | cons x xs ih =>
    simp only [List.cons_append, sumCallSiteActual, List.foldr_cons] at ih ⊢
    omega

private theorem sumCallSiteBounds_append (xs ys : List ExecutedCallSite) :
    sumCallSiteBounds (xs ++ ys) = sumCallSiteBounds xs + sumCallSiteBounds ys := by
  induction xs with
  | nil => simp [sumCallSiteBounds]
  | cons x xs ih =>
    simp only [List.cons_append, sumCallSiteBounds, List.foldr_cons] at ih ⊢
    omega

private theorem sumCallSiteActual_le_bounds (sites : List ExecutedCallSite)
    (h : ∀ cs ∈ sites, cs.childInsns ≤ cs.childBound) :
    sumCallSiteActual sites ≤ sumCallSiteBounds sites := by
  induction sites with
  | nil => exact Nat.le_refl 0
  | cons cs rest ih =>
    have h1 := h cs (List.mem_cons_self ..)
    have h2 := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp only [sumCallSiteActual, sumCallSiteBounds, List.foldr_cons] at h2 ⊢
    omega

/-- Uniform compositional inclusive-accounting interface extending `CalleeInterfaceHolds`
with concrete instruction-derived native-instruction accounting (`inclusiveInsnsFn`),
symbolic inclusive upper bound (`inclusiveBoundFn`), and concrete `peakStackFn`. -/
structure InclusiveCalleeInterface (ic : InclusiveCallee) : Prop where
  iface : CalleeInterfaceHolds ic.callee
  bound_sound :
    ∀ (init : MemAbiInitState) (writable : List MemRange) (fuel : Nat) (post : MemAbiPostState),
      init.rsp0.toNat % 16 = 8 →
      StackMemDisjoint init.rsp0 ic.callee.contract.calleeStackBytes init.readable writable →
      ic.callee.contract.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →
      ic.callee.execFn ic.callee.calleeBytes writable fuel init = some post →
      ∃ childInsns : Nat,
        ic.inclusiveInsnsFn ic.callee.calleeBytes writable fuel init = some childInsns ∧
        retInstructionCost ≤ childInsns ∧
        childInsns ≤ ic.inclusiveBoundFn init.rdi init.rsi init.rdx init.rcx init.mem0
  insns_det :
    ∀ (init : MemAbiInitState) (writable : List MemRange) (f1 f2 n1 n2 : Nat),
      ic.inclusiveInsnsFn ic.callee.calleeBytes writable f1 init = some n1 →
      ic.inclusiveInsnsFn ic.callee.calleeBytes writable f2 init = some n2 →
      n1 = n2

/-- Single weighted machine step under ONE fixed native-instruction accounting convention:
- `.nonCall`: executes `stepRANonCall`, charges `1` native instruction (`1` outer non-call, `[]` call sites).
- `.callRel32`: executes `ic.callee.execFn` + `ic.callee.peakStackFn` + `ic.inclusiveInsnsFn`,
  charges `callInstructionCost + childInsns` (`= 1 + childInsns`, where `childInsns` already includes
  the child's body instructions, all nested descendants, and its terminating `ret`). -/
inductive StepRALinkedInclusive (image : List UInt8) (callees : List InclusiveCallee)
    (readable writable : List MemRange) (havoc : RAHavoc) :
    RALinkedState → RALinkedState → Nat → Nat → List ExecutedCallSite → Prop where
  | nonCall (st st' : RALinkedState) (inst : LinkedX86Inst) (nextPc : Nat)
      (hrun : st.halted = false)
      (hdec : decodeLinkedAt image st.pc = some (inst, nextPc))
      (hstep : stepRANonCall readable writable inst st nextPc = some st') :
      StepRALinkedInclusive image callees readable writable havoc st st' 1 1 []
  | callRel32 (st : RALinkedState) (rel32 : BitVec 32) (nextPc targetOff : Nat)
      (ic : InclusiveCallee) (fuel childPeak childInsns : Nat) (cPost : MemAbiPostState)
      (hrun : st.halted = false)
      (hdec : decodeLinkedAt image st.pc = some (.callRel32 rel32, nextPc))
      (halign : (st.regs .rsp).toNat % 16 = 0)
      (htgt : applyRel32 nextPc rel32 = some targetOff)
      (hmemIc : ic ∈ callees)
      (hoff : ic.callee.targetOff = targetOff)
      (hbytes : hasBytesAt image targetOff ic.callee.calleeBytes)
      (hchildDisj : StackMemDisjoint (st.regs .rsp - 8#64) ic.callee.contract.calleeStackBytes readable writable)
      (hchildPre :
        let childRsp0 := st.regs .rsp - 8#64
        let memPushed := writeMem64Le st.mem childRsp0 (BitVec.ofNat 64 nextPc)
        ic.callee.contract.precond (st.regs .rdi) (st.regs .rsi) (st.regs .rdx) (st.regs .rcx)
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
        ic.callee.execFn ic.callee.calleeBytes writable fuel cInit = some cPost ∧
        ic.callee.peakStackFn ic.callee.calleeBytes writable fuel cInit = some childPeak ∧
        ic.inclusiveInsnsFn ic.callee.calleeBytes writable fuel cInit = some childInsns ∧
        retInstructionCost ≤ childInsns ∧
        cPost.retPc = BitVec.ofNat 64 nextPc ∧
        cPost.rsp = st.regs .rsp) :
      StepRALinkedInclusive image callees readable writable havoc st
        { regs := applyCallPostRegs cPost (havoc.callerSaved st.callCount)
          flags := havoc.flags st.callCount
          mem := fun a =>
            if inStackRegionB (st.regs .rsp - 8#64) ic.callee.contract.calleeStackBytes a
            then havoc.childStack st.callCount a
            else cPost.mem a
          pc := nextPc
          halted := false
          retPc := st.retPc
          stackDepth := st.stackDepth
          peakStack := Nat.max st.peakStack (st.stackDepth + 8 + childPeak)
          callCount := st.callCount + 1 }
        (callInstructionCost + childInsns)
        0
        [{ targetOff := targetOff
           childInsns := childInsns
           childBound := ic.inclusiveBoundFn (st.regs .rdi) (st.regs .rsi) (st.regs .rdx) (st.regs .rcx)
             (writeMem64Le st.mem (st.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) }]

/-- Multi-step weighted execution relation (`ExecRALinkedInclusive`) tracking:
- `outerSteps`: exact `ExecRALinked` outer step count,
- `totalNativeInsns`: exact inclusive native x86-64 instructions executed by caller AND all descendants,
- `outerNonCallInsns`: exact non-call native instructions executed in the caller itself,
- `callSites`: exact ordered list of executed call sites with observed `childInsns` and `childBound`. -/
inductive ExecRALinkedInclusive (image : List UInt8) (callees : List InclusiveCallee)
    (readable writable : List MemRange) (havoc : RAHavoc) :
    Nat → Nat → Nat → List ExecutedCallSite → RALinkedState → RALinkedState → Prop where
  | refl (st : RALinkedState) :
      ExecRALinkedInclusive image callees readable writable havoc 0 0 0 [] st st
  | step {outerSteps totalInsns nonCallInsns stepInsns stepNonCall : Nat}
      {stepSites restSites : List ExecutedCallSite} {s0 s1 s2 : RALinkedState}
      (h1 : StepRALinkedInclusive image callees readable writable havoc s0 s1 stepInsns stepNonCall stepSites)
      (hrest : ExecRALinkedInclusive image callees readable writable havoc
        outerSteps totalInsns nonCallInsns restSites s1 s2) :
      ExecRALinkedInclusive image callees readable writable havoc
        (outerSteps + 1) (stepInsns + totalInsns) (stepNonCall + nonCallInsns)
        (stepSites ++ restSites) s0 s2

theorem ExecRALinkedInclusive.single {image callees readable writable havoc stepInsns stepNonCall stepSites s0 s1}
    (h : StepRALinkedInclusive image callees readable writable havoc s0 s1 stepInsns stepNonCall stepSites) :
    ExecRALinkedInclusive image callees readable writable havoc 1 stepInsns stepNonCall stepSites s0 s1 := by
  have h1 := ExecRALinkedInclusive.step h (.refl s1)
  simpa using h1

/-- **Sequential Additivity (`execRALinkedInclusive_trans`)**:
Sequential execution adds `outerSteps`, `totalNativeInsns`, and `outerNonCallInsns`, and
concatenates executed `callSites`. -/
theorem execRALinkedInclusive_trans
    {image callees readable writable havoc o1 o2 t1 t2 nc1 nc2 cs1 cs2 s0 s1 s2}
    (h1 : ExecRALinkedInclusive image callees readable writable havoc o1 t1 nc1 cs1 s0 s1)
    (h2 : ExecRALinkedInclusive image callees readable writable havoc o2 t2 nc2 cs2 s1 s2) :
    ExecRALinkedInclusive image callees readable writable havoc
      (o1 + o2) (t1 + t2) (nc1 + nc2) (cs1 ++ cs2) s0 s2 := by
  induction h1 with
  | refl _ => simpa using h2
  | step hs _ ih =>
    have hstep := ExecRALinkedInclusive.step hs (ih h2)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, List.append_assoc] using hstep

/-- Exact algebraic accounting invariant on every `ExecRALinkedInclusive` run:
`outerSteps = outerNonCallInsns + callSites.length` and
`totalNativeInsns = outerNonCallInsns + ∑ callSites (1 + childInsns)`. -/
theorem execRALinkedInclusive_exact_decomposition
    {image callees readable writable havoc outerSteps totalInsns nonCallInsns callSites s0 s1}
    (h : ExecRALinkedInclusive image callees readable writable havoc
      outerSteps totalInsns nonCallInsns callSites s0 s1) :
    outerSteps = nonCallInsns + callSites.length ∧
    totalInsns = nonCallInsns + sumCallSiteActual callSites ∧
    s1.callCount = s0.callCount + callSites.length ∧
    (∀ cs ∈ callSites, retInstructionCost ≤ cs.childInsns) := by
  induction h with
  | refl _ =>
    exact ⟨rfl, rfl, rfl, fun _ hm => by cases hm⟩
  | @step _ _ _ _ _ _ _ s0' s1' _ h1 _ ih =>
    rcases ih with ⟨ho, ht, hcc, hret⟩
    cases h1 with
    | nonCall _ inst nextPc _ _ hstep =>
      have hccStep : s1'.callCount = s0'.callCount := by
        cases inst with
        | callRel32 _ => simp [stepRANonCall] at hstep
        | loadMemSub _ _ _ _ | storeMemSub _ _ _ _ | bswap16Reg _ | bswap32Reg _ | bswap64Reg _
        | loadSpillNeg128 _ | storeSpillNeg128 _ | loadSpill32 _ _ | storeSpill32 _ _ =>
          simp only [stepRANonCall] at hstep
          repeat (any_goals split at hstep)
          all_goals (cases hstep; try rfl)
        | base b =>
          cases b <;>
            (simp only [stepRANonCall] at hstep
             repeat (any_goals split at hstep)
             all_goals (cases hstep; try rfl))
      refine ⟨by simp [ho]; omega, by simp [sumCallSiteActual, ht]; omega, ?_, by simpa using hret⟩
      rw [hcc, hccStep]; simp
    | callRel32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcallExec =>
      refine ⟨by simp [ho]; omega, ?_, ?_, ?_⟩
      · simp only [List.singleton_append, sumCallSiteActual, List.foldr_cons] at ht ⊢
        omega
      · simp only [List.singleton_append, List.length_cons]
        rw [hcc]; dsimp only; omega
      · intro cs hcs
        rcases List.mem_cons.mp hcs with rfl | hrest
        · exact hcallExec.2.2.2.1
        · exact hret cs hrest

/-! ============================================================================
    SECTION 2: Required General Theorems (Step 5A Core)
    ============================================================================ -/

/-- **General Theorem 1 (`execRALinkedInclusive_charges_call_child_ret`)**:
Under our fixed native-instruction convention, every `callRel32` transition invoking a callee
whose inclusive execution executes `childBodyInsns` body/descendant instructions plus its
terminating `ret` (`childInsns = childBodyInsns + retInstructionCost`) strictly adds
`callInstructionCost + childInsns` (`= 1 + childBodyInsns + 1`) to the inclusive count while
advancing `outerSteps` by `1`; and composing any prefix + `callRel32` + suffix execution adds
inclusive native instruction counts verbatim (`preInsns + (1 + childInsns) + postInsns`). -/
theorem execRALinkedInclusive_charges_call_child_ret
    {image callees readable writable havoc}
    {oPre tPre ncPre oPost tPost ncPost : Nat}
    {csPre csPost : List ExecutedCallSite}
    {s0 s1 s2 s3 : RALinkedState}
    {nextPc targetOff : Nat}
    {ic : InclusiveCallee} {childBodyInsns : Nat}
    (hpre : ExecRALinkedInclusive image callees readable writable havoc oPre tPre ncPre csPre s0 s1)
    (hcall : StepRALinkedInclusive image callees readable writable havoc s1 s2
      (callInstructionCost + (childBodyInsns + retInstructionCost)) 0
      [{ targetOff := targetOff
         childInsns := childBodyInsns + retInstructionCost
         childBound := ic.inclusiveBoundFn (s1.regs .rdi) (s1.regs .rsi) (s1.regs .rdx) (s1.regs .rcx)
           (writeMem64Le s1.mem (s1.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) }])
    (hpost : ExecRALinkedInclusive image callees readable writable havoc oPost tPost ncPost csPost s2 s3) :
    ExecRALinkedInclusive image callees readable writable havoc
      (oPre + 1 + oPost)
      (tPre + (callInstructionCost + (childBodyInsns + retInstructionCost)) + tPost)
      (ncPre + ncPost)
      (csPre ++ [{ targetOff := targetOff
                   childInsns := childBodyInsns + retInstructionCost
                   childBound := ic.inclusiveBoundFn (s1.regs .rdi) (s1.regs .rsi) (s1.regs .rdx) (s1.regs .rcx)
                     (writeMem64Le s1.mem (s1.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) }] ++ csPost)
      s0 s3 ∧
    (tPre + (callInstructionCost + (childBodyInsns + retInstructionCost)) + tPost) =
      tPre + (1 + childBodyInsns + 1) + tPost := by
  have hmid := ExecRALinkedInclusive.single hcall
  have h12 := execRALinkedInclusive_trans hpre hmid
  have h123 := execRALinkedInclusive_trans h12 hpost
  refine ⟨by simpa [Nat.add_zero] using h123, by unfold callInstructionCost retInstructionCost; omega⟩

/-- Direct erasure from `StepRALinkedInclusive` to `StepRALinked`. -/
theorem stepRALinkedInclusive_erase
    {image callees readable writable havoc s0 s1 stepInsns stepNonCall stepSites}
    (h : StepRALinkedInclusive image callees readable writable havoc s0 s1 stepInsns stepNonCall stepSites) :
    StepRALinked image (callees.map InclusiveCallee.callee) readable writable havoc s0 s1 := by
  cases h with
  | nonCall _ inst nextPc hrun hdec hstep =>
    exact .nonCall s0 s1 inst nextPc hrun hdec hstep
  | callRel32 rel32 nextPc targetOff ic fuel childPeak childInsns cPost
      hrun hdec halign htgt hmemIc hoff hbytes hchildDisj hchildPre hcallExec =>
    exact .callRel32 s0 rel32 nextPc targetOff ic.callee fuel childPeak cPost
      hrun hdec halign htgt (List.mem_map_of_mem hmemIc) hoff hbytes hchildDisj hchildPre
      ⟨hcallExec.1, hcallExec.2.1, hcallExec.2.2.2.2.1, hcallExec.2.2.2.2.2⟩

/-- Direct erasure from `ExecRALinkedInclusive` to `ExecRALinked`. -/
theorem execRALinkedInclusive_erase
    {image callees readable writable havoc outerSteps totalInsns nonCallInsns callSites s0 s1}
    (h : ExecRALinkedInclusive image callees readable writable havoc
      outerSteps totalInsns nonCallInsns callSites s0 s1) :
    ExecRALinked image (callees.map InclusiveCallee.callee) readable writable havoc outerSteps s0 s1 := by
  induction h with
  | refl st => exact .refl st
  | step h1 _ ih => exact .step (stepRALinkedInclusive_erase h1) ih

private theorem childRsp0_mod16_of_aligned {rsp : BitVec 64} (halign : rsp.toNat % 16 = 0) :
    (rsp - 8#64).toNat % 16 = 8 := by
  have hsub : (rsp - 8#64).toNat = (2 ^ 64 - 8 + rsp.toNat) % 2 ^ 64 := BitVec.toNat_sub rsp 8#64
  have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
  rw [hsub]; omega

/-- Lift a single `StepRALinked` step into `StepRALinkedInclusive` when every callee satisfies
`InclusiveCalleeInterface`, proving exact per-call bound `childInsns ≤ childBound`. -/
private theorem stepRALinked_to_inclusive
    {image : List UInt8} {callees : List InclusiveCallee}
    (hiface : ∀ ic ∈ callees, InclusiveCalleeInterface ic)
    {readable writable : List MemRange} {havoc : RAHavoc} {s0 s1 : RALinkedState}
    (h : StepRALinked image (callees.map InclusiveCallee.callee) readable writable havoc s0 s1) :
    ∃ stepInsns stepNonCall stepSites,
      StepRALinkedInclusive image callees readable writable havoc s0 s1 stepInsns stepNonCall stepSites ∧
      (∀ cs ∈ stepSites, retInstructionCost ≤ cs.childInsns ∧ cs.childInsns ≤ cs.childBound) := by
  cases h with
  | nonCall _ inst nextPc hrun hdec hstep =>
    exact ⟨1, 1, [], .nonCall s0 s1 inst nextPc hrun hdec hstep, fun _ hm => by cases hm⟩
  | callRel32 rel32 nextPc targetOff lc fuel childPeak cPost
      hrun hdec halign htgt hmemLc hoff hbytes hchildDisj hchildPre hcallExec =>
    rcases List.mem_map.mp hmemLc with ⟨ic, hmemIc, rfl⟩
    let childRsp0 := s0.regs .rsp - 8#64
    let memPushed := writeMem64Le s0.mem childRsp0 (BitVec.ofNat 64 nextPc)
    let cInit : MemAbiInitState := {
      rdi := s0.regs .rdi, rsi := s0.regs .rsi, rdx := s0.regs .rdx, rcx := s0.regs .rcx,
      rax0 := s0.regs .rax, rbx0 := s0.regs .rbx, rbp0 := s0.regs .rbp,
      r8_0 := s0.regs .r8, r9_0 := s0.regs .r9, r10_0 := s0.regs .r10, r11_0 := s0.regs .r11,
      r12_0 := s0.regs .r12, r13_0 := s0.regs .r13,
      r14_0 := s0.regs .r14, r15_0 := s0.regs .r15,
      zf0 := s0.flags.zf, sf0 := s0.flags.sf, of0 := s0.flags.of_, cf0 := s0.flags.cf,
      rsp0 := childRsp0, retAddr := BitVec.ofNat 64 nextPc,
      mem0 := memPushed, readable := readable }
    have halignC : cInit.rsp0.toNat % 16 = 8 := childRsp0_mod16_of_aligned halign
    obtain ⟨childInsns, hinsnsEq, hretLe, hboundLe⟩ :=
      (hiface ic hmemIc).bound_sound cInit writable fuel cPost halignC hchildDisj hchildPre hcallExec.1
    refine ⟨callInstructionCost + childInsns, 0,
      [{ targetOff := targetOff
         childInsns := childInsns
         childBound := ic.inclusiveBoundFn (s0.regs .rdi) (s0.regs .rsi) (s0.regs .rdx) (s0.regs .rcx) memPushed }],
      .callRel32 s0 rel32 nextPc targetOff ic fuel childPeak childInsns cPost
        hrun hdec halign htgt hmemIc hoff hbytes hchildDisj hchildPre
        ⟨hcallExec.1, hcallExec.2.1, hinsnsEq, hretLe, hcallExec.2.2.1, hcallExec.2.2.2⟩,
      ?_⟩
    intro cs hcs
    rcases List.mem_singleton.mp hcs with rfl
    exact ⟨hretLe, hboundLe⟩

private theorem stepRALinked_eq_stepDet_bridge
    {image : List UInt8} {callees : List RALinkedCallee}
    (hwf : linkTableWellFormed (callees.map RALinkedCallee.toLinkEntry) = true)
    (hiface : ∀ lc ∈ callees, CalleeInterfaceHolds lc)
    {readable writable : List MemRange} {havoc : RAHavoc} {a b : RALinkedState}
    (hs : StepRALinked image callees readable writable havoc a b) :
    a.halted = false ∧
    stepRALinkedDet image callees hiface readable writable havoc a = some b := by
  open Classical in
  cases hs with
  | nonCall _ inst nextPc hrun hdec hns =>
    refine ⟨hrun, ?_⟩
    unfold stepRALinkedDet
    rw [hrun]; simp only [Bool.false_eq_true, ↓reduceIte, hdec]
    cases inst with
    | callRel32 _ => simp [stepRANonCall] at hns
    | base _ | loadMemSub _ _ _ _ | storeMemSub _ _ _ _ | bswap16Reg _ | bswap32Reg _ | bswap64Reg _
    | loadSpillNeg128 _ | storeSpillNeg128 _ | loadSpill32 _ _ | storeSpill32 _ _ => exact hns
  | callRel32 rel32 nextPc targetOff lc fuel childPeak cPost
      hrun hdec halign htgt hmemLc hoff hbytes hchildDisj hchildPre hcallExec =>
    refine ⟨hrun, ?_⟩
    unfold stepRALinkedDet
    rw [hrun]; simp only [Bool.false_eq_true, ↓reduceIte, hdec]
    have hexW : ∃ (targetOff' : Nat) (lc' : RALinkedCallee),
        applyRel32 nextPc rel32 = some targetOff' ∧
        lc' ∈ callees ∧ lc'.targetOff = targetOff' ∧
        hasBytesAt image targetOff' lc'.calleeBytes ∧
        (a.regs .rsp).toNat % 16 = 0 ∧
        StackMemDisjoint (a.regs .rsp - 8#64) lc'.contract.calleeStackBytes readable writable ∧
        lc'.contract.precond (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
          (writeMem64Le a.mem (a.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) readable writable :=
      ⟨targetOff, lc, htgt, hmemLc, hoff, hbytes, halign, hchildDisj, hchildPre⟩
    simp only [dite_eq_left_of_eq_true (eq_true hexW)]
    have htEq : Classical.choose hexW = targetOff :=
      Option.some.inj ((Classical.choose_spec (Classical.choose_spec hexW)).1.symm.trans htgt)
    have huniq : ∀ {x y : RALinkedCallee}, x ∈ callees → y ∈ callees → x.targetOff = y.targetOff → x = y := by
      have haux : ∀ (cs : List RALinkedCallee) (seen : List Nat),
          X86_64CallLinkSem.linkTargetsDistinctAux (cs.map RALinkedCallee.toLinkEntry) seen = true →
          ∀ x ∈ cs, ∀ y ∈ cs, x.targetOff = y.targetOff → x = y := by
        intro cs
        induction cs with
        | nil => intro _ _ x hx; cases hx
        | cons c rest ih =>
          intro seen hw x hx y hy heq
          simp only [List.map_cons, X86_64CallLinkSem.linkTargetsDistinctAux,
            Bool.and_eq_true, Bool.not_eq_true'] at hw
          have hnot_rest : ∀ z ∈ rest, z.targetOff ≠ c.targetOff := by
            intro z hz hzc
            have hrec : ∀ (es : List LinkEntry) (sn : List Nat),
                X86_64CallLinkSem.linkTargetsDistinctAux es sn = true →
                ∀ e ∈ es, ∀ w ∈ sn, e.targetOff ≠ w := by
              intro es
              induction es with
              | nil => intro _ _ e he; cases he
              | cons e0 es0 ihe =>
                intro sn hw0 e he w hws
                simp only [X86_64CallLinkSem.linkTargetsDistinctAux,
                  Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases List.mem_cons.mp he with rfl | he'
                · intro hweq; subst hweq
                  have hc : sn.contains e.targetOff = true := List.contains_iff_mem.mpr hws
                  rw [hc] at hw0; exact Bool.noConfusion hw0.1.2
                · exact ihe _ hw0.2 e he' w (List.mem_cons_of_mem _ hws)
            exact hrec _ _ hw.2 z.toLinkEntry (List.mem_map_of_mem hz) c.targetOff (List.mem_cons_self ..) hzc
          rcases List.mem_cons.mp hx with rfl | hx'
          · rcases List.mem_cons.mp hy with rfl | hy'
            · rfl
            · exact absurd heq.symm (hnot_rest y hy')
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact absurd heq (hnot_rest x hx')
            · exact ih _ hw.2 x hx' y hy' heq
      exact fun {x y} hx hy heq => haux callees [] hwf x hx y hy heq
    have hlcEq : Classical.choose (Classical.choose_spec hexW) = lc :=
      huniq (Classical.choose_spec (Classical.choose_spec hexW)).2.1 hmemLc
        ((Classical.choose_spec (Classical.choose_spec hexW)).2.2.1.trans (htEq.trans hoff.symm))
    let lc' := Classical.choose (Classical.choose_spec hexW)
    let h2 := Classical.choose_spec (Classical.choose_spec hexW)
    let cInit : MemAbiInitState := {
      rdi := a.regs .rdi, rsi := a.regs .rsi, rdx := a.regs .rdx, rcx := a.regs .rcx,
      rax0 := a.regs .rax, rbx0 := a.regs .rbx, rbp0 := a.regs .rbp,
      r8_0 := a.regs .r8, r9_0 := a.regs .r9, r10_0 := a.regs .r10, r11_0 := a.regs .r11,
      r12_0 := a.regs .r12, r13_0 := a.regs .r13,
      r14_0 := a.regs .r14, r15_0 := a.regs .r15,
      zf0 := a.flags.zf, sf0 := a.flags.sf, of0 := a.flags.of_, cf0 := a.flags.cf,
      rsp0 := a.regs .rsp - 8#64, retAddr := BitVec.ofNat 64 nextPc,
      mem0 := writeMem64Le a.mem (a.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc), readable := readable }
    have halign_c : cInit.rsp0.toNat % 16 = 8 := childRsp0_mod16_of_aligned halign
    let hr := (hiface lc' h2.2.1).1 cInit writable halign_c h2.2.2.2.2.2.1 h2.2.2.2.2.2.2
    let hr1 := Classical.choose_spec hr
    let childPeak' := Classical.choose hr1
    let cPost' := Classical.choose (Classical.choose_spec hr1)
    have hspec' := Classical.choose_spec (Classical.choose_spec hr1)
    have hcPostEq : cPost' = cPost :=
      hspec'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ hspec'.2.2.1 (by simpa [lc', hlcEq, cInit] using hcallExec.1)
    have hpeakEq : childPeak' = childPeak :=
      hspec'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ _ hspec'.2.2.2.1 (by simpa [lc', hlcEq, cInit] using hcallExec.2.1)
    simp only [Option.some.injEq]
    change ({
      regs := applyCallPostRegs cPost' (havoc.callerSaved a.callCount)
      flags := havoc.flags a.callCount
      mem := fun addr =>
        if inStackRegionB (a.regs .rsp - 8#64) lc'.contract.calleeStackBytes addr
        then havoc.childStack a.callCount addr
        else cPost'.mem addr
      pc := nextPc
      halted := false
      retPc := a.retPc
      stackDepth := a.stackDepth
      peakStack := Nat.max a.peakStack (a.stackDepth + 8 + childPeak')
      callCount := a.callCount + 1 } : RALinkedState) = _
    rw [hcPostEq, hpeakEq, show lc' = lc from hlcEq]

private theorem execRALinked_to_runDet_bridge
    {image : List UInt8} {callees : List RALinkedCallee}
    (hwf : linkTableWellFormed (callees.map RALinkedCallee.toLinkEntry) = true)
    (hiface : ∀ lc ∈ callees, CalleeInterfaceHolds lc)
    {readable writable : List MemRange} {havoc : RAHavoc} {n : Nat} {s0 s1 : RALinkedState}
    (hex : ExecRALinked image callees readable writable havoc n s0 s1)
    (hhalt : s1.halted = true) :
    runRALinkedDet image callees hiface readable writable havoc n s0 = some s1 := by
  induction hex with
  | refl st => simp [runRALinkedDet, hhalt]
  | step hs _ ih =>
    obtain ⟨hrun, hdet⟩ := stepRALinked_eq_stepDet_bridge hwf hiface hs
    simp only [runRALinkedDet, hrun, Bool.false_eq_true, ↓reduceIte, hdet]
    exact ih hhalt

/-- **General Theorem 2 (`execRALinkedInclusive_corresponds_to_concrete_exec`)**:
Two-way correspondence between `ExecRALinked` (bound to concrete machine execution via
`execFn` / `runRALinkedDet`) and `ExecRALinkedInclusive`:
1. **Forward (Lifting + Inclusive Native-Instruction Bound):** If every callee `ic ∈ callees`
   satisfies `InclusiveCalleeInterface ic`, then ANY `ExecRALinked` run of `outerSteps` steps
   yields an exact `ExecRALinkedInclusive` run with the identical endpoints `(s0, s1)` and
   `outerSteps` such that:
   - `totalNativeInsns = outerNonCallInsns + sumCallSiteActual callSites`,
   - `totalNativeInsns ≤ outerNonCallInsns + sumCallSiteBounds callSites`
     (`= outerNonCallInsns + ∑ callSites (1 + childInclusiveBound)`),
   - every executed call site satisfies `retInstructionCost ≤ cs.childInsns ∧ cs.childInsns ≤ cs.childBound`,
   - AND whenever `s1.halted = true`, the concrete deterministic machine executor `runRALinkedDet`
     (which invokes every child's concrete `execFn`) returns `some s1`.
2. **Backward (Exact Erasure):** Conversely, EVERY `ExecRALinkedInclusive` run erases directly
   to `ExecRALinked` on the exact same `(outerSteps, s0, s1)`, and when `s1.halted = true`,
   agrees with `runRALinkedDet`. -/
theorem execRALinkedInclusive_corresponds_to_concrete_exec
    {image : List UInt8} {callees : List InclusiveCallee}
    (hwf : linkTableWellFormed ((callees.map InclusiveCallee.callee).map RALinkedCallee.toLinkEntry) = true)
    (hiface : ∀ ic ∈ callees, InclusiveCalleeInterface ic)
    {readable writable : List MemRange} {havoc : RAHavoc}
    {outerSteps : Nat} {s0 s1 : RALinkedState} :
    (ExecRALinked image (callees.map InclusiveCallee.callee) readable writable havoc outerSteps s0 s1 →
      ∃ totalNativeInsns outerNonCallInsns callSites,
        ExecRALinkedInclusive image callees readable writable havoc
          outerSteps totalNativeInsns outerNonCallInsns callSites s0 s1 ∧
        outerSteps = outerNonCallInsns + callSites.length ∧
        totalNativeInsns = outerNonCallInsns + sumCallSiteActual callSites ∧
        totalNativeInsns ≤ outerNonCallInsns + sumCallSiteBounds callSites ∧
        (∀ cs ∈ callSites, retInstructionCost ≤ cs.childInsns ∧ cs.childInsns ≤ cs.childBound) ∧
        (s1.halted = true →
          runRALinkedDet image (callees.map InclusiveCallee.callee)
            (fun lc hlc => by rcases List.mem_map.mp hlc with ⟨ic, hic, rfl⟩; exact (hiface ic hic).iface)
            readable writable havoc outerSteps s0 = some s1)) ∧
    (∀ totalNativeInsns outerNonCallInsns callSites,
      ExecRALinkedInclusive image callees readable writable havoc
        outerSteps totalNativeInsns outerNonCallInsns callSites s0 s1 →
      ExecRALinked image (callees.map InclusiveCallee.callee) readable writable havoc outerSteps s0 s1 ∧
      (s1.halted = true →
        runRALinkedDet image (callees.map InclusiveCallee.callee)
          (fun lc hlc => by rcases List.mem_map.mp hlc with ⟨ic, hic, rfl⟩; exact (hiface ic hic).iface)
          readable writable havoc outerSteps s0 = some s1)) := by
  have hcalIface : ∀ lc ∈ callees.map InclusiveCallee.callee, CalleeInterfaceHolds lc := by
    intro lc hlc; rcases List.mem_map.mp hlc with ⟨ic, hic, rfl⟩; exact (hiface ic hic).iface
  constructor
  · intro hex
    have hlifted : ∃ totalInsns nonCallInsns callSites,
        ExecRALinkedInclusive image callees readable writable havoc
          outerSteps totalInsns nonCallInsns callSites s0 s1 ∧
        (∀ cs ∈ callSites, retInstructionCost ≤ cs.childInsns ∧ cs.childInsns ≤ cs.childBound) := by
      induction hex with
      | refl st =>
        exact ⟨0, 0, [], .refl st, fun _ hm => by cases hm⟩
      | step h1 hrest ih =>
        obtain ⟨sInsns, sNc, sSites, hsInc, hsBnd⟩ := stepRALinked_to_inclusive hiface h1
        obtain ⟨rInsns, rNc, rSites, hrInc, hrBnd⟩ := ih
        refine ⟨sInsns + rInsns, sNc + rNc, sSites ++ rSites, .step hsInc hrInc, ?_⟩
        intro cs hcs
        rcases List.mem_append.mp hcs with hL | hR
        · exact hsBnd cs hL
        · exact hrBnd cs hR
    obtain ⟨totalInsns, nonCallInsns, callSites, hinc, hcsBnd⟩ := hlifted
    obtain ⟨ho, ht, _, _⟩ := execRALinkedInclusive_exact_decomposition hinc
    have hle : totalInsns ≤ nonCallInsns + sumCallSiteBounds callSites := by
      rw [ht]
      have hs := sumCallSiteActual_le_bounds callSites (fun cs hcs => (hcsBnd cs hcs).2)
      omega
    exact ⟨totalInsns, nonCallInsns, callSites, hinc, ho, ht, hle, hcsBnd,
      fun hhalt => execRALinked_to_runDet_bridge hwf hcalIface hex hhalt⟩
  · intro totalInsns nonCallInsns callSites hinc
    have hex := execRALinkedInclusive_erase hinc
    exact ⟨hex, fun hhalt => execRALinked_to_runDet_bridge hwf hcalIface hex hhalt⟩

/-! ============================================================================
    SECTION 3: All 7 Built-in Callee Kinds — Instruction-Derived Observers &
               Uniform `builtinInclusiveInterface` Table
    ============================================================================ -/

/-- The exact 7 built-in formally proved leaf callee kinds (`crates/noble-ssa/src/nssa_call_ir.rs`). -/
inductive BuiltinCalleeKind where
  | fnv1aHashU8
  | bytesEqAvx512
  | rfc1071CksumU8
  | respIndexLfAvx512
  | k1BaseScalar
  | k1FastBitmask
  | k1Avx2Lut
  deriving DecidableEq, Repr

/-! ### Common span-membership & memory-locality helpers -/

private theorem spanAuthorized_byte_in_readable
    {base len : BitVec 64} {readable : List MemRange}
    (hauth : spanAuthorized base len readable) {i : Nat} (hi : i < len.toNat) :
    ∃ r ∈ readable, inRange (base + BitVec.ofNat 64 i) r := by
  have hb := hauth.2 i hi
  rcases NobleMemSem.inAnyRangeSpanB_exists hb with ⟨r, hr, hspan⟩
  refine ⟨r, hr, ?_⟩
  simp only [inRangeSpanB, inRange, inRangeB, Bool.and_eq_true, BitVec.ule, BitVec.ult,
    decide_eq_true_eq] at hspan ⊢
  rcases hspan with ⟨h1, h2⟩
  have hsub : (r.2 - 1#64).toNat = (2 ^ 64 - 1 + r.2.toNat) % 2 ^ 64 := BitVec.toNat_sub r.2 1#64
  have hlt := r.2.isLt
  have h1' : 1 ≤ r.2.toNat := h1
  omega

private theorem writeU64_congr_point {m1 m2 : Mem} (addr val a : BitVec 64)
    (heq : m1 a = m2 a) :
    writeU64 m1 addr val a = writeU64 m2 addr val a := by
  unfold writeU64 NobleMemSem.writeU8Bv NobleMemSem.writeU8
  simp only [heq]

private theorem writeOffsetsU64Aux_congr_point {m1 m2 : Mem} (base : BitVec 64) :
    ∀ (idx : Nat) (xs : List Nat) (a : BitVec 64),
      m1 a = m2 a →
      X86_64RespIndexSem.writeOffsetsU64Aux m1 base idx xs a =
      X86_64RespIndexSem.writeOffsetsU64Aux m2 base idx xs a := by
  intro idx xs
  induction xs generalizing m1 m2 idx with
  | nil => intro a h; exact h
  | cons x rest ih =>
    intro a h
    simp only [X86_64RespIndexSem.writeOffsetsU64Aux]
    exact ih (idx + 1) a (writeU64_congr_point _ _ a h)

/-! ### 3.1 Built-in 1: `fnv1a_hash_u8` -/

/-- Instruction-derived native-instruction counter for `X86_64Fnv1aSem.execFnv1aLoop`. -/
def execFnv1aLoopInsns : Nat → List X86_64Fnv1aSem.DecodedFnv1aInstr → Nat → BitVec 64 →
    MemState → Nat → Option Nat
  | 0, _, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, st, acc =>
      match X86_64Fnv1aSem.findFnv1aInstr prog pc with
      | none => none
      | some d =>
          match d.instr with
          | .ret =>
              if !st.rspDirty && st.stack.isEmpty && st.stackAlloc == 0 && !st.fault then
                some (acc + 1)
              else none
          | .jcc cc targetPc =>
              match evalCond cc st.flags with
              | none => none
              | some taken =>
                  execFnv1aLoopInsns fuel prog (if taken then targetPc else d.nextPc) retAddr st (acc + 1)
          | ins =>
              match X86_64Fnv1aSem.execFnv1aInstr st ins with
              | none => none
              | some st' => execFnv1aLoopInsns fuel prog d.nextPc retAddr st' (acc + 1)

def execFnv1aInsns (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  match X86_64Fnv1aSem.decodeFnv1aProgram bytes with
  | none => none
  | some prog =>
      execFnv1aLoopInsns fuel prog 0 init.retAddr
        (initMemStateFromAbi [] { init with readable := [(init.rdi, init.rsi)] }) 0

private theorem execFnv1aLoopInsns_of_exec :
    ∀ (fuel : Nat) (prog : List X86_64Fnv1aSem.DecodedFnv1aInstr) (pc : Nat)
      (retAddr : BitVec 64) (st : MemState) (acc : Nat) (post : MemAbiPostState),
      X86_64Fnv1aSem.execFnv1aLoop fuel prog pc retAddr st = some post →
      ∃ n, execFnv1aLoopInsns fuel prog pc retAddr st acc = some n ∧ acc + 1 ≤ n ∧ n ≤ acc + fuel := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro prog pc retAddr st acc post h
    simp only [X86_64Fnv1aSem.execFnv1aLoop] at h
    unfold execFnv1aLoopInsns
    cases hf : X86_64Fnv1aSem.findFnv1aInstr prog pc with
    | none => rw [hf] at h; cases h
    | some d =>
      rw [hf] at h; dsimp only at h ⊢
      cases hins : d.instr with
      | ret =>
        rw [hins] at h; dsimp only at h ⊢
        split at h
        · rename_i hc; simp only [hc, ↓reduceIte]; exact ⟨acc + 1, rfl, Nat.le_refl _, by omega⟩
        · cases h
      | jcc cc tgt =>
        rw [hins] at h; dsimp only at h ⊢
        cases hc : evalCond cc st.flags with
        | none => rw [hc] at h; cases h
        | some b =>
          rw [hc] at h
          obtain ⟨n, hn, h1, h2⟩ := ih prog (if b then tgt else d.nextPc) retAddr st (acc + 1) post h
          exact ⟨n, hn, by omega, by omega⟩
      | mov64RI _ _ | test64RR _ _ | xor32RR _ _ | xor64RR _ _ | loadZx8 _ _
      | imul64RR _ _ | inc64R _ | cmp64RR _ _ =>
        rw [hins] at h; dsimp only at h ⊢
        cases hs : X86_64Fnv1aSem.execFnv1aInstr st _ with
        | none => rw [hs] at h; cases h
        | some st' =>
          rw [hs] at h
          obtain ⟨n, hn, h1, h2⟩ := ih prog d.nextPc retAddr st' (acc + 1) post h
          exact ⟨n, hn, by omega, by omega⟩

private theorem execFnv1aLoopInsns_det :
    ∀ (f1 f2 : Nat) (prog : List X86_64Fnv1aSem.DecodedFnv1aInstr) (pc : Nat)
      (retAddr : BitVec 64) (st : MemState) (acc n1 n2 : Nat),
      execFnv1aLoopInsns f1 prog pc retAddr st acc = some n1 →
      execFnv1aLoopInsns f2 prog pc retAddr st acc = some n2 →
      n1 = n2 := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ _ _ _ h1 _; cases h1
  | succ f1 ih =>
    intro f2 prog pc retAddr st acc n1 n2 h1 h2
    cases f2 with
    | zero => cases h2
    | succ f2 =>
      simp only [execFnv1aLoopInsns] at h1 h2
      cases hf : X86_64Fnv1aSem.findFnv1aInstr prog pc with
      | none => rw [hf] at h1; cases h1
      | some d =>
        rw [hf] at h1 h2; dsimp only at h1 h2
        cases hins : d.instr with
        | ret =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          split at h1
          · rename_i hc; simp only [hc, ↓reduceIte, Option.some.injEq] at h1 h2; exact h1.symm.trans h2
          · cases h1
        | jcc cc tgt =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hc : evalCond cc st.flags with
          | none => rw [hc] at h1; cases h1
          | some b => rw [hc] at h1 h2; exact ih f2 prog _ retAddr st (acc + 1) n1 n2 h1 h2
        | mov64RI _ _ | test64RR _ _ | xor32RR _ _ | xor64RR _ _ | loadZx8 _ _
        | imul64RR _ _ | inc64R _ | cmp64RR _ _ =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hs : X86_64Fnv1aSem.execFnv1aInstr st _ with
          | none => rw [hs] at h1; cases h1
          | some st' => rw [hs] at h1 h2; exact ih f2 prog d.nextPc retAddr st' (acc + 1) n1 n2 h1 h2

def fnv1aInclusiveCallee (targetOff : Nat) (fnHash : String := fnv1aHashU8DefaultHash) : InclusiveCallee where
  callee := fnv1aRACallee targetOff fnHash
  inclusiveInsnsFn := execFnv1aInsns
  inclusiveBoundFn := (fnv1aHashU8Contract fnHash).calleeStepBound

theorem fnv1a_inclusive_interface (targetOff : Nat) (fnHash : String := fnv1aHashU8DefaultHash) :
    InclusiveCalleeInterface (fnv1aInclusiveCallee targetOff fnHash) := by
  have hdet : ∀ init writable f1 f2 n1 n2,
      execFnv1aInsns X86_64Fnv1aSem.fnv1aHashU8Bytes writable f1 init = some n1 →
      execFnv1aInsns X86_64Fnv1aSem.fnv1aHashU8Bytes writable f2 init = some n2 →
      n1 = n2 := by
    intro init writable f1 f2 n1 n2 h1 h2
    simp only [execFnv1aInsns] at h1 h2
    cases hd : X86_64Fnv1aSem.decodeFnv1aProgram X86_64Fnv1aSem.fnv1aHashU8Bytes with
    | none => rw [hd] at h1; cases h1
    | some prog => rw [hd] at h1 h2; exact execFnv1aLoopInsns_det f1 f2 prog 0 init.retAddr _ 0 n1 n2 h1 h2
  refine ⟨builtinCallee_fnv1a_satisfies_interface targetOff fnHash, ?_, hdet⟩
  intro init writable fuel post halign _ hpre hex
  obtain ⟨f0, _, post0, hf0, _, hex0, _⟩ := fnv1a_hash_u8_resource_sound fnHash init writable halign hpre
  simp only [fnv1aInclusiveCallee, fnv1aRACallee, execFnv1aCallee, X86_64Fnv1aSem.execFnv1aAbi] at hex hex0
  cases hd : X86_64Fnv1aSem.decodeFnv1aProgram X86_64Fnv1aSem.fnv1aHashU8Bytes with
  | none => rw [hd] at hex; cases hex
  | some prog =>
    rw [hd] at hex hex0
    obtain ⟨n1, hn1, hge1, _⟩ := execFnv1aLoopInsns_of_exec fuel prog 0 init.retAddr _ 0 post hex
    obtain ⟨n0, hn0, _, hle0⟩ := execFnv1aLoopInsns_of_exec f0 prog 0 init.retAddr _ 0 post0 hex0
    have heq : n1 = n0 := execFnv1aLoopInsns_det fuel f0 prog 0 init.retAddr _ 0 n1 n0 hn1 hn0
    refine ⟨n1, ?_, by unfold retInstructionCost; omega, ?_⟩
    · unfold fnv1aInclusiveCallee fnv1aRACallee execFnv1aInsns; dsimp only; rw [hd]; exact hn1
    · subst heq; exact Nat.le_trans (by omega) hf0

/-! ### 3.2 Built-in 2: `bytes_eq_avx512` -/

def bytesEqRACallee (targetOff : Nat) (fnHash : String := bytesEqAvx512DefaultHash) : RALinkedCallee where
  targetOff := targetOff
  contract := bytesEqAvx512Contract fnHash
  calleeBytes := X86_64MemEqSem.bytesEqAvx512Bytes
  execFn := execBytesEqCallee
  peakStackFn := execBytesEqPeakStack

def execMemEqLoopInsns : Nat → List X86_64MemEqSem.DecodedMemEqInstr → Nat → BitVec 64 →
    Avx2State → Nat → Option Nat
  | 0, _, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, st, acc =>
      match X86_64MemEqSem.findMemEqInstr prog pc with
      | none => none
      | some d =>
          match d.instr with
          | .ret => if st.fault then none else some (acc + 1)
          | .jcc cc targetPc =>
              match evalCond cc st.flags with
              | none => none
              | some taken =>
                  execMemEqLoopInsns fuel prog (if taken then targetPc else d.nextPc) retAddr st (acc + 1)
          | ins =>
              match X86_64MemEqSem.execMemEqInstr st ins with
              | none => none
              | some st' => execMemEqLoopInsns fuel prog d.nextPc retAddr st' (acc + 1)

def execBytesEqInsns (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  let init' : Avx2AbiInitState :=
    { base := { init with readable := [(init.rdi, init.rdx), (init.rsi, init.rdx)] },
      ymmInit := fun _ => 0#256, zmmHiInit := fun _ => 0#256, kInit := fun _ => 0#64 }
  match X86_64MemEqSem.decodeMemEqProgram bytes with
  | none => none
  | some prog =>
      execMemEqLoopInsns fuel prog 0 init.retAddr (initAvx2StateFromAbi writable init') 0

private theorem execMemEqLoopPeakStack_det :
    ∀ (f1 f2 : Nat) (prog : List X86_64MemEqSem.DecodedMemEqInstr) (pc : Nat)
      (retAddr rsp0 : BitVec 64) (st : Avx2State) (peak pk1 pk2 : Nat),
      execMemEqLoopPeakStack f1 prog pc retAddr rsp0 st peak = some pk1 →
      execMemEqLoopPeakStack f2 prog pc retAddr rsp0 st peak = some pk2 →
      pk1 = pk2 := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ _ _ _ _ h1 _; cases h1
  | succ f1 ih =>
    intro f2 prog pc retAddr rsp0 st peak pk1 pk2 h1 h2
    cases f2 with
    | zero => cases h2
    | succ f2 =>
      simp only [execMemEqLoopPeakStack] at h1 h2
      cases hf : X86_64MemEqSem.findMemEqInstr prog pc with
      | none => rw [hf] at h1; cases h1
      | some d =>
        rw [hf] at h1 h2; dsimp only at h1 h2
        cases hins : d.instr with
        | ret =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hfl : st.fault <;> rw [hfl] at h1 h2 <;> simp at h1 h2
          exact h1.symm.trans h2
        | jcc cc tgt =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hc : evalCond cc st.flags with
          | none => rw [hc] at h1; cases h1
          | some b => rw [hc] at h1 h2; exact ih f2 prog _ retAddr rsp0 st _ pk1 pk2 h1 h2
        | _ =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hs : X86_64MemEqSem.execMemEqInstr st _ with
          | none => rw [hs] at h1; cases h1
          | some st' => rw [hs] at h1 h2; exact ih f2 prog d.nextPc retAddr rsp0 st' _ pk1 pk2 h1 h2

private theorem execMemEqLoopInsns_of_exec :
    ∀ (fuel : Nat) (prog : List X86_64MemEqSem.DecodedMemEqInstr) (pc : Nat)
      (retAddr : BitVec 64) (st : Avx2State) (acc : Nat) (post : Avx2AbiPostState),
      X86_64MemEqSem.execMemEqLoop fuel prog pc retAddr st = some post →
      ∃ n, execMemEqLoopInsns fuel prog pc retAddr st acc = some n ∧ acc + 1 ≤ n ∧ n ≤ acc + fuel := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro prog pc retAddr st acc post h
    simp only [X86_64MemEqSem.execMemEqLoop] at h
    unfold execMemEqLoopInsns
    cases hf : X86_64MemEqSem.findMemEqInstr prog pc with
    | none => rw [hf] at h; cases h
    | some d =>
      rw [hf] at h; dsimp only at h ⊢
      cases hins : d.instr with
      | ret =>
        rw [hins] at h; dsimp only at h ⊢
        cases hfl : st.fault
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨acc + 1, rfl, Nat.le_refl _, by omega⟩
        · rw [hfl] at h; cases h
      | jcc cc tgt =>
        rw [hins] at h; dsimp only at h ⊢
        cases hc : evalCond cc st.flags with
        | none => rw [hc] at h; cases h
        | some b =>
          rw [hc] at h
          obtain ⟨n, hn, h1, h2⟩ := ih prog (if b then tgt else d.nextPc) retAddr st (acc + 1) post h
          exact ⟨n, hn, by omega, by omega⟩
      | _ =>
        rw [hins] at h; dsimp only at h ⊢
        cases hs : X86_64MemEqSem.execMemEqInstr st _ with
        | none => rw [hs] at h; cases h
        | some st' =>
          rw [hs] at h
          obtain ⟨n, hn, h1, h2⟩ := ih prog d.nextPc retAddr st' (acc + 1) post h
          exact ⟨n, hn, by omega, by omega⟩

private theorem execMemEqLoopInsns_det :
    ∀ (f1 f2 : Nat) (prog : List X86_64MemEqSem.DecodedMemEqInstr) (pc : Nat)
      (retAddr : BitVec 64) (st : Avx2State) (acc n1 n2 : Nat),
      execMemEqLoopInsns f1 prog pc retAddr st acc = some n1 →
      execMemEqLoopInsns f2 prog pc retAddr st acc = some n2 →
      n1 = n2 := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ _ _ _ h1 _; cases h1
  | succ f1 ih =>
    intro f2 prog pc retAddr st acc n1 n2 h1 h2
    cases f2 with
    | zero => cases h2
    | succ f2 =>
      simp only [execMemEqLoopInsns] at h1 h2
      cases hf : X86_64MemEqSem.findMemEqInstr prog pc with
      | none => rw [hf] at h1; cases h1
      | some d =>
        rw [hf] at h1 h2; dsimp only at h1 h2
        cases hins : d.instr with
        | ret =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hfl : st.fault <;> rw [hfl] at h1 h2 <;> simp at h1 h2
          exact h1.symm.trans h2
        | jcc cc tgt =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hc : evalCond cc st.flags with
          | none => rw [hc] at h1; cases h1
          | some b => rw [hc] at h1 h2; exact ih f2 prog _ retAddr st (acc + 1) n1 n2 h1 h2
        | _ =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hs : X86_64MemEqSem.execMemEqInstr st _ with
          | none => rw [hs] at h1; cases h1
          | some st' => rw [hs] at h1 h2; exact ih f2 prog d.nextPc retAddr st' (acc + 1) n1 n2 h1 h2

private theorem specBytesEqAux_congr {m1 m2 : Mem} {a b : BitVec 64} :
    ∀ (s len : Nat),
      (∀ i, s ≤ i → i < s + len →
        m1 (a + BitVec.ofNat 64 i) = m2 (a + BitVec.ofNat 64 i) ∧
        m1 (b + BitVec.ofNat 64 i) = m2 (b + BitVec.ofNat 64 i)) →
      X86_64MemEqSem.specBytesEqAux m1 a b s len = X86_64MemEqSem.specBytesEqAux m2 a b s len := by
  intro s len
  induction len generalizing s with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    have hs := h s (Nat.le_refl _) (by omega)
    have ht := ih (s + 1) (fun i h1 h2 => h i (by omega) (by omega))
    simp only [X86_64MemEqSem.specBytesEqAux, readU8Bv, hs.1, hs.2, ht]

theorem builtinCallee_bytesEq_satisfies_interface
    (targetOff : Nat) (fnHash : String := bytesEqAvx512DefaultHash) :
    CalleeInterfaceHolds (bytesEqRACallee targetOff fnHash) := by
  refine ⟨calleeResourceSound_to_unified (bytes_eq_avx512_resource_sound fnHash) ?_ ?_,
    bytesEq_frame_preserving fnHash, ?_⟩
  · intro init writable f1 f2 p1 p2 h1 h2
    simp only [bytesEqRACallee, execBytesEqCallee, X86_64CallLinkSem.execBytesEqCalleeWithVec,
      X86_64MemEqSem.execMemEqAbi] at h1 h2
    cases hd : X86_64MemEqSem.decodeMemEqProgram X86_64MemEqSem.bytesEqAvx512Bytes with
    | none => rw [hd] at h1; simp at h1
    | some prog =>
      rw [hd] at h1 h2; dsimp only at h1 h2
      cases hl1 : X86_64MemEqSem.execMemEqLoop f1 prog 0 init.retAddr _ with
      | none => rw [hl1] at h1; simp at h1
      | some q1 =>
        cases hl2 : X86_64MemEqSem.execMemEqLoop f2 prog 0 init.retAddr _ with
        | none => rw [hl2] at h2; simp at h2
        | some q2 =>
          have hq : q1 = q2 := by
            by_cases hle : f1 ≤ f2
            · have hm := X86_64MemEqSem.execMemEqLoop_fuel_mono hle hl1
              rw [hm] at hl2; exact Option.some.inj hl2
            · have hm := X86_64MemEqSem.execMemEqLoop_fuel_mono (by omega : f2 ≤ f1) hl2
              rw [hm] at hl1; exact (Option.some.inj hl1).symm
          rw [hl1, hq] at h1; rw [hl2] at h2
          exact (Option.some.inj h1).symm.trans (Option.some.inj h2)
  · intro init writable f1 f2 pk1 pk2 h1 h2
    simp only [bytesEqRACallee, execBytesEqPeakStack, X86_64CallLinkSem.execBytesEqPeakStackWithVec] at h1 h2
    cases hd : X86_64MemEqSem.decodeMemEqProgram X86_64MemEqSem.bytesEqAvx512Bytes with
    | none => rw [hd] at h1; cases h1
    | some prog => rw [hd] at h1 h2; exact execMemEqLoopPeakStack_det f1 f2 prog 0 init.retAddr init.rsp0 _ 0 pk1 pk2 h1 h2
  · intro a0 a1 a2 a3 m1 m2 readable writable hag hpre
    refine ⟨hpre, ?_, ?_⟩
    · simp only [bytesEqRACallee, bytesEqAvx512Contract, X86_64MemEqSem.specBytesEq]
      have hcongr : X86_64MemEqSem.specBytesEqAux m1 a0 a1 0 a2.toNat =
          X86_64MemEqSem.specBytesEqAux m2 a0 a1 0 a2.toNat := by
        apply specBytesEqAux_congr
        intro i _ hi
        have hilt : i < a2.toNat := by omega
        obtain ⟨ra, hra, hina⟩ := spanAuthorized_byte_in_readable hpre.2.1 hilt
        obtain ⟨rb, hrb, hinb⟩ := spanAuthorized_byte_in_readable hpre.2.2 hilt
        exact ⟨hag _ ⟨ra, List.mem_append.mpr (Or.inl hra), hina⟩,
               hag _ ⟨rb, List.mem_append.mpr (Or.inl hrb), hinb⟩⟩
      simp only [hcongr]
      rfl
    · intro a ⟨r, hr, hin⟩
      simp only [bytesEqRACallee, bytesEqAvx512Contract]
      exact hag a ⟨r, List.mem_append.mpr (Or.inr hr), hin⟩

def bytesEqInclusiveCallee (targetOff : Nat) (fnHash : String := bytesEqAvx512DefaultHash) : InclusiveCallee where
  callee := bytesEqRACallee targetOff fnHash
  inclusiveInsnsFn := execBytesEqInsns
  inclusiveBoundFn := (bytesEqAvx512Contract fnHash).calleeStepBound

theorem bytesEq_inclusive_interface (targetOff : Nat) (fnHash : String := bytesEqAvx512DefaultHash) :
    InclusiveCalleeInterface (bytesEqInclusiveCallee targetOff fnHash) := by
  have hdet : ∀ init writable f1 f2 n1 n2,
      execBytesEqInsns X86_64MemEqSem.bytesEqAvx512Bytes writable f1 init = some n1 →
      execBytesEqInsns X86_64MemEqSem.bytesEqAvx512Bytes writable f2 init = some n2 →
      n1 = n2 := by
    intro init writable f1 f2 n1 n2 h1 h2
    simp only [execBytesEqInsns] at h1 h2
    cases hd : X86_64MemEqSem.decodeMemEqProgram X86_64MemEqSem.bytesEqAvx512Bytes with
    | none => rw [hd] at h1; cases h1
    | some prog => rw [hd] at h1 h2; exact execMemEqLoopInsns_det f1 f2 prog 0 init.retAddr _ 0 n1 n2 h1 h2
  refine ⟨builtinCallee_bytesEq_satisfies_interface targetOff fnHash, ?_, hdet⟩
  intro init writable fuel post halign _ hpre hex
  obtain ⟨f0, _, post0, hf0, _, hex0, _⟩ := bytes_eq_avx512_resource_sound fnHash init writable halign hpre
  change execBytesEqCallee X86_64MemEqSem.bytesEqAvx512Bytes writable fuel init = some post at hex
  simp only [execBytesEqCallee, X86_64CallLinkSem.execBytesEqCalleeWithVec,
    X86_64MemEqSem.execMemEqAbi] at hex hex0
  cases hd : X86_64MemEqSem.decodeMemEqProgram X86_64MemEqSem.bytesEqAvx512Bytes with
  | none => rw [hd] at hex; simp at hex
  | some prog =>
    rw [hd] at hex hex0; dsimp only at hex hex0
    cases hl1 : X86_64MemEqSem.execMemEqLoop fuel prog 0 init.retAddr _ with
    | none => rw [hl1] at hex; simp at hex
    | some q1 =>
      cases hl0 : X86_64MemEqSem.execMemEqLoop f0 prog 0 init.retAddr _ with
      | none => rw [hl0] at hex0; simp at hex0
      | some q0 =>
        obtain ⟨n1, hn1, hge1, _⟩ := execMemEqLoopInsns_of_exec fuel prog 0 init.retAddr _ 0 q1 hl1
        obtain ⟨n0, hn0, _, hle0⟩ := execMemEqLoopInsns_of_exec f0 prog 0 init.retAddr _ 0 q0 hl0
        have heq : n1 = n0 := execMemEqLoopInsns_det fuel f0 prog 0 init.retAddr _ 0 n1 n0 hn1 hn0
        refine ⟨n1, ?_, by unfold retInstructionCost; omega, ?_⟩
        · unfold bytesEqInclusiveCallee bytesEqRACallee execBytesEqInsns; dsimp only; rw [hd]; exact hn1
        · subst heq; exact Nat.le_trans (by omega) hf0

/-! ### 3.3 Built-in 3: `rfc1071_cksum_u8` -/

def rfc1071RACallee (targetOff : Nat) (fnHash : String := rfc1071CksumU8DefaultHash) : RALinkedCallee where
  targetOff := targetOff
  contract := rfc1071CksumU8Contract fnHash
  calleeBytes := X86_64CksumSem.rfc1071CksumBytes
  execFn := execCksumCallee
  peakStackFn := execCksumPeakStack

def execCksumLoopInsns : Nat → List X86_64CksumSem.DecodedCksumInstr → Nat →
    X86_64CksumSem.CksumState → Nat → Option Nat
  | 0, _, _, _, _ => none
  | fuel + 1, prog, pc, st, acc =>
      if st.fault then none
      else
        match X86_64CksumSem.findCksumInstr pc prog with
        | none => none
        | some d =>
            match d.instr with
            | .ret => if st.rsp == st.rsp0 then some (acc + 1) else none
            | ins =>
                let (pc', st') := X86_64CksumSem.execCksumInstr d.nextPc st ins
                execCksumLoopInsns fuel prog pc' st' (acc + 1)

def execCksumInsns (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  match X86_64CksumSem.decodeCksumProgram bytes with
  | none => none
  | some prog =>
      execCksumLoopInsns fuel prog 0
        (X86_64CksumSem.initCksumState { init with readable := [(init.rdi, init.rsi)] }) 0

private theorem execCksumLoopPeakStack_det :
    ∀ (f1 f2 : Nat) (prog : List X86_64CksumSem.DecodedCksumInstr) (pc : Nat)
      (rsp0 : BitVec 64) (st : X86_64CksumSem.CksumState) (peak pk1 pk2 : Nat),
      execCksumLoopPeakStack f1 prog pc rsp0 st peak = some pk1 →
      execCksumLoopPeakStack f2 prog pc rsp0 st peak = some pk2 →
      pk1 = pk2 := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ _ _ _ h1 _; cases h1
  | succ f1 ih =>
    intro f2 prog pc rsp0 st peak pk1 pk2 h1 h2
    cases f2 with
    | zero => cases h2
    | succ f2 =>
      simp only [execCksumLoopPeakStack] at h1 h2
      cases hfl : st.fault
      · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h1 h2
        cases hf : X86_64CksumSem.findCksumInstr pc prog with
        | none => rw [hf] at h1; cases h1
        | some d =>
          rw [hf] at h1 h2; dsimp only at h1 h2
          cases hins : d.instr with
          | ret =>
            rw [hins] at h1 h2; dsimp only at h1 h2
            split at h1
            · rename_i hr; simp only [hr, ↓reduceIte, Option.some.injEq] at h1 h2; exact h1.symm.trans h2
            · cases h1
          | _ =>
            rw [hins] at h1 h2; dsimp only at h1 h2
            exact ih f2 prog _ rsp0 _ _ pk1 pk2 h1 h2
      · simp [hfl] at h1

private theorem execCksumLoopInsns_of_exec :
    ∀ (fuel : Nat) (prog : List X86_64CksumSem.DecodedCksumInstr) (pc : Nat)
      (st : X86_64CksumSem.CksumState) (acc : Nat) (post : MemAbiPostState),
      X86_64CksumSem.execCksumLoop fuel prog pc st = some post →
      ∃ n, execCksumLoopInsns fuel prog pc st acc = some n ∧ acc + 1 ≤ n ∧ n ≤ acc + fuel := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; cases h
  | succ f ih =>
    intro prog pc st acc post h
    simp only [X86_64CksumSem.execCksumLoop] at h
    unfold execCksumLoopInsns
    cases hfl : st.fault
    · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hf : X86_64CksumSem.findCksumInstr pc prog with
      | none => rw [hf] at h; cases h
      | some d =>
        rw [hf] at h; dsimp only at h ⊢
        cases hins : d.instr with
        | ret =>
          rw [hins] at h; dsimp only at h ⊢
          split at h
          · rename_i hr; simp only [hr, ↓reduceIte]; exact ⟨acc + 1, rfl, Nat.le_refl _, by omega⟩
          · cases h
        | _ =>
          rw [hins] at h; dsimp only at h ⊢
          obtain ⟨n, hn, h1, h2⟩ := ih prog _ _ (acc + 1) post h
          exact ⟨n, hn, by omega, by omega⟩
    · simp [hfl] at h

private theorem execCksumLoopInsns_det :
    ∀ (f1 f2 : Nat) (prog : List X86_64CksumSem.DecodedCksumInstr) (pc : Nat)
      (st : X86_64CksumSem.CksumState) (acc n1 n2 : Nat),
      execCksumLoopInsns f1 prog pc st acc = some n1 →
      execCksumLoopInsns f2 prog pc st acc = some n2 →
      n1 = n2 := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ _ _ h1 _; cases h1
  | succ f1 ih =>
    intro f2 prog pc st acc n1 n2 h1 h2
    cases f2 with
    | zero => cases h2
    | succ f2 =>
      simp only [execCksumLoopInsns] at h1 h2
      cases hfl : st.fault
      · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h1 h2
        cases hf : X86_64CksumSem.findCksumInstr pc prog with
        | none => rw [hf] at h1; cases h1
        | some d =>
          rw [hf] at h1 h2; dsimp only at h1 h2
          cases hins : d.instr with
          | ret =>
            rw [hins] at h1 h2; dsimp only at h1 h2
            split at h1
            · rename_i hr; simp only [hr, ↓reduceIte, Option.some.injEq] at h1 h2; exact h1.symm.trans h2
            · cases h1
          | _ =>
            rw [hins] at h1 h2; dsimp only at h1 h2
            exact ih f2 prog _ _ (acc + 1) n1 n2 h1 h2
      · simp [hfl] at h1

private theorem specRawSumBeFrom_congr {m1 m2 : Mem} {base : BitVec 64} :
    ∀ (s len : Nat),
      (∀ i, s ≤ i → i < s + len → m1 (base + BitVec.ofNat 64 i) = m2 (base + BitVec.ofNat 64 i)) →
      X86_64CksumSem.specRawSumBeFrom m1 base s len = X86_64CksumSem.specRawSumBeFrom m2 base s len := by
  intro s len
  induction len generalizing s with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    have hs := h s (Nat.le_refl _) (by omega)
    have ht := ih (s + 1) (fun i h1 h2 => h i (by omega) (by omega))
    simp only [X86_64CksumSem.specRawSumBeFrom, hs, ht]

theorem builtinCallee_rfc1071_satisfies_interface
    (targetOff : Nat) (fnHash : String := rfc1071CksumU8DefaultHash) :
    CalleeInterfaceHolds (rfc1071RACallee targetOff fnHash) := by
  refine ⟨calleeResourceSound_to_unified (rfc1071_cksum_u8_resource_sound fnHash) ?_ ?_,
    rfc1071_frame_preserving fnHash, ?_⟩
  · intro init writable f1 f2 p1 p2 h1 h2
    simp only [rfc1071RACallee, execCksumCallee, X86_64CksumSem.execCksumAbi] at h1 h2
    cases hd : X86_64CksumSem.decodeCksumProgram X86_64CksumSem.rfc1071CksumBytes with
    | none => rw [hd] at h1; cases h1
    | some prog =>
      rw [hd] at h1 h2; dsimp only at h1 h2
      by_cases hle : f1 ≤ f2
      · have hm := X86_64CksumSem.execCksumLoop_fuel_mono hle h1
        rw [hm] at h2; exact Option.some.inj h2
      · have hm := X86_64CksumSem.execCksumLoop_fuel_mono (by omega : f2 ≤ f1) h2
        rw [hm] at h1; exact (Option.some.inj h1).symm
  · intro init writable f1 f2 pk1 pk2 h1 h2
    simp only [rfc1071RACallee, execCksumPeakStack] at h1 h2
    cases hd : X86_64CksumSem.decodeCksumProgram X86_64CksumSem.rfc1071CksumBytes with
    | none => rw [hd] at h1; cases h1
    | some prog => rw [hd] at h1 h2; exact execCksumLoopPeakStack_det f1 f2 prog 0 init.rsp0 _ 0 pk1 pk2 h1 h2
  · intro a0 a1 a2 a3 m1 m2 readable writable hag hpre
    refine ⟨hpre, ?_, ?_⟩
    · simp only [rfc1071RACallee, rfc1071CksumU8Contract,
        X86_64CksumSem.specRfc1071CksumBv, X86_64CksumSem.specRfc1071Cksum, X86_64CksumSem.specRawSumBe]
      have hcongr : X86_64CksumSem.specRawSumBeFrom m1 a0 0 a1.toNat =
          X86_64CksumSem.specRawSumBeFrom m2 a0 0 a1.toNat := by
        apply specRawSumBeFrom_congr
        intro i _ hi
        have hilt : i < a1.toNat := by omega
        obtain ⟨r, hr, hin⟩ := spanAuthorized_byte_in_readable hpre.2.2 hilt
        exact hag _ ⟨r, List.mem_append.mpr (Or.inl hr), hin⟩
      rw [hcongr]
    · intro a ⟨r, hr, hin⟩
      simp only [rfc1071RACallee, rfc1071CksumU8Contract]
      exact hag a ⟨r, List.mem_append.mpr (Or.inr hr), hin⟩

def rfc1071InclusiveCallee (targetOff : Nat) (fnHash : String := rfc1071CksumU8DefaultHash) : InclusiveCallee where
  callee := rfc1071RACallee targetOff fnHash
  inclusiveInsnsFn := execCksumInsns
  inclusiveBoundFn := (rfc1071CksumU8Contract fnHash).calleeStepBound

set_option maxRecDepth 2048 in
theorem rfc1071_inclusive_interface (targetOff : Nat) (fnHash : String := rfc1071CksumU8DefaultHash) :
    InclusiveCalleeInterface (rfc1071InclusiveCallee targetOff fnHash) := by
  have hdet : ∀ init writable f1 f2 n1 n2,
      execCksumInsns X86_64CksumSem.rfc1071CksumBytes writable f1 init = some n1 →
      execCksumInsns X86_64CksumSem.rfc1071CksumBytes writable f2 init = some n2 →
      n1 = n2 := by
    intro init writable f1 f2 n1 n2 h1 h2
    simp only [execCksumInsns] at h1 h2
    cases hd : X86_64CksumSem.decodeCksumProgram X86_64CksumSem.rfc1071CksumBytes with
    | none => rw [hd] at h1; cases h1
    | some prog => rw [hd] at h1 h2; exact execCksumLoopInsns_det f1 f2 prog 0 _ 0 n1 n2 h1 h2
  refine ⟨builtinCallee_rfc1071_satisfies_interface targetOff fnHash, ?_, hdet⟩
  intro init writable fuel post halign _ hpre hex
  have hpre' : (rfc1071CksumU8Contract fnHash).precond init.rdi init.rsi init.rdx init.rcx
      init.mem0 init.readable writable := hpre
  obtain ⟨f0, _, post0, hf0, _, hex0, _⟩ := rfc1071_cksum_u8_resource_sound fnHash init writable halign hpre'
  change execCksumCallee X86_64CksumSem.rfc1071CksumBytes writable fuel init = some post at hex
  unfold execCksumCallee X86_64CksumSem.execCksumAbi at hex hex0
  cases hd : X86_64CksumSem.decodeCksumProgram X86_64CksumSem.rfc1071CksumBytes with
  | none => rw [hd] at hex; cases hex
  | some prog =>
    rw [hd] at hex hex0; dsimp only at hex hex0
    obtain ⟨n1, hn1, hge1, _⟩ := execCksumLoopInsns_of_exec fuel prog 0 _ 0 post hex
    obtain ⟨n0, hn0, _, hle0⟩ := execCksumLoopInsns_of_exec f0 prog 0 _ 0 post0 hex0
    have heq : n1 = n0 := execCksumLoopInsns_det fuel f0 prog 0 _ 0 n1 n0 hn1 hn0
    refine ⟨n1, ?_, by unfold retInstructionCost; omega, ?_⟩
    · unfold rfc1071InclusiveCallee rfc1071RACallee execCksumInsns; dsimp only; rw [hd]; exact hn1
    · subst heq; exact Nat.le_trans (by omega) hf0

/-! ### 3.4 Built-in 4: `resp_index_lf_avx512` -/

def respIndexRACallee (targetOff : Nat) (fnHash : String := respIndexLfAvx512DefaultHash) : RALinkedCallee where
  targetOff := targetOff
  contract := respIndexLfAvx512Contract fnHash
  calleeBytes := X86_64RespIndexSem.respIndexLfAvx512Bytes
  execFn := execRespIndexCallee
  peakStackFn := execRespIndexPeakStack

def execRespIndexLoopInsns : Nat → List X86_64RespIndexSem.DecodedRespIndexInstr → Nat → BitVec 64 →
    Avx2State → Nat → Option Nat
  | 0, _, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, st, acc =>
      match X86_64RespIndexSem.findRespIndexInstr prog pc with
      | none => none
      | some d =>
          match d.instr with
          | .ret => if st.fault then none else some (acc + 1)
          | .jcc cc targetPc =>
              match evalCond cc st.flags with
              | none => none
              | some taken =>
                  execRespIndexLoopInsns fuel prog (if taken then targetPc else d.nextPc) retAddr st (acc + 1)
          | ins =>
              match X86_64RespIndexSem.execRespIndexInstr st ins with
              | none => none
              | some st' => execRespIndexLoopInsns fuel prog d.nextPc retAddr st' (acc + 1)

def execRespIndexInsns (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  let init' : Avx2AbiInitState :=
    { base := { init with readable := [(init.rdi, init.rdx)] },
      ymmInit := fun _ => 0#256, zmmHiInit := fun _ => 0#256, kInit := fun _ => 0#64 }
  match X86_64RespIndexSem.decodeRespIndexProgram bytes with
  | none => none
  | some prog =>
      execRespIndexLoopInsns fuel prog 0 init.retAddr
        (initAvx2StateFromAbi [(init.rsi, init.rcx <<< 3#64)] init') 0

private theorem execRespIndexLoopPeakStack_det :
    ∀ (f1 f2 : Nat) (prog : List X86_64RespIndexSem.DecodedRespIndexInstr) (pc : Nat)
      (retAddr rsp0 : BitVec 64) (st : Avx2State) (peak pk1 pk2 : Nat),
      execRespIndexLoopPeakStack f1 prog pc retAddr rsp0 st peak = some pk1 →
      execRespIndexLoopPeakStack f2 prog pc retAddr rsp0 st peak = some pk2 →
      pk1 = pk2 := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ _ _ _ _ h1 _; cases h1
  | succ f1 ih =>
    intro f2 prog pc retAddr rsp0 st peak pk1 pk2 h1 h2
    cases f2 with
    | zero => cases h2
    | succ f2 =>
      simp only [execRespIndexLoopPeakStack] at h1 h2
      cases hf : X86_64RespIndexSem.findRespIndexInstr prog pc with
      | none => rw [hf] at h1; cases h1
      | some d =>
        rw [hf] at h1 h2; dsimp only at h1 h2
        cases hins : d.instr with
        | ret =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hfl : st.fault <;> rw [hfl] at h1 h2 <;> simp at h1 h2
          exact h1.symm.trans h2
        | jcc cc tgt =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hc : evalCond cc st.flags with
          | none => rw [hc] at h1; cases h1
          | some b => rw [hc] at h1 h2; exact ih f2 prog _ retAddr rsp0 st _ pk1 pk2 h1 h2
        | _ =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hs : X86_64RespIndexSem.execRespIndexInstr st _ with
          | none => rw [hs] at h1; cases h1
          | some st' => rw [hs] at h1 h2; exact ih f2 prog d.nextPc retAddr rsp0 st' _ pk1 pk2 h1 h2

private theorem execRespIndexLoopInsns_of_exec :
    ∀ (fuel : Nat) (prog : List X86_64RespIndexSem.DecodedRespIndexInstr) (pc : Nat)
      (retAddr : BitVec 64) (st : Avx2State) (acc : Nat) (post : Avx2AbiPostState),
      X86_64RespIndexSem.execRespIndexLoop fuel prog pc retAddr st = some post →
      ∃ n, execRespIndexLoopInsns fuel prog pc retAddr st acc = some n ∧ acc + 1 ≤ n ∧ n ≤ acc + fuel := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro prog pc retAddr st acc post h
    simp only [X86_64RespIndexSem.execRespIndexLoop] at h
    unfold execRespIndexLoopInsns
    cases hf : X86_64RespIndexSem.findRespIndexInstr prog pc with
    | none => rw [hf] at h; cases h
    | some d =>
      rw [hf] at h; dsimp only at h ⊢
      cases hins : d.instr with
      | ret =>
        rw [hins] at h; dsimp only at h ⊢
        cases hfl : st.fault
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨acc + 1, rfl, Nat.le_refl _, by omega⟩
        · rw [hfl] at h; cases h
      | jcc cc tgt =>
        rw [hins] at h; dsimp only at h ⊢
        cases hc : evalCond cc st.flags with
        | none => rw [hc] at h; cases h
        | some b =>
          rw [hc] at h
          obtain ⟨n, hn, h1, h2⟩ := ih prog (if b then tgt else d.nextPc) retAddr st (acc + 1) post h
          exact ⟨n, hn, by omega, by omega⟩
      | _ =>
        rw [hins] at h; dsimp only at h ⊢
        cases hs : X86_64RespIndexSem.execRespIndexInstr st _ with
        | none => rw [hs] at h; cases h
        | some st' =>
          rw [hs] at h
          obtain ⟨n, hn, h1, h2⟩ := ih prog d.nextPc retAddr st' (acc + 1) post h
          exact ⟨n, hn, by omega, by omega⟩

private theorem execRespIndexLoopInsns_det :
    ∀ (f1 f2 : Nat) (prog : List X86_64RespIndexSem.DecodedRespIndexInstr) (pc : Nat)
      (retAddr : BitVec 64) (st : Avx2State) (acc n1 n2 : Nat),
      execRespIndexLoopInsns f1 prog pc retAddr st acc = some n1 →
      execRespIndexLoopInsns f2 prog pc retAddr st acc = some n2 →
      n1 = n2 := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ _ _ _ h1 _; cases h1
  | succ f1 ih =>
    intro f2 prog pc retAddr st acc n1 n2 h1 h2
    cases f2 with
    | zero => cases h2
    | succ f2 =>
      simp only [execRespIndexLoopInsns] at h1 h2
      cases hf : X86_64RespIndexSem.findRespIndexInstr prog pc with
      | none => rw [hf] at h1; cases h1
      | some d =>
        rw [hf] at h1 h2; dsimp only at h1 h2
        cases hins : d.instr with
        | ret =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hfl : st.fault <;> rw [hfl] at h1 h2 <;> simp at h1 h2
          exact h1.symm.trans h2
        | jcc cc tgt =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hc : evalCond cc st.flags with
          | none => rw [hc] at h1; cases h1
          | some b => rw [hc] at h1 h2; exact ih f2 prog _ retAddr st (acc + 1) n1 n2 h1 h2
        | _ =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hs : X86_64RespIndexSem.execRespIndexInstr st _ with
          | none => rw [hs] at h1; cases h1
          | some st' => rw [hs] at h1 h2; exact ih f2 prog d.nextPc retAddr st' (acc + 1) n1 n2 h1 h2

theorem respIndex_frame_preserving (fnHash : String := respIndexLfAvx512DefaultHash) :
    CalleeFramePreserving (respIndexLfAvx512Contract fnHash) := by
  intro rdi rsi rdx rcx mem _ writable hpre a hout
  rcases hpre with ⟨_, hrcx, _, _, _, hmemW⟩
  dsimp only [respIndexLfAvx512Contract, X86_64RespIndexSem.specRespIndexMem]
  let xs := (X86_64RespIndexSem.specIndexByte mem rdi rdx.toNat 0x0A#8).take rcx.toNat
  have hxsLen : xs.length ≤ rcx.toNat := List.length_take_le rcx.toNat _
  have hbound : 8 * xs.length < 2 ^ 64 := by omega
  have hfr := X86_64RespIndexSem.writeOffsetsU64Aux_frame_preserved mem rsi xs hbound a
  apply hfr
  intro r hr hin
  rcases List.mem_singleton.mp hr with rfl
  have hnotW := hout (rsi, rcx <<< 3#64) hmemW
  apply hnotW
  simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq] at hin ⊢
  have hshl : (rcx <<< 3#64).toNat = 8 * rcx.toNat := by
    have h3 : rcx <<< 3#64 = rcx <<< (3 : Nat) := rfl
    rw [h3, BitVec.toNat_shiftLeft]
    omega
  have hof : (BitVec.ofNat 64 (8 * xs.length)).toNat = 8 * xs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
  rw [hshl]
  rw [hof] at hin
  omega

private theorem execRespIndexCallee_det (bytes : List UInt8) :
    ∀ init writable f1 f2 p1 p2,
      execRespIndexCallee bytes writable f1 init = some p1 →
      execRespIndexCallee bytes writable f2 init = some p2 → p1 = p2 := by
  intro init writable f1 f2 p1 p2 h1 h2
  simp only [execRespIndexCallee, X86_64CallLinkSem.execRespIndexCalleeWithVec,
    X86_64RespIndexSem.execRespIndexAbi] at h1 h2
  cases hd : X86_64RespIndexSem.decodeRespIndexProgram bytes with
  | none => rw [hd] at h1; simp at h1
  | some prog =>
    rw [hd] at h1 h2; dsimp only at h1 h2
    cases hl1 : X86_64RespIndexSem.execRespIndexLoop f1 prog 0 init.retAddr _ with
    | none => rw [hl1] at h1; simp at h1
    | some q1 =>
      cases hl2 : X86_64RespIndexSem.execRespIndexLoop f2 prog 0 init.retAddr _ with
      | none => rw [hl2] at h2; simp at h2
      | some q2 =>
        have hq : q1 = q2 := by
          by_cases hle : f1 ≤ f2
          · have hm := X86_64RespIndexSem.execRespIndexLoop_fuel_mono hle hl1
            rw [hm] at hl2; exact Option.some.inj hl2
          · have hm := X86_64RespIndexSem.execRespIndexLoop_fuel_mono (by omega : f2 ≤ f1) hl2
            rw [hm] at hl1; exact (Option.some.inj hl1).symm
        rw [hl1, hq] at h1; rw [hl2] at h2
        exact (Option.some.inj h1).symm.trans (Option.some.inj h2)

private theorem execRespIndexPeakStack_det (bytes : List UInt8) :
    ∀ init writable f1 f2 pk1 pk2,
      execRespIndexPeakStack bytes writable f1 init = some pk1 →
      execRespIndexPeakStack bytes writable f2 init = some pk2 → pk1 = pk2 := by
  intro init writable f1 f2 pk1 pk2 h1 h2
  simp only [execRespIndexPeakStack, X86_64CallLinkSem.execRespIndexPeakStackWithVec] at h1 h2
  cases hd : X86_64RespIndexSem.decodeRespIndexProgram bytes with
  | none => rw [hd] at h1; cases h1
  | some prog => rw [hd] at h1 h2; exact execRespIndexLoopPeakStack_det f1 f2 prog 0 init.retAddr init.rsp0 _ 0 pk1 pk2 h1 h2

private theorem execRespIndexInsns_det (bytes : List UInt8) :
    ∀ init writable f1 f2 n1 n2,
      execRespIndexInsns bytes writable f1 init = some n1 →
      execRespIndexInsns bytes writable f2 init = some n2 → n1 = n2 := by
  intro init writable f1 f2 n1 n2 h1 h2
  simp only [execRespIndexInsns] at h1 h2
  cases hd : X86_64RespIndexSem.decodeRespIndexProgram bytes with
  | none => rw [hd] at h1; cases h1
  | some prog => rw [hd] at h1 h2; exact execRespIndexLoopInsns_det f1 f2 prog 0 init.retAddr _ 0 n1 n2 h1 h2

private theorem execRespIndexInsns_of_exec_pair (bytes : List UInt8)
    (init : MemAbiInitState) (writable : List MemRange)
    (fuel f0 bound : Nat) (post post0 : MemAbiPostState)
    (hf0 : f0 ≤ bound)
    (hex : execRespIndexCallee bytes writable fuel init = some post)
    (hex0 : execRespIndexCallee bytes writable f0 init = some post0) :
    ∃ n, execRespIndexInsns bytes writable fuel init = some n ∧ retInstructionCost ≤ n ∧ n ≤ bound := by
  simp only [execRespIndexCallee, X86_64CallLinkSem.execRespIndexCalleeWithVec,
    X86_64RespIndexSem.execRespIndexAbi] at hex hex0
  cases hd : X86_64RespIndexSem.decodeRespIndexProgram bytes with
  | none => rw [hd] at hex; simp at hex
  | some prog =>
    rw [hd] at hex hex0; dsimp only at hex hex0
    cases hl1 : X86_64RespIndexSem.execRespIndexLoop fuel prog 0 init.retAddr _ with
    | none => rw [hl1] at hex; simp at hex
    | some q1 =>
      cases hl0 : X86_64RespIndexSem.execRespIndexLoop f0 prog 0 init.retAddr _ with
      | none => rw [hl0] at hex0; simp at hex0
      | some q0 =>
        obtain ⟨n1, hn1, hge1, _⟩ := execRespIndexLoopInsns_of_exec fuel prog 0 init.retAddr _ 0 q1 hl1
        obtain ⟨n0, hn0, _, hle0⟩ := execRespIndexLoopInsns_of_exec f0 prog 0 init.retAddr _ 0 q0 hl0
        have heq : n1 = n0 := execRespIndexLoopInsns_det fuel f0 prog 0 init.retAddr _ 0 n1 n0 hn1 hn0
        refine ⟨n1, ?_, by unfold retInstructionCost; omega, ?_⟩
        · unfold execRespIndexInsns; rw [hd]; exact hn1
        · subst heq; exact Nat.le_trans (by omega) hf0

theorem builtinCallee_respIndex_satisfies_interface
    (targetOff : Nat) (fnHash : String := respIndexLfAvx512DefaultHash) :
    CalleeInterfaceHolds (respIndexRACallee targetOff fnHash) := by
  refine ⟨?_, respIndex_frame_preserving fnHash, ?_⟩
  · unfold respIndexRACallee; dsimp only
    exact calleeResourceSound_to_unified (resp_index_lf_avx512_resource_sound fnHash)
      (execRespIndexCallee_det X86_64RespIndexSem.respIndexLfAvx512Bytes)
      (execRespIndexPeakStack_det X86_64RespIndexSem.respIndexLfAvx512Bytes)
  · intro a0 a1 a2 a3 m1 m2 readable writable hag hpre
    have hidx : X86_64RespIndexSem.specIndexByte m1 a0 a2.toNat 0x0A#8 =
        X86_64RespIndexSem.specIndexByte m2 a0 a2.toNat 0x0A#8 := by
      unfold X86_64RespIndexSem.specIndexByte
      apply X86_64RespIndexSem.specIndexByteAux_congr
      intro i _ hi
      have hilt : i < a2.toNat := by omega
      obtain ⟨r, hr, hin⟩ := spanAuthorized_byte_in_readable hpre.2.2.1 hilt
      exact hag _ ⟨r, List.mem_append.mpr (Or.inl hr), hin⟩
    refine ⟨hpre, ?_, ?_⟩
    · simp only [respIndexRACallee, respIndexLfAvx512Contract, hidx]
    · intro a ⟨r, hr, hin⟩
      simp only [respIndexRACallee, respIndexLfAvx512Contract, X86_64RespIndexSem.specRespIndexMem, hidx]
      exact writeOffsetsU64Aux_congr_point a1 0 _ a (hag a ⟨r, List.mem_append.mpr (Or.inr hr), hin⟩)

def respIndexInclusiveCallee (targetOff : Nat) (fnHash : String := respIndexLfAvx512DefaultHash) : InclusiveCallee where
  callee := respIndexRACallee targetOff fnHash
  inclusiveInsnsFn := execRespIndexInsns
  inclusiveBoundFn := (respIndexLfAvx512Contract fnHash).calleeStepBound

theorem respIndex_inclusive_interface (targetOff : Nat) (fnHash : String := respIndexLfAvx512DefaultHash) :
    InclusiveCalleeInterface (respIndexInclusiveCallee targetOff fnHash) := by
  refine ⟨builtinCallee_respIndex_satisfies_interface targetOff fnHash, ?_, ?_⟩
  · intro init writable fuel post halign _ hpre hex
    unfold respIndexInclusiveCallee respIndexRACallee at hex ⊢; dsimp only at hex ⊢
    have hpre' : (respIndexLfAvx512Contract fnHash).precond init.rdi init.rsi init.rdx init.rcx
        init.mem0 init.readable writable := hpre
    obtain ⟨f0, _, post0, hf0, _, hex0, _⟩ := resp_index_lf_avx512_resource_sound fnHash init writable halign hpre'
    exact execRespIndexInsns_of_exec_pair X86_64RespIndexSem.respIndexLfAvx512Bytes
      init writable fuel f0 _ post post0 hf0 hex hex0
  · unfold respIndexInclusiveCallee respIndexRACallee; dsimp only
    exact execRespIndexInsns_det X86_64RespIndexSem.respIndexLfAvx512Bytes

/-! ### 3.5 Built-ins 5 & 6: `k1_base_scalar` & `k1_fast_bitmask` (`X86_64MemSem.execMemLoop`) -/

def execMemLoopInsns : Nat → List X86_64MemSem.DecodedMemInstr → Nat → BitVec 64 →
    MemState → Nat → Option Nat
  | 0, _, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, st, acc =>
      match findInstr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret =>
              match st.rspDirty, st.stack, st.stackAlloc with
              | false, [], 0 => cond st.fault none (some (acc + 1))
              | _, _, _ => none
          | .jmp target => execMemLoopInsns fuel prog target retAddr st (acc + 1)
          | .jcc cc target =>
              match evalCond cc st.flags with
              | none => none
              | some b =>
                  cond b
                    (execMemLoopInsns fuel prog target retAddr st (acc + 1))
                    (execMemLoopInsns fuel prog di.nextPc retAddr st (acc + 1))
          | other =>
              match X86_64MemSem.execMemInstr st other with
              | none => none
              | some st' => execMemLoopInsns fuel prog di.nextPc retAddr st' (acc + 1)

def execK1MemInsns (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  match decodeProgram bytes with
  | none => none
  | some prog =>
      execMemLoopInsns fuel prog 0 init.retAddr
        (initMemStateFromAbi [(init.rsi, 8#64)] { init with readable := [(init.rdi, init.rdx)] }) 0

private theorem execMemLoop_det :
    ∀ (f1 f2 : Nat) (prog : List X86_64MemSem.DecodedMemInstr) (pc : Nat)
      (retAddr : BitVec 64) (st : MemState) (p1 p2 : MemAbiPostState),
      execMemLoop f1 prog pc retAddr st = some p1 →
      execMemLoop f2 prog pc retAddr st = some p2 →
      p1 = p2 := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ _ _ h1 _; cases h1
  | succ f1 ih =>
    intro f2 prog pc retAddr st p1 p2 h1 h2
    cases f2 with
    | zero => cases h2
    | succ f2 =>
      simp only [execMemLoop] at h1 h2
      cases hf : findInstr prog pc with
      | none => rw [hf] at h1; cases h1
      | some di =>
        rw [hf] at h1 h2; dsimp only at h1 h2
        cases hins : di.instr with
        | ret =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hrd : st.rspDirty <;> cases hstk : st.stack <;> cases ha : st.stackAlloc <;>
            rw [hrd, hstk, ha] at h1 h2
          · cases hflt : st.fault <;> rw [hflt] at h1 h2 <;> simp at h1 h2
            exact h1.symm.trans h2
          all_goals cases h1
        | jmp tgt =>
          rw [hins] at h1 h2; exact ih f2 prog tgt retAddr st p1 p2 h1 h2
        | jcc cc tgt =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hc : evalCond cc st.flags with
          | none => rw [hc] at h1; cases h1
          | some b =>
            rw [hc] at h1 h2
            cases b <;> exact ih f2 prog _ retAddr st p1 p2 h1 h2
        | _ =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hs : X86_64MemSem.execMemInstr st _ with
          | none => rw [hs] at h1; cases h1
          | some st' => rw [hs] at h1 h2; exact ih f2 prog di.nextPc retAddr st' p1 p2 h1 h2

private theorem execMemLoopPeakStack_det :
    ∀ (f1 f2 : Nat) (prog : List X86_64MemSem.DecodedMemInstr) (pc : Nat)
      (retAddr rsp0 : BitVec 64) (st : MemState) (peak pk1 pk2 : Nat),
      execMemLoopPeakStack f1 prog pc retAddr rsp0 st peak = some pk1 →
      execMemLoopPeakStack f2 prog pc retAddr rsp0 st peak = some pk2 →
      pk1 = pk2 := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ _ _ _ _ h1 _; cases h1
  | succ f1 ih =>
    intro f2 prog pc retAddr rsp0 st peak pk1 pk2 h1 h2
    cases f2 with
    | zero => cases h2
    | succ f2 =>
      simp only [execMemLoopPeakStack] at h1 h2
      cases hf : findInstr prog pc with
      | none => rw [hf] at h1; cases h1
      | some di =>
        rw [hf] at h1 h2; dsimp only at h1 h2
        cases hins : di.instr with
        | ret =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hrd : st.rspDirty <;> cases hstk : st.stack <;> cases ha : st.stackAlloc <;>
            rw [hrd, hstk, ha] at h1 h2
          · cases hflt : st.fault <;> rw [hflt] at h1 h2 <;> simp at h1 h2
            exact h1.symm.trans h2
          all_goals cases h1
        | jmp tgt =>
          rw [hins] at h1 h2; exact ih f2 prog tgt retAddr rsp0 st _ pk1 pk2 h1 h2
        | jcc cc tgt =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hc : evalCond cc st.flags with
          | none => rw [hc] at h1; cases h1
          | some b =>
            rw [hc] at h1 h2
            cases b <;> exact ih f2 prog _ retAddr rsp0 st _ pk1 pk2 h1 h2
        | _ =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hs : X86_64MemSem.execMemInstr st _ with
          | none => rw [hs] at h1; cases h1
          | some st' => rw [hs] at h1 h2; exact ih f2 prog di.nextPc retAddr rsp0 st' _ pk1 pk2 h1 h2

private theorem execMemLoopInsns_of_exec :
    ∀ (fuel : Nat) (prog : List X86_64MemSem.DecodedMemInstr) (pc : Nat)
      (retAddr : BitVec 64) (st : MemState) (acc : Nat) (post : MemAbiPostState),
      execMemLoop fuel prog pc retAddr st = some post →
      ∃ n, execMemLoopInsns fuel prog pc retAddr st acc = some n ∧ acc + 1 ≤ n ∧ n ≤ acc + fuel := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro prog pc retAddr st acc post h
    simp only [execMemLoop] at h
    unfold execMemLoopInsns
    cases hf : findInstr prog pc with
    | none => rw [hf] at h; cases h
    | some di =>
      rw [hf] at h; dsimp only at h ⊢
      cases hins : di.instr with
      | ret =>
        rw [hins] at h; dsimp only at h ⊢
        cases hrd : st.rspDirty <;> cases hstk : st.stack <;> cases ha : st.stackAlloc <;>
          rw [hrd, hstk, ha] at h
        · cases hflt : st.fault
          · exact ⟨acc + 1, rfl, Nat.le_refl _, by omega⟩
          · rw [hflt] at h; cases h
        all_goals cases h
      | jmp tgt =>
        rw [hins] at h
        obtain ⟨n, hn, h1, h2⟩ := ih prog tgt retAddr st (acc + 1) post h
        exact ⟨n, hn, by omega, by omega⟩
      | jcc cc tgt =>
        rw [hins] at h; dsimp only at h ⊢
        cases hc : evalCond cc st.flags with
        | none => rw [hc] at h; cases h
        | some b =>
          rw [hc] at h
          cases b with
          | true =>
            obtain ⟨n, hn, h1, h2⟩ := ih prog tgt retAddr st (acc + 1) post h
            exact ⟨n, hn, by omega, by omega⟩
          | false =>
            obtain ⟨n, hn, h1, h2⟩ := ih prog di.nextPc retAddr st (acc + 1) post h
            exact ⟨n, hn, by omega, by omega⟩
      | _ =>
        rw [hins] at h; dsimp only at h ⊢
        cases hs : X86_64MemSem.execMemInstr st _ with
        | none => rw [hs] at h; cases h
        | some st' =>
          rw [hs] at h
          obtain ⟨n, hn, h1, h2⟩ := ih prog di.nextPc retAddr st' (acc + 1) post h
          exact ⟨n, hn, by omega, by omega⟩

private theorem execMemLoopInsns_det :
    ∀ (f1 f2 : Nat) (prog : List X86_64MemSem.DecodedMemInstr) (pc : Nat)
      (retAddr : BitVec 64) (st : MemState) (acc n1 n2 : Nat),
      execMemLoopInsns f1 prog pc retAddr st acc = some n1 →
      execMemLoopInsns f2 prog pc retAddr st acc = some n2 →
      n1 = n2 := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ _ _ _ h1 _; cases h1
  | succ f1 ih =>
    intro f2 prog pc retAddr st acc n1 n2 h1 h2
    cases f2 with
    | zero => cases h2
    | succ f2 =>
      simp only [execMemLoopInsns] at h1 h2
      cases hf : findInstr prog pc with
      | none => rw [hf] at h1; cases h1
      | some di =>
        rw [hf] at h1 h2; dsimp only at h1 h2
        cases hins : di.instr with
        | ret =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hrd : st.rspDirty <;> cases hstk : st.stack <;> cases ha : st.stackAlloc <;>
            rw [hrd, hstk, ha] at h1 h2
          · cases hflt : st.fault <;> rw [hflt] at h1 h2 <;> simp at h1 h2
            exact h1.symm.trans h2
          all_goals cases h1
        | jmp tgt =>
          rw [hins] at h1 h2; exact ih f2 prog tgt retAddr st (acc + 1) n1 n2 h1 h2
        | jcc cc tgt =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hc : evalCond cc st.flags with
          | none => rw [hc] at h1; cases h1
          | some b =>
            rw [hc] at h1 h2
            cases b <;> exact ih f2 prog _ retAddr st (acc + 1) n1 n2 h1 h2
        | _ =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hs : X86_64MemSem.execMemInstr st _ with
          | none => rw [hs] at h1; cases h1
          | some st' => rw [hs] at h1 h2; exact ih f2 prog di.nextPc retAddr st' (acc + 1) n1 n2 h1 h2

private theorem countPredRange_congr {pred : BitVec 8 → Bool} {m1 m2 : Mem} {base : BitVec 64} {s : Nat} :
    ∀ (k : Nat),
      (∀ i < k, m1 (base + BitVec.ofNat 64 (s + i)) = m2 (base + BitVec.ofNat 64 (s + i))) →
      countPredRange pred m1 base s k = countPredRange pred m2 base s k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    simp only [countPredRange, readU8Bv]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (Nat.lt_succ_self k)
    simp only [h1, h2]
    rfl

private theorem byteClassScanner_mem_local (contractHash : String) :
    CalleeMemLocal (byteClassScannerContract contractHash) := by
  intro a0 a1 a2 a3 m1 m2 readable writable hag hpre
  have hcnt : countRespRange m1 a0 0 a2.toNat = countRespRange m2 a0 0 a2.toNat := by
    unfold countRespRange
    apply countPredRange_congr
    intro i hi
    obtain ⟨r, hr, hin⟩ := spanAuthorized_byte_in_readable hpre.2.1 hi
    simpa [Nat.zero_add] using hag _ ⟨r, List.mem_append.mpr (Or.inl hr), hin⟩
  refine ⟨hpre, hcnt, ?_⟩
  intro a ⟨r, hr, hin⟩
  simp only [byteClassScannerContract, hcnt]
  exact writeU64_congr_point a1 _ a (hag a ⟨r, List.mem_append.mpr (Or.inr hr), hin⟩)

private theorem k1Mem_inclusive_interface_of_sound
    (targetOff : Nat) (bytes : List UInt8) (contractHash : String)
    (hres : CalleeResourceSound execK1MemCallee execK1MemPeakStack bytes (byteClassScannerContract contractHash)) :
    InclusiveCalleeInterface
      { callee := { targetOff := targetOff, contract := byteClassScannerContract contractHash,
                    calleeBytes := bytes, execFn := execK1MemCallee, peakStackFn := execK1MemPeakStack },
        inclusiveInsnsFn := execK1MemInsns,
        inclusiveBoundFn := (byteClassScannerContract contractHash).calleeStepBound } := by
  have hdetExec : ∀ init writable f1 f2 p1 p2,
      execK1MemCallee bytes writable f1 init = some p1 →
      execK1MemCallee bytes writable f2 init = some p2 → p1 = p2 := by
    intro init writable f1 f2 p1 p2 h1 h2
    simp only [execK1MemCallee, execX86MemAbi] at h1 h2
    cases hd : decodeProgram bytes with
    | none => rw [hd] at h1; cases h1
    | some prog => rw [hd] at h1 h2; exact execMemLoop_det f1 f2 prog 0 init.retAddr _ p1 p2 h1 h2
  have hdetPeak : ∀ init writable f1 f2 pk1 pk2,
      execK1MemPeakStack bytes writable f1 init = some pk1 →
      execK1MemPeakStack bytes writable f2 init = some pk2 → pk1 = pk2 := by
    intro init writable f1 f2 pk1 pk2 h1 h2
    simp only [execK1MemPeakStack] at h1 h2
    cases hd : decodeProgram bytes with
    | none => rw [hd] at h1; cases h1
    | some prog => rw [hd] at h1 h2; exact execMemLoopPeakStack_det f1 f2 prog 0 init.retAddr init.rsp0 _ 0 pk1 pk2 h1 h2
  have hdetInsns : ∀ init writable f1 f2 n1 n2,
      execK1MemInsns bytes writable f1 init = some n1 →
      execK1MemInsns bytes writable f2 init = some n2 → n1 = n2 := by
    intro init writable f1 f2 n1 n2 h1 h2
    simp only [execK1MemInsns] at h1 h2
    cases hd : decodeProgram bytes with
    | none => rw [hd] at h1; cases h1
    | some prog => rw [hd] at h1 h2; exact execMemLoopInsns_det f1 f2 prog 0 init.retAddr _ 0 n1 n2 h1 h2
  refine ⟨⟨calleeResourceSound_to_unified hres hdetExec hdetPeak,
    byteClassScanner_frame_preserving contractHash, byteClassScanner_mem_local contractHash⟩, ?_, hdetInsns⟩
  intro init writable fuel post halign _ hpre hex
  obtain ⟨f0, _, post0, hf0, _, hex0, _⟩ := hres init writable halign hpre
  simp only [execK1MemCallee, execX86MemAbi] at hex hex0
  cases hd : decodeProgram bytes with
  | none => rw [hd] at hex; cases hex
  | some prog =>
    rw [hd] at hex hex0
    obtain ⟨n1, hn1, hge1, _⟩ := execMemLoopInsns_of_exec fuel prog 0 init.retAddr _ 0 post hex
    obtain ⟨n0, hn0, _, hle0⟩ := execMemLoopInsns_of_exec f0 prog 0 init.retAddr _ 0 post0 hex0
    have heq : n1 = n0 := execMemLoopInsns_det fuel f0 prog 0 init.retAddr _ 0 n1 n0 hn1 hn0
    refine ⟨n1, ?_, by unfold retInstructionCost; omega, ?_⟩
    · unfold execK1MemInsns; dsimp only; rw [hd]; exact hn1
    · subst heq; exact Nat.le_trans (by omega) hf0

def k1BaseInclusiveCallee (targetOff : Nat) (contractHash : String := byteClassScannerContractHash) : InclusiveCallee where
  callee := { targetOff := targetOff, contract := byteClassScannerContract contractHash,
              calleeBytes := X86_64LoopInv.k1BaseBytes, execFn := execK1MemCallee, peakStackFn := execK1MemPeakStack }
  inclusiveInsnsFn := execK1MemInsns
  inclusiveBoundFn := (byteClassScannerContract contractHash).calleeStepBound

theorem k1Base_inclusive_interface (targetOff : Nat) (contractHash : String := byteClassScannerContractHash) :
    InclusiveCalleeInterface (k1BaseInclusiveCallee targetOff contractHash) :=
  k1Mem_inclusive_interface_of_sound targetOff X86_64LoopInv.k1BaseBytes contractHash
    (k1_base_resource_sound contractHash)

def k1FastInclusiveCallee (targetOff : Nat) (contractHash : String := byteClassScannerContractHash) : InclusiveCallee where
  callee := { targetOff := targetOff, contract := byteClassScannerContract contractHash,
              calleeBytes := X86_64LoopInv.k1FastBytes, execFn := execK1MemCallee, peakStackFn := execK1MemPeakStack }
  inclusiveInsnsFn := execK1MemInsns
  inclusiveBoundFn := (byteClassScannerContract contractHash).calleeStepBound

theorem k1Fast_inclusive_interface (targetOff : Nat) (contractHash : String := byteClassScannerContractHash) :
    InclusiveCalleeInterface (k1FastInclusiveCallee targetOff contractHash) :=
  k1Mem_inclusive_interface_of_sound targetOff X86_64LoopInv.k1FastBytes contractHash
    (k1_fast_resource_sound contractHash)

/-! ### 3.6 Built-in 7: `k1_avx2_lut` (`X86_64Avx2Sem.execAvx2Loop`) -/

def execAvx2LoopInsns : Nat → List X86_64Avx2Sem.DecodedAvx2Instr → Nat → BitVec 64 →
    Avx2State → Nat → Option Nat
  | 0, _, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, st, acc =>
      match findAvx2Instr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret => if st.fault || (st.rsp != st.rsp0) then none else some (acc + 1)
          | .jmp target => execAvx2LoopInsns fuel prog target retAddr st (acc + 1)
          | .jcc cc target =>
              match evalCond cc st.flags with
              | none => none
              | some b => execAvx2LoopInsns fuel prog (cond b target di.nextPc) retAddr st (acc + 1)
          | other =>
              match X86_64Avx2Sem.execAvx2Instr st other with
              | none => none
              | some st' => execAvx2LoopInsns fuel prog di.nextPc retAddr st' (acc + 1)

def execK1Avx2Insns (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  let init' : Avx2AbiInitState :=
    { base := { init with readable := [(init.rdi, init.rdx)] },
      ymmInit := fun _ => 0#256, zmmHiInit := fun _ => 0#256, kInit := fun _ => 0#64 }
  match decodeAvx2Program bytes with
  | none => none
  | some prog =>
      execAvx2LoopInsns fuel prog 0 init.retAddr
        (initAvx2StateFromAbi [(init.rsi, 8#64)] init') 0

private theorem execAvx2LoopPeakStack_det :
    ∀ (f1 f2 : Nat) (prog : List X86_64Avx2Sem.DecodedAvx2Instr) (pc : Nat)
      (retAddr rsp0 : BitVec 64) (st : Avx2State) (peak pk1 pk2 : Nat),
      execAvx2LoopPeakStack f1 prog pc retAddr rsp0 st peak = some pk1 →
      execAvx2LoopPeakStack f2 prog pc retAddr rsp0 st peak = some pk2 →
      pk1 = pk2 := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ _ _ _ _ h1 _; cases h1
  | succ f1 ih =>
    intro f2 prog pc retAddr rsp0 st peak pk1 pk2 h1 h2
    cases f2 with
    | zero => cases h2
    | succ f2 =>
      simp only [execAvx2LoopPeakStack] at h1 h2
      cases hf : findAvx2Instr prog pc with
      | none => rw [hf] at h1; cases h1
      | some di =>
        rw [hf] at h1 h2; dsimp only at h1 h2
        cases hins : di.instr with
        | ret =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hcond : (st.fault || (st.rsp != st.rsp0))
          · rw [hcond] at h1 h2; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h1 h2
            exact h1.symm.trans h2
          · rw [hcond] at h1; simp at h1
        | jmp tgt =>
          rw [hins] at h1 h2; exact ih f2 prog tgt retAddr rsp0 st _ pk1 pk2 h1 h2
        | jcc cc tgt =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hc : evalCond cc st.flags with
          | none => rw [hc] at h1; cases h1
          | some b => rw [hc] at h1 h2; exact ih f2 prog _ retAddr rsp0 st _ pk1 pk2 h1 h2
        | _ =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hs : X86_64Avx2Sem.execAvx2Instr st _ with
          | none => rw [hs] at h1; cases h1
          | some st' => rw [hs] at h1 h2; exact ih f2 prog di.nextPc retAddr rsp0 st' _ pk1 pk2 h1 h2

private theorem execAvx2LoopInsns_of_exec :
    ∀ (fuel : Nat) (prog : List X86_64Avx2Sem.DecodedAvx2Instr) (pc : Nat)
      (retAddr : BitVec 64) (st : Avx2State) (acc : Nat) (post : Avx2AbiPostState),
      execAvx2Loop fuel prog pc retAddr st = some post →
      ∃ n, execAvx2LoopInsns fuel prog pc retAddr st acc = some n ∧ acc + 1 ≤ n ∧ n ≤ acc + fuel := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro prog pc retAddr st acc post h
    simp only [execAvx2Loop] at h
    unfold execAvx2LoopInsns
    cases hf : findAvx2Instr prog pc with
    | none => rw [hf] at h; cases h
    | some di =>
      rw [hf] at h; dsimp only at h ⊢
      cases hins : di.instr with
      | ret =>
        rw [hins] at h; dsimp only at h ⊢
        cases hcond : (st.fault || (st.rsp != st.rsp0))
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨acc + 1, rfl, Nat.le_refl _, by omega⟩
        · rw [hcond] at h; simp at h
      | jmp tgt =>
        rw [hins] at h
        obtain ⟨n, hn, h1, h2⟩ := ih prog tgt retAddr st (acc + 1) post h
        exact ⟨n, hn, by omega, by omega⟩
      | jcc cc tgt =>
        rw [hins] at h; dsimp only at h ⊢
        cases hc : evalCond cc st.flags with
        | none => rw [hc] at h; cases h
        | some b =>
          rw [hc] at h
          obtain ⟨n, hn, h1, h2⟩ := ih prog (cond b tgt di.nextPc) retAddr st (acc + 1) post h
          exact ⟨n, hn, by omega, by omega⟩
      | _ =>
        rw [hins] at h; dsimp only at h ⊢
        cases hs : X86_64Avx2Sem.execAvx2Instr st _ with
        | none => rw [hs] at h; cases h
        | some st' =>
          rw [hs] at h
          obtain ⟨n, hn, h1, h2⟩ := ih prog di.nextPc retAddr st' (acc + 1) post h
          exact ⟨n, hn, by omega, by omega⟩

private theorem execAvx2LoopInsns_det :
    ∀ (f1 f2 : Nat) (prog : List X86_64Avx2Sem.DecodedAvx2Instr) (pc : Nat)
      (retAddr : BitVec 64) (st : Avx2State) (acc n1 n2 : Nat),
      execAvx2LoopInsns f1 prog pc retAddr st acc = some n1 →
      execAvx2LoopInsns f2 prog pc retAddr st acc = some n2 →
      n1 = n2 := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ _ _ _ h1 _; cases h1
  | succ f1 ih =>
    intro f2 prog pc retAddr st acc n1 n2 h1 h2
    cases f2 with
    | zero => cases h2
    | succ f2 =>
      simp only [execAvx2LoopInsns] at h1 h2
      cases hf : findAvx2Instr prog pc with
      | none => rw [hf] at h1; cases h1
      | some di =>
        rw [hf] at h1 h2; dsimp only at h1 h2
        cases hins : di.instr with
        | ret =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hcond : (st.fault || (st.rsp != st.rsp0))
          · rw [hcond] at h1 h2; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h1 h2
            exact h1.symm.trans h2
          · rw [hcond] at h1; simp at h1
        | jmp tgt =>
          rw [hins] at h1 h2; exact ih f2 prog tgt retAddr st (acc + 1) n1 n2 h1 h2
        | jcc cc tgt =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hc : evalCond cc st.flags with
          | none => rw [hc] at h1; cases h1
          | some b => rw [hc] at h1 h2; exact ih f2 prog _ retAddr st (acc + 1) n1 n2 h1 h2
        | _ =>
          rw [hins] at h1 h2; dsimp only at h1 h2
          cases hs : X86_64Avx2Sem.execAvx2Instr st _ with
          | none => rw [hs] at h1; cases h1
          | some st' => rw [hs] at h1 h2; exact ih f2 prog di.nextPc retAddr st' (acc + 1) n1 n2 h1 h2

def k1Avx2InclusiveCallee (targetOff : Nat) (contractHash : String := byteClassScannerContractHash) : InclusiveCallee where
  callee := { targetOff := targetOff, contract := byteClassScannerContract contractHash,
              calleeBytes := X86_64Avx2Sem.k1Avx2Bytes, execFn := execK1Avx2Callee, peakStackFn := execK1Avx2PeakStack }
  inclusiveInsnsFn := execK1Avx2Insns
  inclusiveBoundFn := (byteClassScannerContract contractHash).calleeStepBound

private theorem execK1Avx2Callee_det (bytes : List UInt8) :
    ∀ init writable f1 f2 p1 p2,
      execK1Avx2Callee bytes writable f1 init = some p1 →
      execK1Avx2Callee bytes writable f2 init = some p2 → p1 = p2 := by
  intro init writable f1 f2 p1 p2 h1 h2
  simp only [execK1Avx2Callee, X86_64ContractSwapSem.execK1Avx2CalleeWithVec, execX86Avx2Abi] at h1 h2
  cases hd : decodeAvx2Program bytes with
  | none => rw [hd] at h1; simp at h1
  | some prog =>
    rw [hd] at h1 h2; dsimp only at h1 h2
    cases hl1 : execAvx2Loop f1 prog 0 init.retAddr _ with
    | none => rw [hl1] at h1; simp at h1
    | some q1 =>
      cases hl2 : execAvx2Loop f2 prog 0 init.retAddr _ with
      | none => rw [hl2] at h2; simp at h2
      | some q2 =>
        have hq : q1 = q2 := by
          by_cases hle : f1 ≤ f2
          · have hm := X86_64Avx2Sem.execAvx2Loop_fuel_mono hle hl1
            rw [hm] at hl2; exact Option.some.inj hl2
          · have hm := X86_64Avx2Sem.execAvx2Loop_fuel_mono (by omega : f2 ≤ f1) hl2
            rw [hm] at hl1; exact (Option.some.inj hl1).symm
        rw [hl1, hq] at h1; rw [hl2] at h2
        exact (Option.some.inj h1).symm.trans (Option.some.inj h2)

private theorem execK1Avx2PeakStack_det (bytes : List UInt8) :
    ∀ init writable f1 f2 pk1 pk2,
      execK1Avx2PeakStack bytes writable f1 init = some pk1 →
      execK1Avx2PeakStack bytes writable f2 init = some pk2 → pk1 = pk2 := by
  intro init writable f1 f2 pk1 pk2 h1 h2
  simp only [execK1Avx2PeakStack, X86_64ContractSwapSem.execK1Avx2PeakStackWithVec] at h1 h2
  cases hd : decodeAvx2Program bytes with
  | none => rw [hd] at h1; cases h1
  | some prog => rw [hd] at h1 h2; exact execAvx2LoopPeakStack_det f1 f2 prog 0 init.retAddr init.rsp0 _ 0 pk1 pk2 h1 h2

private theorem execK1Avx2Insns_det (bytes : List UInt8) :
    ∀ init writable f1 f2 n1 n2,
      execK1Avx2Insns bytes writable f1 init = some n1 →
      execK1Avx2Insns bytes writable f2 init = some n2 → n1 = n2 := by
  intro init writable f1 f2 n1 n2 h1 h2
  simp only [execK1Avx2Insns] at h1 h2
  cases hd : decodeAvx2Program bytes with
  | none => rw [hd] at h1; cases h1
  | some prog => rw [hd] at h1 h2; exact execAvx2LoopInsns_det f1 f2 prog 0 init.retAddr _ 0 n1 n2 h1 h2

private theorem execK1Avx2Insns_of_exec_pair (bytes : List UInt8)
    (init : MemAbiInitState) (writable : List MemRange)
    (fuel f0 bound : Nat) (post post0 : MemAbiPostState)
    (hf0 : f0 ≤ bound)
    (hex : execK1Avx2Callee bytes writable fuel init = some post)
    (hex0 : execK1Avx2Callee bytes writable f0 init = some post0) :
    ∃ n, execK1Avx2Insns bytes writable fuel init = some n ∧ retInstructionCost ≤ n ∧ n ≤ bound := by
  simp only [execK1Avx2Callee, X86_64ContractSwapSem.execK1Avx2CalleeWithVec, execX86Avx2Abi] at hex hex0
  cases hd : decodeAvx2Program bytes with
  | none => rw [hd] at hex; simp at hex
  | some prog =>
    rw [hd] at hex hex0; dsimp only at hex hex0
    cases hl1 : execAvx2Loop fuel prog 0 init.retAddr _ with
    | none => rw [hl1] at hex; simp at hex
    | some q1 =>
      cases hl0 : execAvx2Loop f0 prog 0 init.retAddr _ with
      | none => rw [hl0] at hex0; simp at hex0
      | some q0 =>
        obtain ⟨n1, hn1, hge1, _⟩ := execAvx2LoopInsns_of_exec fuel prog 0 init.retAddr _ 0 q1 hl1
        obtain ⟨n0, hn0, _, hle0⟩ := execAvx2LoopInsns_of_exec f0 prog 0 init.retAddr _ 0 q0 hl0
        have heq : n1 = n0 := execAvx2LoopInsns_det fuel f0 prog 0 init.retAddr _ 0 n1 n0 hn1 hn0
        refine ⟨n1, ?_, by unfold retInstructionCost; omega, ?_⟩
        · unfold execK1Avx2Insns; rw [hd]; exact hn1
        · subst heq; exact Nat.le_trans (by omega) hf0

theorem k1Avx2_inclusive_interface (targetOff : Nat) (contractHash : String := byteClassScannerContractHash) :
    InclusiveCalleeInterface (k1Avx2InclusiveCallee targetOff contractHash) := by
  refine ⟨⟨?_, byteClassScanner_frame_preserving contractHash, byteClassScanner_mem_local contractHash⟩, ?_, ?_⟩
  · unfold k1Avx2InclusiveCallee; dsimp only
    exact calleeResourceSound_to_unified
      (k1_avx2_resource_sound contractHash (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64))
      (execK1Avx2Callee_det X86_64Avx2Sem.k1Avx2Bytes)
      (execK1Avx2PeakStack_det X86_64Avx2Sem.k1Avx2Bytes)
  · intro init writable fuel post halign _ hpre hex
    unfold k1Avx2InclusiveCallee at hex ⊢; dsimp only at hex ⊢
    have hpre' : (byteClassScannerContract contractHash).precond init.rdi init.rsi init.rdx init.rcx
        init.mem0 init.readable writable := hpre
    obtain ⟨f0, _, post0, hf0, _, hex0, _⟩ :=
      k1_avx2_resource_sound contractHash (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)
        init writable halign hpre'
    exact execK1Avx2Insns_of_exec_pair X86_64Avx2Sem.k1Avx2Bytes
      init writable fuel f0 _ post post0 hf0 hex hex0
  · unfold k1Avx2InclusiveCallee; dsimp only
    exact execK1Avx2Insns_det X86_64Avx2Sem.k1Avx2Bytes

/-! ### 3.7 Uniform Built-in Inclusive Callee Table Covering All 7 Kinds -/

/-- Uniform dispatch mapping every `BuiltinCalleeKind` to its placed `InclusiveCallee`. -/
def builtinInclusiveCallee (kind : BuiltinCalleeKind) (targetOff : Nat) : InclusiveCallee :=
  match kind with
  | .fnv1aHashU8       => fnv1aInclusiveCallee targetOff
  | .bytesEqAvx512     => bytesEqInclusiveCallee targetOff
  | .rfc1071CksumU8    => rfc1071InclusiveCallee targetOff
  | .respIndexLfAvx512 => respIndexInclusiveCallee targetOff
  | .k1BaseScalar      => k1BaseInclusiveCallee targetOff
  | .k1FastBitmask     => k1FastInclusiveCallee targetOff
  | .k1Avx2Lut         => k1Avx2InclusiveCallee targetOff

/-- **Uniform 7-Builtin Inclusive Interface Theorem (`builtinInclusiveInterface`)**:
Every one of the 7 built-in leaf callee kinds (`fnv1a_hash_u8`, `bytes_eq_avx512`,
`rfc1071_cksum_u8`, `resp_index_lf_avx512`, `k1_base_scalar`, `k1_fast_bitmask`,
`k1_avx2_lut`) satisfies `InclusiveCalleeInterface`! -/
theorem builtinInclusiveInterface (kind : BuiltinCalleeKind) (targetOff : Nat) :
    InclusiveCalleeInterface (builtinInclusiveCallee kind targetOff) := by
  cases kind with
  | fnv1aHashU8       => exact fnv1a_inclusive_interface targetOff
  | bytesEqAvx512     => exact bytesEq_inclusive_interface targetOff
  | rfc1071CksumU8    => exact rfc1071_inclusive_interface targetOff
  | respIndexLfAvx512 => exact respIndex_inclusive_interface targetOff
  | k1BaseScalar      => exact k1Base_inclusive_interface targetOff
  | k1FastBitmask     => exact k1Fast_inclusive_interface targetOff
  | k1Avx2Lut         => exact k1Avx2_inclusive_interface targetOff

/-! ============================================================================
    SECTION 4: Concrete 2-Level Nested Caller (`outer -> mid -> rfc1071_cksum_u8`)
               & Inclusive Native-Instruction Bound + Negative Control
    ============================================================================ -/

/-- Deterministic single-step inclusive observer mirroring `stepRALinkedDet` and returning
`(nextState, stepInsns)` where non-call steps charge `1` and `callRel32` steps charge
`callInstructionCost + childInsns` via `ic.inclusiveInsnsFn`. -/
noncomputable def stepRALinkedInclusiveDet
    (image : List UInt8) (callees : List InclusiveCallee)
    (hiface : ∀ ic ∈ callees, InclusiveCalleeInterface ic)
    (readable writable : List MemRange) (havoc : RAHavoc)
    (st : RALinkedState) : Option (RALinkedState × Nat) :=
  open Classical in
  if st.halted then none
  else
    match decodeLinkedAt image st.pc with
    | none => none
    | some (.callRel32 rel32, nextPc) =>
      if h : ∃ (targetOff : Nat) (ic : InclusiveCallee),
          applyRel32 nextPc rel32 = some targetOff ∧
          ic ∈ callees ∧ ic.callee.targetOff = targetOff ∧
          hasBytesAt image targetOff ic.callee.calleeBytes ∧
          (st.regs .rsp).toNat % 16 = 0 ∧
          StackMemDisjoint (st.regs .rsp - 8#64) ic.callee.contract.calleeStackBytes readable writable ∧
          ic.callee.contract.precond (st.regs .rdi) (st.regs .rsi) (st.regs .rdx) (st.regs .rcx)
            (writeMem64Le st.mem (st.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) readable writable then
        let h1 := Classical.choose_spec h
        let ic := Classical.choose h1
        let h2 := Classical.choose_spec h1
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
        have halign_c : cInit.rsp0.toNat % 16 = 8 := childRsp0_mod16_of_aligned h2.2.2.2.2.1
        let hr := (hiface ic h2.2.1).iface.1 cInit writable halign_c h2.2.2.2.2.2.1 h2.2.2.2.2.2.2
        let fuel := Classical.choose hr
        let hr1 := Classical.choose_spec hr
        let childPeak := Classical.choose hr1
        let cPost := Classical.choose (Classical.choose_spec hr1)
        let hspec := Classical.choose_spec (Classical.choose_spec hr1)
        let hi := (hiface ic h2.2.1).bound_sound cInit writable fuel cPost halign_c
          h2.2.2.2.2.2.1 h2.2.2.2.2.2.2 hspec.2.2.1
        let childInsns := Classical.choose hi
        some ({
          regs := applyCallPostRegs cPost (havoc.callerSaved st.callCount)
          flags := havoc.flags st.callCount
          mem := fun a =>
            if inStackRegionB (st.regs .rsp - 8#64) ic.callee.contract.calleeStackBytes a
            then havoc.childStack st.callCount a
            else cPost.mem a
          pc := nextPc
          halted := false
          retPc := st.retPc
          stackDepth := st.stackDepth
          peakStack := Nat.max st.peakStack (st.stackDepth + 8 + childPeak)
          callCount := st.callCount + 1 }, callInstructionCost + childInsns)
      else none
    | some (inst, nextPc) =>
      match stepRANonCall readable writable inst st nextPc with
      | none => none
      | some st' => some (st', 1)

/-- Fuel-bounded deterministic inclusive native-instruction observer for lifted regalloc callers. -/
noncomputable def runRALinkedInclusiveDet
    (image : List UInt8) (callees : List InclusiveCallee)
    (hiface : ∀ ic ∈ callees, InclusiveCalleeInterface ic)
    (readable writable : List MemRange) (havoc : RAHavoc) :
    Nat → RALinkedState → Nat → Option (RALinkedState × Nat)
  | 0, st, acc => if st.halted then some (st, acc) else none
  | fuel + 1, st, acc =>
    if st.halted then some (st, acc)
    else
      match stepRALinkedInclusiveDet image callees hiface readable writable havoc st with
      | none => none
      | some (st', cost) =>
        runRALinkedInclusiveDet image callees hiface readable writable havoc fuel st' (acc + cost)

private theorem runRALinkedInclusiveDet_fuel_det
    {image : List UInt8} {callees : List InclusiveCallee}
    {hiface : ∀ ic ∈ callees, InclusiveCalleeInterface ic}
    {readable writable : List MemRange} {havoc : RAHavoc} :
    ∀ (f1 f2 : Nat) (st : RALinkedState) (acc : Nat) (p1 p2 : RALinkedState × Nat),
      runRALinkedInclusiveDet image callees hiface readable writable havoc f1 st acc = some p1 →
      runRALinkedInclusiveDet image callees hiface readable writable havoc f2 st acc = some p2 →
      p1 = p2 := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 st acc p1 p2 h1 h2
    simp only [runRALinkedInclusiveDet] at h1
    cases hh : st.halted with
    | false => rw [hh] at h1; simp at h1
    | true =>
      rw [hh] at h1; simp only [↓reduceIte, Option.some.injEq] at h1; subst h1
      cases f2 <;> (simp [runRALinkedInclusiveDet, hh] at h2; exact h2)
  | succ f1 ih =>
    intro f2 st acc p1 p2 h1 h2
    cases hh : st.halted with
    | true =>
      simp only [runRALinkedInclusiveDet, hh, ↓reduceIte, Option.some.injEq] at h1; subst h1
      cases f2 <;> (simp [runRALinkedInclusiveDet, hh] at h2; exact h2)
    | false =>
      simp only [runRALinkedInclusiveDet, hh, Bool.false_eq_true, ↓reduceIte] at h1
      cases f2 with
      | zero => simp [runRALinkedInclusiveDet, hh] at h2
      | succ f2 =>
        simp only [runRALinkedInclusiveDet, hh, Bool.false_eq_true, ↓reduceIte] at h2
        cases hstep : stepRALinkedInclusiveDet image callees hiface readable writable havoc st with
        | none => rw [hstep] at h1; cases h1
        | some pair =>
          rcases pair with ⟨st', cost⟩
          rw [hstep] at h1 h2
          exact ih f2 st' (acc + cost) p1 p2 h1 h2

private theorem execRALinkedInclusive_to_runInclusiveDet
    {image : List UInt8} {callees : List InclusiveCallee}
    (hwf : linkTableWellFormed ((callees.map InclusiveCallee.callee).map RALinkedCallee.toLinkEntry) = true)
    (hiface : ∀ ic ∈ callees, InclusiveCalleeInterface ic)
    {readable writable : List MemRange} {havoc : RAHavoc}
    {outerSteps totalInsns nonCallInsns : Nat} {callSites : List ExecutedCallSite}
    {s0 s1 : RALinkedState}
    (hex : ExecRALinkedInclusive image callees readable writable havoc
      outerSteps totalInsns nonCallInsns callSites s0 s1)
    (hhalt : s1.halted = true) :
    ∀ acc : Nat,
      runRALinkedInclusiveDet image callees hiface readable writable havoc outerSteps s0 acc =
        some (s1, acc + totalInsns) := by
  have huniq : ∀ {x y : InclusiveCallee}, x ∈ callees → y ∈ callees →
      x.callee.targetOff = y.callee.targetOff → x = y := by
    have haux : ∀ (cs : List InclusiveCallee) (seen : List Nat),
        X86_64CallLinkSem.linkTargetsDistinctAux
          ((cs.map InclusiveCallee.callee).map RALinkedCallee.toLinkEntry) seen = true →
        ∀ x ∈ cs, ∀ y ∈ cs, x.callee.targetOff = y.callee.targetOff → x = y := by
      intro cs
      induction cs with
      | nil => intro _ _ x hx; cases hx
      | cons c rest ih =>
        intro seen hw x hx y hy heq
        simp only [List.map_cons, X86_64CallLinkSem.linkTargetsDistinctAux,
          Bool.and_eq_true, Bool.not_eq_true'] at hw
        have hnot_rest : ∀ z ∈ rest, z.callee.targetOff ≠ c.callee.targetOff := by
          intro z hz hzc
          have hrec : ∀ (es : List LinkEntry) (sn : List Nat),
              X86_64CallLinkSem.linkTargetsDistinctAux es sn = true →
              ∀ e ∈ es, ∀ w ∈ sn, e.targetOff ≠ w := by
            intro es
            induction es with
            | nil => intro _ _ e he; cases he
            | cons e0 es0 ihe =>
              intro sn hw0 e he w hws
              simp only [X86_64CallLinkSem.linkTargetsDistinctAux,
                Bool.and_eq_true, Bool.not_eq_true'] at hw0
              rcases List.mem_cons.mp he with rfl | he'
              · intro hweq; subst hweq
                have hc : sn.contains e.targetOff = true := List.contains_iff_mem.mpr hws
                rw [hc] at hw0; exact Bool.noConfusion hw0.1.2
              · exact ihe _ hw0.2 e he' w (List.mem_cons_of_mem _ hws)
          exact hrec _ _ hw.2 z.callee.toLinkEntry
            (List.mem_map_of_mem (List.mem_map_of_mem hz)) c.callee.targetOff (List.mem_cons_self ..) hzc
        rcases List.mem_cons.mp hx with rfl | hx'
        · rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exact absurd heq.symm (hnot_rest y hy')
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd heq (hnot_rest x hx')
          · exact ih _ hw.2 x hx' y hy' heq
    exact fun {x y} hx hy heq => haux callees [] hwf x hx y hy heq
  have hstepEq : ∀ {a b stepInsns stepNonCall stepSites},
      StepRALinkedInclusive image callees readable writable havoc a b stepInsns stepNonCall stepSites →
      a.halted = false ∧
      stepRALinkedInclusiveDet image callees hiface readable writable havoc a = some (b, stepInsns) := by
    intro a b stepInsns stepNonCall stepSites hs
    open Classical in
    cases hs with
    | nonCall _ inst nextPc hrun hdec hns =>
      refine ⟨hrun, ?_⟩
      unfold stepRALinkedInclusiveDet
      rw [hrun]; simp only [Bool.false_eq_true, ↓reduceIte, hdec]
      cases inst with
      | callRel32 _ => simp [stepRANonCall] at hns
      | base _ | loadMemSub _ _ _ _ | storeMemSub _ _ _ _ | bswap16Reg _ | bswap32Reg _ | bswap64Reg _
      | loadSpillNeg128 _ | storeSpillNeg128 _ | loadSpill32 _ _ | storeSpill32 _ _ =>
        simp [hns]
    | callRel32 rel32 nextPc targetOff ic fuel childPeak childInsns cPost
        hrun hdec halign htgt hmemIc hoff hbytes hchildDisj hchildPre hcallExec =>
      refine ⟨hrun, ?_⟩
      unfold stepRALinkedInclusiveDet
      rw [hrun]; simp only [Bool.false_eq_true, ↓reduceIte, hdec]
      have hexW : ∃ (targetOff' : Nat) (ic' : InclusiveCallee),
          applyRel32 nextPc rel32 = some targetOff' ∧
          ic' ∈ callees ∧ ic'.callee.targetOff = targetOff' ∧
          hasBytesAt image targetOff' ic'.callee.calleeBytes ∧
          (a.regs .rsp).toNat % 16 = 0 ∧
          StackMemDisjoint (a.regs .rsp - 8#64) ic'.callee.contract.calleeStackBytes readable writable ∧
          ic'.callee.contract.precond (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
            (writeMem64Le a.mem (a.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) readable writable :=
        ⟨targetOff, ic, htgt, hmemIc, hoff, hbytes, halign, hchildDisj, hchildPre⟩
      simp only [dite_eq_left_of_eq_true (eq_true hexW)]
      have htEq : Classical.choose hexW = targetOff :=
        Option.some.inj ((Classical.choose_spec (Classical.choose_spec hexW)).1.symm.trans htgt)
      have hicEq : Classical.choose (Classical.choose_spec hexW) = ic :=
        huniq (Classical.choose_spec (Classical.choose_spec hexW)).2.1 hmemIc
          ((Classical.choose_spec (Classical.choose_spec hexW)).2.2.1.trans (htEq.trans hoff.symm))
      let ic' := Classical.choose (Classical.choose_spec hexW)
      let h2 := Classical.choose_spec (Classical.choose_spec hexW)
      let cInit : MemAbiInitState := {
        rdi := a.regs .rdi, rsi := a.regs .rsi, rdx := a.regs .rdx, rcx := a.regs .rcx,
        rax0 := a.regs .rax, rbx0 := a.regs .rbx, rbp0 := a.regs .rbp,
        r8_0 := a.regs .r8, r9_0 := a.regs .r9, r10_0 := a.regs .r10, r11_0 := a.regs .r11,
        r12_0 := a.regs .r12, r13_0 := a.regs .r13,
        r14_0 := a.regs .r14, r15_0 := a.regs .r15,
        zf0 := a.flags.zf, sf0 := a.flags.sf, of0 := a.flags.of_, cf0 := a.flags.cf,
        rsp0 := a.regs .rsp - 8#64, retAddr := BitVec.ofNat 64 nextPc,
        mem0 := writeMem64Le a.mem (a.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc), readable := readable }
      have halign_c : cInit.rsp0.toNat % 16 = 8 := childRsp0_mod16_of_aligned halign
      let hr := (hiface ic' h2.2.1).iface.1 cInit writable halign_c h2.2.2.2.2.2.1 h2.2.2.2.2.2.2
      let fuel' := Classical.choose hr
      let hr1 := Classical.choose_spec hr
      let childPeak' := Classical.choose hr1
      let cPost' := Classical.choose (Classical.choose_spec hr1)
      have hspec' := Classical.choose_spec (Classical.choose_spec hr1)
      let hi := (hiface ic' h2.2.1).bound_sound cInit writable fuel' cPost' halign_c
        h2.2.2.2.2.2.1 h2.2.2.2.2.2.2 hspec'.2.2.1
      let childInsns' := Classical.choose hi
      have hiSpec := Classical.choose_spec hi
      have hcPostEq : cPost' = cPost :=
        hspec'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ hspec'.2.2.1 (by simpa [ic', hicEq, cInit] using hcallExec.1)
      have hpeakEq : childPeak' = childPeak :=
        hspec'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ _ hspec'.2.2.2.1 (by simpa [ic', hicEq, cInit] using hcallExec.2.1)
      have hinsnsEq : childInsns' = childInsns :=
        (hiface ic' h2.2.1).insns_det cInit writable fuel' fuel childInsns' childInsns hiSpec.1
          (by simpa [ic', hicEq, cInit] using hcallExec.2.2.1)
      simp only [Option.some.injEq]
      change (({
        regs := applyCallPostRegs cPost' (havoc.callerSaved a.callCount)
        flags := havoc.flags a.callCount
        mem := fun addr =>
          if inStackRegionB (a.regs .rsp - 8#64) ic'.callee.contract.calleeStackBytes addr
          then havoc.childStack a.callCount addr
          else cPost'.mem addr
        pc := nextPc
        halted := false
        retPc := a.retPc
        stackDepth := a.stackDepth
        peakStack := Nat.max a.peakStack (a.stackDepth + 8 + childPeak')
        callCount := a.callCount + 1 } : RALinkedState), callInstructionCost + childInsns') = _
      rw [hcPostEq, hpeakEq, hinsnsEq, show ic' = ic from hicEq]
  induction hex with
  | refl st => intro acc; simp [runRALinkedInclusiveDet, hhalt]
  | @step _ _ _ stepInsns _ _ _ _ _ _ hs _ ih =>
    intro acc
    obtain ⟨hrun, hdet⟩ := hstepEq hs
    simp only [runRALinkedInclusiveDet, hrun, Bool.false_eq_true, ↓reduceIte, hdet]
    have hrec := ih hhalt (acc + stepInsns)
    simpa [Nat.add_assoc] using hrec

/-- Concrete instruction-derived inclusive native-instruction observer for a lifted regalloc callee. -/
noncomputable def execRALinkedInclusiveInsnsFn
    (callees : List InclusiveCallee)
    (hiface : ∀ ic ∈ callees, InclusiveCalleeInterface ic)
    (stackLimit : Nat)
    (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  Option.map Prod.snd
    (runRALinkedInclusiveDet bytes callees hiface init.readable writable raDefaultHavoc fuel
      (mkInitialRAState init stackLimit init.mem0) 0)

/-! ### 4.1 Mid-Level Caller (`midCksum`): calls `rfc1071_cksum_u8` -/

def midCksumHash : String :=
  "6b8e30c2a7e4f1920c5c7a3e8f1b2d4c9a0e7f6b5a4d3c2b1a0987654321fedc"

/-- Mid-level regalloc program: invokes `rfc1071_cksum_u8(data, len, init_sum)` directly. -/
def midCksumProg : StoreWorldProg where
  numSlots := 5
  frameBytes := 40
  retSlot := 4
  body := .call 4 0 rfc1071CksumU8DefaultHash [0, 1, 2]

def midCksumPre : StoreWorldEntryPre where
  readableSlices := [(0, 1, 2 ^ 30 - 1)]
  argBounds := [(2, 0, 2 ^ 32 - 1)]
  hasWorldToken := false

/-- Minimal 16-byte-aligned regalloc plan for `midCksum`: `savedRegs = [.rbx]` (`8 B`, `8 % 16 = 8`),
`frameBytes = 0`, 11 non-call native instructions + 1 `callRel32` = 12 outer steps! -/
def midCksumPlan : RALinkedPlan where
  numSlots := 5
  argCount := 3
  slotLocs := [.reg .r8, .reg .r9, .reg .r10, .const 0#64, .reg .r11]
  savedRegs := [.rbx]
  frameBytes := 0

def midCksumCallees : List InclusiveCallee :=
  [rfc1071InclusiveCallee 128]

def midCksumImageChunks : List (List UInt8) :=
  emitRALinkedImageChunks midCksumProg midCksumPlan (midCksumCallees.map InclusiveCallee.callee)

theorem midCksum_arity_ok : swArityOkB 3 midCksumProg midCksumPre = true := rfl
set_option maxRecDepth 8192 in
theorem midCksum_validated :
    validateRALinked midCksumProg midCksumPlan (midCksumCallees.map InclusiveCallee.callee) midCksumImageChunks = true := rfl
theorem midCksum_safe :
    checkStoreWorldSafeWithCallees midCksumProg
      ((midCksumCallees.map InclusiveCallee.callee).map RALinkedCallee.toLinkEntry)
      midCksumPre [] = true := rfl
theorem midCksum_static_stack :
    raStaticStackBound midCksumPlan midCksumProg
      ((midCksumCallees.map InclusiveCallee.callee).map RALinkedCallee.toLinkEntry) = 16 := rfl

private theorem midCksum_link_wf :
    linkTableWellFormed ((midCksumCallees.map InclusiveCallee.callee).map RALinkedCallee.toLinkEntry) = true := rfl

private theorem midCksum_callees_iface :
    ∀ ic ∈ midCksumCallees, InclusiveCalleeInterface ic := by
  intro ic hic
  rcases List.mem_singleton.mp hic with rfl
  exact rfc1071_inclusive_interface 128

/-- Exact straight-line non-call instruction count of `midCksum` (and `outerCksum`):
`push rbx` (1) + 3 arg saves (3) + 3 call-arg loads (3) + `mov r11, rax` (1) +
`mov rax, r11` (1) + `pop rbx` (1) + `ret` (1) = `11` non-call native instructions! -/
abbrev wrapperNonCallInsns : Nat := 11

/-- Reusable straight-line call-site accounting lemma for a 1-call wrapper with plan `midCksumPlan`
and image whose caller prefix `[0..32)` matches `midCksumPlan`'s exact 12-instruction sequence:
proves that ANY halting `ExecRALinkedInclusive` run starting from `mkInitialRAState init stackLimit stackMem0`
executes **exactly 11** non-call instructions and **exactly 1** call site with `rsi_at_call = init.rsi`! -/
private theorem wrapper_single_call_structure
    {image : List UInt8} {ic0 : InclusiveCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {init : MemAbiInitState} {stackLimit : Nat} {stackMem0 : Mem}
    {outerSteps totalInsns nonCallInsns : Nat} {callSites : List ExecutedCallSite}
    {post : RALinkedState}
    (hdec0  : decodeLinkedAt image 0  = some (.base (.pushReg .rbx), 1))
    (hdec1  : decodeLinkedAt image 1  = some (.base (.movRR .r8 .rdi), 4))
    (hdec4  : decodeLinkedAt image 4  = some (.base (.movRR .r9 .rsi), 7))
    (hdec7  : decodeLinkedAt image 7  = some (.base (.movRR .r10 .rdx), 10))
    (hdec10 : decodeLinkedAt image 10 = some (.base (.movRR .rdi .r8), 13))
    (hdec13 : decodeLinkedAt image 13 = some (.base (.movRR .rsi .r9), 16))
    (hdec16 : decodeLinkedAt image 16 = some (.base (.movRR .rdx .r10), 19))
    (hdec19 : decodeLinkedAt image 19 = some (.callRel32 (BitVec.ofNat 32 (128 - 24)), 24))
    (hdec24 : decodeLinkedAt image 24 = some (.base (.movRR .r11 .rax), 27))
    (hdec27 : decodeLinkedAt image 27 = some (.base (.movRR .rax .r11), 30))
    (hdec30 : decodeLinkedAt image 30 = some (.base (.popReg .rbx), 31))
    (hdec31 : decodeLinkedAt image 31 = some (.base .ret, 32))
    (hboundRsi : ∀ a0 a1 a2 a3 m1 m2, ic0.inclusiveBoundFn a0 a1 a2 a3 m1 = ic0.inclusiveBoundFn a0 a1 a2 a3 m2)
    (hboundOnlyRsi : ∀ a0 b0 a1 a2 b2 a3 b3 m,
      ic0.inclusiveBoundFn a0 a1 a2 a3 m = ic0.inclusiveBoundFn b0 a1 b2 b3 m)
    (hex : ExecRALinkedInclusive image [ic0] readable writable havoc
      outerSteps totalInsns nonCallInsns callSites
      (mkInitialRAState init stackLimit stackMem0) post)
    (hhalt : post.halted = true) :
    outerSteps = 12 ∧
    nonCallInsns = wrapperNonCallInsns ∧
    ∃ childInsns : Nat,
      callSites = [{ targetOff := 128, childInsns := childInsns,
                     childBound := ic0.inclusiveBoundFn init.rdi init.rsi init.rdx init.rcx init.mem0 }] ∧
      totalInsns = wrapperNonCallInsns + (callInstructionCost + childInsns) ∧
      retInstructionCost ≤ childInsns := by
  have stepNC : ∀ {o t nc cs st endSt inst nextPc st'},
      st.halted = false →
      decodeLinkedAt image st.pc = some (inst, nextPc) →
      (∀ r, inst ≠ .callRel32 r) →
      stepRANonCall readable writable inst st nextPc = some st' →
      ExecRALinkedInclusive image [ic0] readable writable havoc o t nc cs st endSt →
      endSt.halted = true →
      ∃ o' t' nc', o = o' + 1 ∧ t = 1 + t' ∧ nc = 1 + nc' ∧
        ExecRALinkedInclusive image [ic0] readable writable havoc o' t' nc' cs st' endSt := by
    intro o t nc cs st endSt inst nextPc st' hrun hdec hnotc hns hrunEx hendH
    cases hrunEx with
    | refl => rw [hrun] at hendH; cases hendH
    | step h1 hrest =>
      cases h1 with
      | nonCall _ inst' nextPc' _ hdec' hns' =>
        rw [hdec] at hdec'; injection hdec' with hp; injection hp with hi hn; subst hi; subst hn
        rw [hns] at hns'; injection hns' with hs; subst hs
        exact ⟨_, _, _, rfl, rfl, rfl, hrest⟩
      | callRel32 _ _ _ _ _ _ _ _ _ hdec' =>
        rw [hdec] at hdec'; injection hdec' with hp; injection hp with hi _; exact absurd hi (hnotc _)
  -- Step 0..6 (7 non-call instructions before callRel32 at PC 19)
  let s0 := mkInitialRAState init stackLimit stackMem0
  have hs0_pc : s0.pc = 0 := rfl
  have hs0_h  : s0.halted = false := rfl
  have hs0_sd : s0.stackDepth = 0 := rfl
  have hs0_rsi : s0.regs .rsi = init.rsi := rfl
  let s1 : RALinkedState := { s0 with
    regs := updateReg s0.regs .rsp (s0.regs .rsp - 8#64)
    mem := writeMem64Le s0.mem (s0.regs .rsp - 8#64) (s0.regs .rbx)
    pc := 1, stackDepth := s0.stackDepth + 8, peakStack := Nat.max s0.peakStack (s0.stackDepth + 8) }
  obtain ⟨o1, t1, nc1, ho0, ht0, hnc0, ex1⟩ :=
    stepNC hs0_h (by rw [hs0_pc]; exact hdec0) (fun _ h => by cases h) (st' := s1) rfl hex hhalt
  let s2 : RALinkedState := { s1 with regs := updateReg s1.regs .r8 (s1.regs .rdi), pc := 4 }
  obtain ⟨o2, t2, nc2, ho1, ht1, hnc1, ex2⟩ :=
    stepNC (st := s1) hs0_h hdec1 (fun _ h => by cases h) (st' := s2) rfl ex1 hhalt
  let s3 : RALinkedState := { s2 with regs := updateReg s2.regs .r9 (s2.regs .rsi), pc := 7 }
  obtain ⟨o3, t3, nc3, ho2, ht2, hnc2, ex3⟩ :=
    stepNC (st := s2) hs0_h hdec4 (fun _ h => by cases h) (st' := s3) rfl ex2 hhalt
  let s4 : RALinkedState := { s3 with regs := updateReg s3.regs .r10 (s3.regs .rdx), pc := 10 }
  obtain ⟨o4, t4, nc4, ho3, ht3, hnc3, ex4⟩ :=
    stepNC (st := s3) hs0_h hdec7 (fun _ h => by cases h) (st' := s4) rfl ex3 hhalt
  let s5 : RALinkedState := { s4 with regs := updateReg s4.regs .rdi (s4.regs .r8), pc := 13 }
  obtain ⟨o5, t5, nc5, ho4, ht4, hnc4, ex5⟩ :=
    stepNC (st := s4) hs0_h hdec10 (fun _ h => by cases h) (st' := s5) rfl ex4 hhalt
  let s6 : RALinkedState := { s5 with regs := updateReg s5.regs .rsi (s5.regs .r9), pc := 16 }
  obtain ⟨o6, t6, nc6, ho5, ht5, hnc5, ex6⟩ :=
    stepNC (st := s5) hs0_h hdec13 (fun _ h => by cases h) (st' := s6) rfl ex5 hhalt
  let s7 : RALinkedState := { s6 with regs := updateReg s6.regs .rdx (s6.regs .r10), pc := 19 }
  obtain ⟨o7, t7, nc7, ho6, ht6, hnc6, ex7⟩ :=
    stepNC (st := s6) hs0_h hdec16 (fun _ h => by cases h) (st' := s7) rfl ex6 hhalt
  -- Step 7: callRel32 at PC 19
  generalize hs7_eq : s7 = s7v at ex7
  cases ex7 with
  | refl => rw [← hs7_eq] at hhalt; rw [hs0_h] at hhalt; cases hhalt
  | step hcall ex8 =>
    subst hs7_eq
    cases hcall with
    | nonCall _ inst' nextPc' _ hdec' hns' =>
      rw [hdec19] at hdec'; injection hdec' with hp; injection hp with hi _; subst hi
      simp [stepRANonCall] at hns'
    | callRel32 rel32 nextPc7 tgt7 ic' fuel7 pk7 cInsns7 cPost7
        hrun7 hdec7' halign7 htgt7 hmem7 hoff7 hbytes7 hdisj7 hpre7 hce7 =>
      rw [hdec19] at hdec7'
      injection hdec7' with hp7; injection hp7 with hrel7 hnp7; cases hrel7; subst hnp7
      have htgt128 : tgt7 = 128 := by
        have hcomp : applyRel32 24 (BitVec.ofNat 32 (128 - 24)) = some 128 := by decide
        rw [hcomp] at htgt7; exact (Option.some.inj htgt7).symm
      subst htgt128
      have hicEq : ic' = ic0 := List.mem_singleton.mp hmem7
      subst hicEq
      -- Step 8..11 (4 non-call instructions after callRel32: mov r11, rax; mov rax, r11; pop rbx; ret)
      let s8 : RALinkedState := {
        regs := applyCallPostRegs cPost7 (havoc.callerSaved s7.callCount)
        flags := havoc.flags s7.callCount
        mem := fun a =>
          if inStackRegionB (s7.regs .rsp - 8#64) ic'.callee.contract.calleeStackBytes a
          then havoc.childStack s7.callCount a
          else cPost7.mem a
        pc := 24, halted := false, retPc := s7.retPc,
        stackDepth := s7.stackDepth,
        peakStack := Nat.max s7.peakStack (s7.stackDepth + 8 + pk7),
        callCount := s7.callCount + 1 }
      let s9 : RALinkedState := { s8 with regs := updateReg s8.regs .r11 (s8.regs .rax), pc := 27 }
      obtain ⟨o9, t9, nc9, ho8, ht8, hnc8, ex9⟩ :=
        stepNC (st := s8) rfl hdec24 (fun _ h => by cases h) (st' := s9) rfl ex8 hhalt
      let s10 : RALinkedState := { s9 with regs := updateReg s9.regs .rax (s9.regs .r11), pc := 30 }
      obtain ⟨o10, t10, nc10, ho9, ht9, hnc9, ex10⟩ :=
        stepNC (st := s9) rfl hdec27 (fun _ h => by cases h) (st' := s10) rfl ex9 hhalt
      have hs10_sd : s10.stackDepth ≥ 8 := by
        change s0.stackDepth + 8 ≥ 8; omega
      let s11 : RALinkedState := { s10 with
        regs := updateReg (updateReg s10.regs .rsp (s10.regs .rsp + 8#64)) .rbx (readMem64Le s10.mem (s10.regs .rsp))
        pc := 31, stackDepth := s10.stackDepth - 8 }
      have hpop : stepRANonCall readable writable (.base (.popReg .rbx)) s10 31 = some s11 := by
        simp [stepRANonCall, hs10_sd, s11]
      obtain ⟨o11, t11, nc11, ho10, ht10, hnc10, ex11⟩ :=
        stepNC (st := s10) rfl hdec30 (fun _ h => by cases h) hpop ex10 hhalt
      let s12 : RALinkedState := { s11 with
        regs := updateReg s11.regs .rsp (s11.regs .rsp + 8#64)
        pc := 32, halted := true, retPc := readMem64Le s11.mem (s11.regs .rsp) }
      obtain ⟨o12, t12, nc12, ho11, ht11, hnc11, ex12⟩ :=
        stepNC (st := s11) rfl hdec31 (fun _ h => by cases h) (st' := s12) rfl ex11 hhalt
      -- Now halted at PC 32: must be refl!
      generalize hs12_eq : s12 = s12v at ex12
      cases ex12 with
      | step hbad _ =>
        subst hs12_eq
        cases hbad with
        | nonCall _ _ _ hrunB _ _ => cases hrunB
        | callRel32 _ _ _ _ _ _ _ _ hrunB => cases hrunB
      | refl =>
        have hrsi7 : s7.regs .rsi = init.rsi := by
          simp only [s7, s6, s5, s4, s3, s2, s1, updateReg]
          exact hs0_rsi
        refine ⟨by omega, by unfold wrapperNonCallInsns; omega, cInsns7, ?_, ?_, hce7.2.2.2.1⟩
        · simp only [List.append_nil]
          congr 1
          apply congrArg (ExecutedCallSite.mk 128 cInsns7)
          rw [hrsi7, hboundRsi _ _ _ _ _ init.mem0, hboundOnlyRsi _ init.rdi _ _ init.rdx _ init.rcx]
        · unfold wrapperNonCallInsns; omega

private theorem midCksum_dec0  : decodeLinkedAt midCksumImageChunks.flatten 0  = some (.base (.pushReg .rbx), 1) := by decide
private theorem midCksum_dec1  : decodeLinkedAt midCksumImageChunks.flatten 1  = some (.base (.movRR .r8 .rdi), 4) := by decide
private theorem midCksum_dec4  : decodeLinkedAt midCksumImageChunks.flatten 4  = some (.base (.movRR .r9 .rsi), 7) := by decide
private theorem midCksum_dec7  : decodeLinkedAt midCksumImageChunks.flatten 7  = some (.base (.movRR .r10 .rdx), 10) := by decide
private theorem midCksum_dec10 : decodeLinkedAt midCksumImageChunks.flatten 10 = some (.base (.movRR .rdi .r8), 13) := by decide
private theorem midCksum_dec13 : decodeLinkedAt midCksumImageChunks.flatten 13 = some (.base (.movRR .rsi .r9), 16) := by decide
private theorem midCksum_dec16 : decodeLinkedAt midCksumImageChunks.flatten 16 = some (.base (.movRR .rdx .r10), 19) := by decide
private theorem midCksum_dec19 : decodeLinkedAt midCksumImageChunks.flatten 19 = some (.callRel32 (BitVec.ofNat 32 (128 - 24)), 24) := by decide
private theorem midCksum_dec24 : decodeLinkedAt midCksumImageChunks.flatten 24 = some (.base (.movRR .r11 .rax), 27) := by decide
private theorem midCksum_dec27 : decodeLinkedAt midCksumImageChunks.flatten 27 = some (.base (.movRR .rax .r11), 30) := by decide
private theorem midCksum_dec30 : decodeLinkedAt midCksumImageChunks.flatten 30 = some (.base (.popReg .rbx), 31) := by decide
private theorem midCksum_dec31 : decodeLinkedAt midCksumImageChunks.flatten 31 = some (.base .ret, 32) := by decide

/-- Lifted regalloc-ABI `RALinkedCallee` for `midCksum` calling `rfc1071_cksum_u8`. -/
noncomputable def midCksumRACallee (targetOff : Nat) : RALinkedCallee :=
  mkRegAllocCallee midCksumHash 3 targetOff
    midCksumProg midCksumPlan (midCksumCallees.map InclusiveCallee.callee) midCksumImageChunks
    midCksumPre midCksum_arity_ok (fun lc hlc => by
      rcases List.mem_map.mp hlc with ⟨ic, hic, rfl⟩
      exact (midCksum_callees_iface ic hic).iface)

theorem midCksum_satisfies_interface (targetOff : Nat) :
    CalleeInterfaceHolds (midCksumRACallee targetOff) :=
  regallocCallee_satisfies_interface midCksumHash 3 targetOff
    midCksumProg midCksumPlan (midCksumCallees.map InclusiveCallee.callee) midCksumImageChunks
    midCksumPre [] midCksum_arity_ok midCksum_validated midCksum_safe (SWPreMapSound.nil _)
    (fun lc hlc => by
      rcases List.mem_map.mp hlc with ⟨ic, hic, rfl⟩
      exact (midCksum_callees_iface ic hic).iface)

/-- Symbolic inclusive native-instruction upper bound for `midCksum`:
`mid_insns (11) + callCost (1) + rfc1071LinearFuel len`. -/
def midCksumInclusiveBound (_ : BitVec 64) (rsi : BitVec 64) (_ _ : BitVec 64) (_ : Mem) : Nat :=
  wrapperNonCallInsns + (callInstructionCost + X86_64CksumSem.rfc1071LinearFuel rsi.toNat)

/-- Placed `InclusiveCallee` for `midCksum` (`mid -> rfc1071_cksum_u8`), with concrete
instruction-derived inclusive observer `execRALinkedInclusiveInsnsFn`! -/
noncomputable def midCksumInclusiveCallee (targetOff : Nat) : InclusiveCallee where
  callee := midCksumRACallee targetOff
  inclusiveInsnsFn := execRALinkedInclusiveInsnsFn midCksumCallees midCksum_callees_iface 16
  inclusiveBoundFn := midCksumInclusiveBound

theorem midCksum_inclusive_interface (targetOff : Nat) :
    InclusiveCalleeInterface (midCksumInclusiveCallee targetOff) := by
  have hdet : ∀ init writable f1 f2 n1 n2,
      execRALinkedInclusiveInsnsFn midCksumCallees midCksum_callees_iface 16
        (midCksumRACallee targetOff).calleeBytes writable f1 init = some n1 →
      execRALinkedInclusiveInsnsFn midCksumCallees midCksum_callees_iface 16
        (midCksumRACallee targetOff).calleeBytes writable f2 init = some n2 →
      n1 = n2 := by
    intro init writable f1 f2 n1 n2 h1 h2
    simp only [execRALinkedInclusiveInsnsFn] at h1 h2
    cases hr1 : runRALinkedInclusiveDet _ _ _ _ _ _ f1 _ 0 with
    | none => rw [hr1] at h1; cases h1
    | some p1 =>
      cases hr2 : runRALinkedInclusiveDet _ _ _ _ _ _ f2 _ 0 with
      | none => rw [hr2] at h2; cases h2
      | some p2 =>
        rw [hr1] at h1; rw [hr2] at h2
        have hp := runRALinkedInclusiveDet_fuel_det f1 f2 _ 0 p1 p2 hr1 hr2
        subst hp; exact (Option.some.inj h1).symm.trans (Option.some.inj h2)
  refine ⟨midCksum_satisfies_interface targetOff, ?_, hdet⟩
  intro init writable fuel post halign hdisj hpre hex
  have hsafeStmt := checkStoreWorldSafeWithCallees_sound midCksumProg
    ((midCksumCallees.map InclusiveCallee.callee).map RALinkedCallee.toLinkEntry)
    midCksumPre [] midCksum_safe (SWPreMapSound.nil _) init writable hpre
  obtain ⟨steps, postS, hexRA, _, hpost⟩ := validateRALinked_sound midCksumProg midCksumPlan
    (midCksumCallees.map InclusiveCallee.callee) midCksumImageChunks midCksum_validated
    init writable 16 init.mem0 raDefaultHavoc
    ⟨halign, Nat.le_refl _, hdisj, hsafeStmt.2, fun lc hlc => by
      rcases List.mem_map.mp hlc with ⟨ic, hic, rfl⟩
      exact (midCksum_callees_iface ic hic).iface⟩
  obtain ⟨totalInsns, nonCallInsns, callSites, hinc, _, _, hleBnd, hcsBnd, _⟩ :=
    (execRALinkedInclusive_corresponds_to_concrete_exec midCksum_link_wf midCksum_callees_iface).1 hexRA
  obtain ⟨hsteps12, hnc11, cInsns, hcsEq, htotEq, hretLeaf⟩ :=
    wrapper_single_call_structure
      midCksum_dec0 midCksum_dec1 midCksum_dec4 midCksum_dec7 midCksum_dec10 midCksum_dec13
      midCksum_dec16 midCksum_dec19 midCksum_dec24 midCksum_dec27 midCksum_dec30 midCksum_dec31
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl) hinc hpost.1
  have hrunInc : runRALinkedInclusiveDet midCksumImageChunks.flatten midCksumCallees midCksum_callees_iface
      init.readable writable raDefaultHavoc steps (mkInitialRAState init 16 init.mem0) 0 =
      some (postS, totalInsns) := by
    simpa using execRALinkedInclusive_to_runInclusiveDet midCksum_link_wf midCksum_callees_iface hinc hpost.1 0
  -- Connect arbitrary succeeding `fuel` from `hex` to `steps` via deterministic fuel monotonicity!
  have hrunFuel : ∃ sF, runRALinkedDet midCksumImageChunks.flatten
      (midCksumCallees.map InclusiveCallee.callee)
      (fun lc hlc => by rcases List.mem_map.mp hlc with ⟨ic, hic, rfl⟩; exact (midCksum_callees_iface ic hic).iface)
      init.readable writable raDefaultHavoc fuel (mkInitialRAState init 16 init.mem0) = some sF := by
    change Option.map (X86_64RegAllocLinkedSem.raPostToMemPost init 16)
        (runRALinkedDet midCksumImageChunks.flatten (midCksumCallees.map InclusiveCallee.callee)
          (fun lc hlc => by rcases List.mem_map.mp hlc with ⟨ic, hic, rfl⟩; exact (midCksum_callees_iface ic hic).iface)
          init.readable writable raDefaultHavoc fuel (mkInitialRAState init 16 init.mem0)) = some post at hex
    cases hr : runRALinkedDet midCksumImageChunks.flatten (midCksumCallees.map InclusiveCallee.callee)
        (fun lc hlc => by rcases List.mem_map.mp hlc with ⟨ic, hic, rfl⟩; exact (midCksum_callees_iface ic hic).iface)
        init.readable writable raDefaultHavoc fuel (mkInitialRAState init 16 init.mem0) with
    | none => rw [hr] at hex; cases hex
    | some sF => exact ⟨sF, rfl⟩
  -- Since `runRALinkedInclusiveDet` halts at `steps = 12`, any `fuel` with `runRALinkedDet fuel = some _` has `fuel ≥ 12`!
  have hfuelGe : steps ≤ fuel := by
    obtain ⟨sF, hsF⟩ := hrunFuel
    have hge : ∀ {k : Nat} {a b : RALinkedState} (e : ExecRALinked midCksumImageChunks.flatten
        (midCksumCallees.map InclusiveCallee.callee) init.readable writable raDefaultHavoc k a b)
        (hb : b.halted = true) (f : Nat) (q : RALinkedState),
        runRALinkedDet midCksumImageChunks.flatten (midCksumCallees.map InclusiveCallee.callee)
          (fun lc hlc => by rcases List.mem_map.mp hlc with ⟨ic, hic, rfl⟩; exact (midCksum_callees_iface ic hic).iface)
          init.readable writable raDefaultHavoc f a = some q → k ≤ f := by
      intro k a b e hb
      induction e with
      | refl _ => intro f _ _; exact Nat.zero_le f
      | @step k' x y z hs _ ih =>
        intro f q hrf
        have hrunX : x.halted = false := by cases hs <;> assumption
        cases f with
        | zero => simp [runRALinkedDet, hrunX] at hrf
        | succ f' =>
          simp only [runRALinkedDet, hrunX, Bool.false_eq_true, ↓reduceIte] at hrf
          have hdetX : stepRALinkedDet midCksumImageChunks.flatten (midCksumCallees.map InclusiveCallee.callee)
              (fun lc hlc => by rcases List.mem_map.mp hlc with ⟨ic, hic, rfl⟩; exact (midCksum_callees_iface ic hic).iface)
              init.readable writable raDefaultHavoc x = some y :=
            (stepRALinked_eq_stepDet_bridge midCksum_link_wf
              (fun lc hlc => by rcases List.mem_map.mp hlc with ⟨ic, hic, rfl⟩; exact (midCksum_callees_iface ic hic).iface)
              hs).2
          rw [hdetX] at hrf
          exact Nat.succ_le_succ (ih hb f' q hrf)
    exact hge hexRA hpost.1 fuel sF hsF
  -- Fuel monotonicity of `runRALinkedInclusiveDet` lifts `steps` to `fuel`:
  have hmono : ∀ (f1 f2 : Nat) (st : RALinkedState) (acc : Nat) (res : RALinkedState × Nat),
      f1 ≤ f2 →
      runRALinkedInclusiveDet midCksumImageChunks.flatten midCksumCallees midCksum_callees_iface
        init.readable writable raDefaultHavoc f1 st acc = some res →
      runRALinkedInclusiveDet midCksumImageChunks.flatten midCksumCallees midCksum_callees_iface
        init.readable writable raDefaultHavoc f2 st acc = some res := by
    intro f1
    induction f1 with
    | zero =>
      intro f2 st acc res _ h1
      simp only [runRALinkedInclusiveDet] at h1
      cases hh : st.halted with
      | false => rw [hh] at h1; simp at h1
      | true =>
        rw [hh] at h1; simp only [↓reduceIte, Option.some.injEq] at h1; subst h1
        cases f2 <;> simp [runRALinkedInclusiveDet, hh]
    | succ f1 ih =>
      intro f2 st acc res hle h1
      cases f2 with
      | zero => omega
      | succ f2 =>
        simp only [runRALinkedInclusiveDet] at h1 ⊢
        cases hh : st.halted with
        | true => simpa [hh] using h1
        | false =>
          simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          cases hsd : stepRALinkedInclusiveDet midCksumImageChunks.flatten midCksumCallees
              midCksum_callees_iface init.readable writable raDefaultHavoc st with
          | none => rw [hsd] at h1; cases h1
          | some p =>
            rcases p with ⟨st', cost⟩
            rw [hsd] at h1; dsimp only at h1 ⊢
            exact ih f2 st' (acc + cost) res (by omega) h1
  have hrunFuelInc := hmono steps fuel _ 0 _ hfuelGe hrunInc
  refine ⟨totalInsns, ?_, ?_, ?_⟩
  · simp only [midCksumInclusiveCallee, execRALinkedInclusiveInsnsFn, midCksumRACallee, mkRegAllocCallee]
    rw [hrunFuelInc]; rfl
  · unfold retInstructionCost wrapperNonCallInsns at *; omega
  · rw [hnc11, hcsEq] at hleBnd
    simp only [sumCallSiteBounds, List.foldr_cons, List.foldr_nil, Nat.add_zero] at hleBnd
    simpa [midCksumInclusiveCallee, midCksumInclusiveBound, rfc1071InclusiveCallee,
      rfc1071CksumU8Contract] using hleBnd

/-! ### 4.2 Outer Caller (`outerCksum`): `outer -> mid -> rfc1071_cksum_u8` -/

def outerCksumProg : StoreWorldProg where
  numSlots := 5
  frameBytes := 40
  retSlot := 4
  body := .callSW 4 0 midCksumHash [0, 1, 2]

def outerCksumPre : StoreWorldEntryPre where
  readableSlices := [(0, 1, 2 ^ 30 - 1)]
  argBounds := [(2, 0, 2 ^ 32 - 1)]
  hasWorldToken := false

def outerCksumPlan : RALinkedPlan where
  numSlots := 5
  argCount := 3
  slotLocs := [.reg .r8, .reg .r9, .reg .r10, .const 0#64, .reg .r11]
  savedRegs := [.rbx]
  frameBytes := 0

noncomputable def outerCksumCallees : List InclusiveCallee :=
  [midCksumInclusiveCallee 128]

def outerCksumSWPreMap : List (Nat × StoreWorldEntryPre) :=
  [(0, midCksumPre)]

noncomputable def outerCksumImageChunks : List (List UInt8) :=
  emitRALinkedImageChunks outerCksumProg outerCksumPlan (outerCksumCallees.map InclusiveCallee.callee)

set_option maxRecDepth 8192 in
theorem outerCksum_validated :
    validateRALinked outerCksumProg outerCksumPlan
      (outerCksumCallees.map InclusiveCallee.callee) outerCksumImageChunks = true := rfl

theorem outerCksum_safe :
    checkStoreWorldSafeWithCallees outerCksumProg
      ((outerCksumCallees.map InclusiveCallee.callee).map RALinkedCallee.toLinkEntry)
      outerCksumPre outerCksumSWPreMap = true := rfl

theorem outerCksum_static_stack :
    raStaticStackBound outerCksumPlan outerCksumProg
      ((outerCksumCallees.map InclusiveCallee.callee).map RALinkedCallee.toLinkEntry) = 32 := rfl

private theorem outerCksum_link_wf :
    linkTableWellFormed ((outerCksumCallees.map InclusiveCallee.callee).map RALinkedCallee.toLinkEntry) = true := rfl

private theorem outerCksum_callees_iface :
    ∀ ic ∈ outerCksumCallees, InclusiveCalleeInterface ic := by
  intro ic hic
  rcases List.mem_singleton.mp hic with rfl
  exact midCksum_inclusive_interface 128

private theorem outerCksum_swPreMap_sound :
    SWPreMapSound ((outerCksumCallees.map InclusiveCallee.callee).map RALinkedCallee.toLinkEntry)
      outerCksumSWPreMap :=
  SWPreMapSound.cons (idx := 0) (cpre := midCksumPre)
    (e := (midCksumRACallee 128).toLinkEntry)
    rfl (fun _ _ _ _ _ _ _ h => h) (SWPreMapSound.nil _)

/-- Exact 32-byte caller prefix shared verbatim by `outerCksum` and `midCksum`. -/
private def wrapperPrefix32 : List UInt8 :=
  (midCksumImageChunks.flatten).take 32

private theorem outerCksum_hasBytes_of_prefix (pc : Nat) (inst : LinkedX86Inst)
    (hwf : X86_64RegAllocLinkedSem.wfLinkedInst inst)
    (hlen : pc + (encodeLinkedInst inst).length ≤ 32)
    (hb : hasBytesAt wrapperPrefix32 pc (encodeLinkedInst inst)) :
    decodeLinkedAt outerCksumImageChunks.flatten pc =
      some (inst, pc + (encodeLinkedInst inst).length) := by
  have htake : (outerCksumImageChunks.flatten).take 32 = wrapperPrefix32 := rfl
  have hplen : wrapperPrefix32.length = 32 := by decide
  have hba : hasBytesAt outerCksumImageChunks.flatten pc (encodeLinkedInst inst) := by
    unfold hasBytesAt at hb ⊢
    have hsplit : outerCksumImageChunks.flatten =
        wrapperPrefix32 ++ outerCksumImageChunks.flatten.drop 32 := by
      rw [← htake]; exact (List.take_append_drop 32 _).symm
    conv => lhs; rw [hsplit]
    rw [List.drop_append_of_le_length (by omega)]
    rw [hb, List.append_assoc]
    congr 1
    conv => rhs; rw [hsplit]
    rw [List.drop_append_of_le_length (by omega)]
  exact X86_64RegAllocLinkedSem.decodeLinkedAt_of_hasBytesAt
    outerCksumImageChunks.flatten pc inst hwf hba

private theorem outerCksum_dec0  : decodeLinkedAt outerCksumImageChunks.flatten 0  = some (.base (.pushReg .rbx), 1) :=
  outerCksum_hasBytes_of_prefix 0 (.base (.pushReg .rbx)) trivial (by decide) rfl
private theorem outerCksum_dec1  : decodeLinkedAt outerCksumImageChunks.flatten 1  = some (.base (.movRR .r8 .rdi), 4) :=
  outerCksum_hasBytes_of_prefix 1 (.base (.movRR .r8 .rdi)) trivial (by decide) rfl
private theorem outerCksum_dec4  : decodeLinkedAt outerCksumImageChunks.flatten 4  = some (.base (.movRR .r9 .rsi), 7) :=
  outerCksum_hasBytes_of_prefix 4 (.base (.movRR .r9 .rsi)) trivial (by decide) rfl
private theorem outerCksum_dec7  : decodeLinkedAt outerCksumImageChunks.flatten 7  = some (.base (.movRR .r10 .rdx), 10) :=
  outerCksum_hasBytes_of_prefix 7 (.base (.movRR .r10 .rdx)) trivial (by decide) rfl
private theorem outerCksum_dec10 : decodeLinkedAt outerCksumImageChunks.flatten 10 = some (.base (.movRR .rdi .r8), 13) :=
  outerCksum_hasBytes_of_prefix 10 (.base (.movRR .rdi .r8)) trivial (by decide) rfl
private theorem outerCksum_dec13 : decodeLinkedAt outerCksumImageChunks.flatten 13 = some (.base (.movRR .rsi .r9), 16) :=
  outerCksum_hasBytes_of_prefix 13 (.base (.movRR .rsi .r9)) trivial (by decide) rfl
private theorem outerCksum_dec16 : decodeLinkedAt outerCksumImageChunks.flatten 16 = some (.base (.movRR .rdx .r10), 19) :=
  outerCksum_hasBytes_of_prefix 16 (.base (.movRR .rdx .r10)) trivial (by decide) rfl
private theorem outerCksum_dec19 : decodeLinkedAt outerCksumImageChunks.flatten 19 = some (.callRel32 (BitVec.ofNat 32 (128 - 24)), 24) :=
  outerCksum_hasBytes_of_prefix 19 (.callRel32 (BitVec.ofNat 32 (128 - 24))) trivial (by decide) rfl
private theorem outerCksum_dec24 : decodeLinkedAt outerCksumImageChunks.flatten 24 = some (.base (.movRR .r11 .rax), 27) :=
  outerCksum_hasBytes_of_prefix 24 (.base (.movRR .r11 .rax)) trivial (by decide) rfl
private theorem outerCksum_dec27 : decodeLinkedAt outerCksumImageChunks.flatten 27 = some (.base (.movRR .rax .r11), 30) :=
  outerCksum_hasBytes_of_prefix 27 (.base (.movRR .rax .r11)) trivial (by decide) rfl
private theorem outerCksum_dec30 : decodeLinkedAt outerCksumImageChunks.flatten 30 = some (.base (.popReg .rbx), 31) :=
  outerCksum_hasBytes_of_prefix 30 (.base (.popReg .rbx)) trivial (by decide) rfl
private theorem outerCksum_dec31 : decodeLinkedAt outerCksumImageChunks.flatten 31 = some (.base .ret, 32) :=
  outerCksum_hasBytes_of_prefix 31 (.base .ret) trivial (by decide) rfl

/-- **Concrete 2-Level Nested Caller Theorem (`nested_caller_inclusive_bound`)**:
Proves directly as an instance of `execRALinkedInclusive_corresponds_to_concrete_exec` that the
validated 2-level nested caller `outerCksum -> midCksum -> rfc1071_cksum_u8` executes in
`totalNativeInsns` native x86-64 instructions bounded by:
`outer_insns (11) + 1 + (mid_insns (11) + 1 + rfc1071LinearFuel init.rsi.toNat)`
with arbitrary initial stack memory `stackMem0 : Mem`, universal post-call `havoc`, and
concrete peak stack `≤ 32 B`! -/
theorem nested_caller_inclusive_bound
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 32 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat outerCksumPre init writable) :
    ∃ (outerSteps totalNativeInsns outerNonCallInsns : Nat)
      (callSites : List ExecutedCallSite) (post : RALinkedState),
      ExecRALinkedInclusive outerCksumImageChunks.flatten outerCksumCallees
        init.readable writable havoc
        outerSteps totalNativeInsns outerNonCallInsns callSites
        (mkInitialRAState init stackLimit stackMem0) post ∧
      outerSteps = 12 ∧
      outerNonCallInsns = wrapperNonCallInsns ∧
      totalNativeInsns ≤
        wrapperNonCallInsns + 1 +
          (wrapperNonCallInsns + 1 + X86_64CksumSem.rfc1071LinearFuel init.rsi.toNat) ∧
      LinkedPost outerCksumProg outerCksumPlan
        (outerCksumCallees.map InclusiveCallee.callee) init writable stackLimit post := by
  have hsafeStmt := checkStoreWorldSafeWithCallees_sound outerCksumProg
    ((outerCksumCallees.map InclusiveCallee.callee).map RALinkedCallee.toLinkEntry)
    outerCksumPre outerCksumSWPreMap outerCksum_safe outerCksum_swPreMap_sound init writable hpre
  obtain ⟨steps, post, hexRA, _, hpost⟩ := validateRALinked_sound outerCksumProg outerCksumPlan
    (outerCksumCallees.map InclusiveCallee.callee) outerCksumImageChunks outerCksum_validated
    init writable stackLimit stackMem0 havoc
    ⟨halign, hstack, hdisj, hsafeStmt.2, fun lc hlc => by
      rcases List.mem_map.mp hlc with ⟨ic, hic, rfl⟩
      exact (outerCksum_callees_iface ic hic).iface⟩
  obtain ⟨totalInsns, nonCallInsns, callSites, hinc, _, _, hleBnd, _, _⟩ :=
    (execRALinkedInclusive_corresponds_to_concrete_exec outerCksum_link_wf outerCksum_callees_iface).1 hexRA
  obtain ⟨hsteps12, hnc11, cInsns, hcsEq, _, _⟩ :=
    wrapper_single_call_structure
      outerCksum_dec0 outerCksum_dec1 outerCksum_dec4 outerCksum_dec7 outerCksum_dec10 outerCksum_dec13
      outerCksum_dec16 outerCksum_dec19 outerCksum_dec24 outerCksum_dec27 outerCksum_dec30 outerCksum_dec31
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl) hinc hpost.1
  rw [hnc11, hcsEq] at hleBnd
  simp only [sumCallSiteBounds, List.foldr_cons, List.foldr_nil, Nat.add_zero,
    midCksumInclusiveCallee, midCksumInclusiveBound, callInstructionCost] at hleBnd
  exact ⟨steps, totalInsns, nonCallInsns, callSites, post, hinc, hsteps12, hnc11, by omega, hpost⟩

/-! ### 4.3 Negative Control: Raw Outer `ExecRALinked` Step Count Strictly Undercounts! -/

private theorem sumCallSiteActual_cons (cs : ExecutedCallSite) (rest : List ExecutedCallSite) :
    sumCallSiteActual (cs :: rest) = (1 + cs.childInsns) + sumCallSiteActual rest := rfl

private theorem sumCallSiteActual_ge_length (sites : List ExecutedCallSite) :
    sites.length ≤ sumCallSiteActual sites := by
  induction sites with
  | nil => exact Nat.le_refl 0
  | cons cs rest ih =>
    rw [List.length_cons, sumCallSiteActual_cons]
    omega

private theorem sumCallSiteActual_gt_length_of_pos (sites : List ExecutedCallSite)
    (hne : ∃ cs ∈ sites, 0 < cs.childInsns) :
    sites.length < sumCallSiteActual sites := by
  induction sites with
  | nil => rcases hne with ⟨_, hm, _⟩; cases hm
  | cons cs rest ih =>
    rw [List.length_cons, sumCallSiteActual_cons]
    have hrest := sumCallSiteActual_ge_length rest
    rcases hne with ⟨c, hc, hpos⟩
    rcases List.mem_cons.mp hc with rfl | hmemR
    · omega
    · have hgt := ih ⟨c, hmemR, hpos⟩
      omega

/-- **Fail-Closed Negative Control (`neg_outer_steps_undercounts_nested_call`)**:
For ANY `ExecRALinkedInclusive` run in which at least one invoked callee executes `> 0` body
instructions (hence `childInsns = bodyInsns + retInstructionCost ≥ 2 > 0`, and in fact even for
any returning callee `childInsns ≥ 1 > 0`), the raw outer `ExecRALinked` step count `outerSteps`
**STRICTLY UNDERCOUNTS** the true inclusive native-instruction count `totalNativeInsns`
(`outerSteps < totalNativeInsns`)! -/
theorem neg_outer_steps_undercounts_nested_call
    {image : List UInt8} {callees : List InclusiveCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {outerSteps totalNativeInsns outerNonCallInsns : Nat}
    {callSites : List ExecutedCallSite} {s0 s1 : RALinkedState}
    (hex : ExecRALinkedInclusive image callees readable writable havoc
      outerSteps totalNativeInsns outerNonCallInsns callSites s0 s1)
    (hcalled : ∃ cs ∈ callSites, 0 < cs.childInsns) :
    outerSteps < totalNativeInsns := by
  obtain ⟨ho, ht, _, _⟩ := execRALinkedInclusive_exact_decomposition hex
  have hgt := sumCallSiteActual_gt_length_of_pos callSites hcalled
  omega

/-- Concrete nested-call negative control corollary on `outerCksum -> midCksum -> rfc1071_cksum_u8`:
raw outer `ExecRALinked` step count (`12`) strictly undercounts `totalNativeInsns`! -/
theorem neg_nested_caller_outer_steps_undercounts
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 32 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat outerCksumPre init writable) :
    ∃ (outerSteps totalNativeInsns outerNonCallInsns : Nat)
      (callSites : List ExecutedCallSite) (post : RALinkedState),
      ExecRALinkedInclusive outerCksumImageChunks.flatten outerCksumCallees
        init.readable writable havoc
        outerSteps totalNativeInsns outerNonCallInsns callSites
        (mkInitialRAState init stackLimit stackMem0) post ∧
      outerSteps = 12 ∧
      outerSteps < totalNativeInsns := by
  obtain ⟨o, t, nc, cs, post, hinc, ho12, _, _, hpost⟩ :=
    nested_caller_inclusive_bound init writable stackLimit stackMem0 havoc halign hstack hdisj hpre
  obtain ⟨_, _, cInsns, hcsEq, _, hret⟩ :=
    wrapper_single_call_structure
      outerCksum_dec0 outerCksum_dec1 outerCksum_dec4 outerCksum_dec7 outerCksum_dec10 outerCksum_dec13
      outerCksum_dec16 outerCksum_dec19 outerCksum_dec24 outerCksum_dec27 outerCksum_dec30 outerCksum_dec31
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl) hinc hpost.1
  have hcalled : ∃ c ∈ cs, 0 < c.childInsns := by
    rw [hcsEq]
    refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    show 0 < cInsns
    unfold retInstructionCost at hret; omega
  exact ⟨o, t, nc, cs, post, hinc, ho12, neg_outer_steps_undercounts_nested_call hinc hcalled⟩

end X86_64InclusiveAccounting

#print axioms X86_64InclusiveAccounting.execRALinkedInclusive_trans
#print axioms X86_64InclusiveAccounting.execRALinkedInclusive_exact_decomposition
#print axioms X86_64InclusiveAccounting.execRALinkedInclusive_charges_call_child_ret
#print axioms X86_64InclusiveAccounting.execRALinkedInclusive_corresponds_to_concrete_exec
#print axioms X86_64InclusiveAccounting.fnv1a_inclusive_interface
#print axioms X86_64InclusiveAccounting.bytesEq_inclusive_interface
#print axioms X86_64InclusiveAccounting.rfc1071_inclusive_interface
#print axioms X86_64InclusiveAccounting.respIndex_inclusive_interface
#print axioms X86_64InclusiveAccounting.k1Base_inclusive_interface
#print axioms X86_64InclusiveAccounting.k1Fast_inclusive_interface
#print axioms X86_64InclusiveAccounting.k1Avx2_inclusive_interface
#print axioms X86_64InclusiveAccounting.builtinInclusiveInterface
#print axioms X86_64InclusiveAccounting.midCksum_inclusive_interface
#print axioms X86_64InclusiveAccounting.nested_caller_inclusive_bound
#print axioms X86_64InclusiveAccounting.neg_outer_steps_undercounts_nested_call
#print axioms X86_64InclusiveAccounting.neg_nested_caller_outer_steps_undercounts
