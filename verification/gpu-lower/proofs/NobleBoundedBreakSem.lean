/-
  NobleBoundedBreakSem.lean
  =========================
  Wave 16 Finding #3: Bounded Early-Exit `break_if` in `StoreWorld` SSA IR,
  Register-Allocating Lowering, & Pure Lean 4.35 Companion Proof.

  Strictly read-only imports `X86_64StoreWorldSem` and `X86_64RegAllocLinkedSem`
  (zero modifications to SHA-pinned base semantics modules!).

  Provides:
    1. `LoopCtrl` (`.cont | .brk`), `SWBreakStmt` (extending `StoreWorldStmt` with
       `.breakIf condSlot`), `SWBreakProg`, `evalSWBreakStmt`, `evalSWBreakForIter`,
       `evalSWBreakProg`, `SWBreakStmtSafe`, embedding `ofStoreWorldStmt`,
       frame preservation (`evalSWBreakStmt_frame_preserved`), and unwritten-slot
       preservation (`evalSWBreakStmt_preserves_unwritten`).
    2. General Bounded-Termination & Early-Exit Metatheorems:
       - `evalSWBreakForIters_le_bound`: executed iterations strictly `≤` loop bound
         (100% bounded termination; zero unbounded `while` divergence!).
       - `evalSWBreakForIters_lt_when_break`: early exit terminates strictly before
         the full loop bound whenever `break_if` fires prior to the final iteration!
       - `forLoop_breakIf_eq_guarded_skip_tail`: exact semantic equivalence between
         a `for` loop with `break_if` and a pure `StoreWorldStmt` guarded skip-tail
         `for` loop (`guardSkipTail`).
    3. Independent Single-Pass `ExecRALinked` Register-Allocation Validator
       (`validateRABreakLinkedStmt`, `validateRABreakLinked`) & General Soundness
       (`validateRABreakLinked_sound`) over arbitrary `(stackMem0 : Mem)` and
       `X86_64RegAllocLinkedSem.ExecRALinked`.
    4. Concrete End-to-End Hardware Machine-Byte Proof on the 703-byte
       12-Byte Relative-Link BST Lookup kernel (`bst_lookup_relptr_break`, compiled via
       `noble-lower compile-store-world-regalloc --canonical-linked-pcc`):
       - `bstBreak_validated`, `bstBreak_safe`, `bstBreak_static_stack`
       - `bstBreak_regalloc_pcc_sound`, `bstBreak_regalloc_pcc_nonvacuous`
       - `neg_bstBreak_1bit_code_tamper_rejected`

  Verification Discipline:
    - Pure Lean 4.35 kernel proofs (`0 sorryAx`, `0 native_decide`, `0 bv_decide`).
    - Exported axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
    - Triple-kernel verified under `nanoda_bin` (strict 8 MiB stack),
      `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh --from-export`.
-/

import X86_64StoreWorldSem
import X86_64RegAllocLinkedSem

namespace NobleBoundedBreakSem

open NobleMemSem (Mem MemRange memFramePreserved inAnyRangeSpanB inRangeSpanB inRange
  readU8Bv readU16 readU32 readU64 writeU8Bv writeU16 writeU32 writeU64)
open X86_64MemSem (MemAbiInitState)
open X86_64CallLinkSem (ScalarBinOp LoadWidth evalScalarBinOp evalArgAt readLoadWidth
  LinkEntry StackMemDisjoint stackRange hasBytesAt ScanResPc CursorMatches
  consumeBytes consumeBytesAt isEmptyChunks addUniqueNat SlotEnv updateSlot initSlotEnv
  binOpCoreSteps)
open X86_64StoreWorldSem (StoreWidth MemRegionClass StoreWorldStmt World
  evalStoreWorldStmt evalSWForIter SWStmtSafe readLoadWidthBE writeStoreWidth
  writeStoreWidthBE writeStoreWidth_preserves_frame writeStoreWidthBE_preserves_frame)
open X86_64RegAllocSem (Gpr RegFile X86Flags CondCode AluOp ShiftOp X86Inst
  updateReg updateReg_eq updateReg_ne readMem64Le writeMem64Le
  readMem64Le_writeMem64Le_eq writeMem64Le_outside readMem64Le_writeMem64Le_disjoint
  readMem64Le_congr rangesDisjoint encodeInst evalAluOp evalShiftOp evalCond
  flagsOfSub flagsOfTest u32ToLeBytes leBytesToU32 applyRel32 listNoDup)
open X86_64RegAllocLinkedSem (inAddrRange inStackRegion inStackRegionB inStackRegionB_iff
  mkUnifiedMem unifiedToHeapMem mkUnifiedMem_outside mkUnifiedMem_retAddr
  readMem64Le_eq_readU64 writeMem64Le_eq_writeU64
  unifiedToHeapMem_eq_spec readLoadWidth_congr_outside_stack writeStoreWidth_unified_step
  LinkedX86Inst SubWidth encodeLinkedInst wfLinkedInst decodeLinkedAt decodeLinkedAt_of_hasBytesAt
  RALinkedState RALinkedCallee RAHavoc stepRANonCall StepRALinked ExecRALinked
  RALinkedSlotLoc RALinkedPlan raPlanCallerStack wfRALinkedSlotLoc isSavedAllocGpr
  listInterNat listSubsetNat evictSameLoc ReadRel32Res ScanValRes popOneByte readRel32At
  emitMovImmInsts loadSpillInst storeSpillInst subRspInst addRspInst
  loadLocToRegInsts storeRegToLocInsts binOpCoreInsts loadMemCoreInst storeMemCoreInst
  raArgGprs consumeLinkedInsts validatePrologueArgs prologueSaveInsts epilogueRestoreInsts
  raTestInsts initRegVal mkInitialRAState RAStateRel)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ============================================================================
    SECTION 1: `SWBreakStmt`, `LoopCtrl`, Reference Semantics, Safety & Frame
    ============================================================================ -/

/-- Bounded loop control flow returned by evaluating an `SWBreakStmt`. -/
inductive LoopCtrl where
  | cont
  | brk
  deriving DecidableEq, Repr

/-- Stateful `StoreWorld` SSA statement AST extended with bounded early-exit `.breakIf`.
Mirrors `noble_ssa::nssa_store_world_ir::StoreWorldStmt` (all 13 constructors). -/
inductive SWBreakStmt where
  | nop
  | setConst (dst : Nat) (imm : BitVec 64)
  | copy     (dst src : Nat)
  | binOp    (op : ScalarBinOp) (dst lhs rhs : Nat)
  | load     (rc : MemRegionClass) (width : LoadWidth) (dst base idx : Nat)
  | loadBE   (rc : MemRegionClass) (width : LoadWidth) (dst base idx : Nat)
  | store    (rc : MemRegionClass) (width : StoreWidth) (base idx val : Nat)
  | storeBE  (rc : MemRegionClass) (width : StoreWidth) (base idx val : Nat)
  | call     (dst calleeIdx : Nat) (calleeHash : String) (args : List Nat)
  | callSW   (dst calleeIdx : Nat) (calleeHash : String) (args : List Nat)
  | ifNz     (cond : Nat) (thenBody elseBody : SWBreakStmt)
  | forLoop  (countSlot iterSlot : Nat) (body : SWBreakStmt)
  | breakIf  (condSlot : Nat)
  | pair     (s1 s2 : SWBreakStmt)
  deriving DecidableEq, Repr

/-- Complete `StoreWorld` program with bounded early-exit `break_if`. -/
structure SWBreakProg where
  numSlots   : Nat
  frameBytes : Nat
  retSlot    : Nat
  body       : SWBreakStmt
  deriving DecidableEq, Repr

/-- Faithful embedding of any legacy `X86_64StoreWorldSem.StoreWorldStmt` into `SWBreakStmt`. -/
def ofStoreWorldStmt : StoreWorldStmt → SWBreakStmt
  | .nop => .nop
  | .setConst dst imm => .setConst dst imm
  | .copy dst src => .copy dst src
  | .binOp op dst lhs rhs => .binOp op dst lhs rhs
  | .load rc lw dst base idx => .load rc lw dst base idx
  | .loadBE rc lw dst base idx => .loadBE rc lw dst base idx
  | .store rc sw base idx val => .store rc sw base idx val
  | .storeBE rc sw base idx val => .storeBE rc sw base idx val
  | .call dst idx h args => .call dst idx h args
  | .callSW dst idx h args => .callSW dst idx h args
  | .ifNz c t e => .ifNz c (ofStoreWorldStmt t) (ofStoreWorldStmt e)
  | .forLoop cnt it b => .forLoop cnt it (ofStoreWorldStmt b)
  | .pair a b => .pair (ofStoreWorldStmt a) (ofStoreWorldStmt b)

/-- Syntactic check that `slot` is never written by `stmt`. -/
def swBreakSlotNotWritten (slot : Nat) : SWBreakStmt → Bool
  | .nop | .store _ _ _ _ _ | .storeBE _ _ _ _ _ | .breakIf _ => true
  | .setConst dst _ | .copy dst _ | .binOp _ dst _ _
  | .load _ _ dst _ _ | .loadBE _ _ dst _ _
  | .call dst _ _ _ | .callSW dst _ _ _ => dst != slot
  | .ifNz _ t e => swBreakSlotNotWritten slot t && swBreakSlotNotWritten slot e
  | .forLoop _ it b => (it != slot) && swBreakSlotNotWritten slot b
  | .pair a b => swBreakSlotNotWritten slot a && swBreakSlotNotWritten slot b

/-- Syntactic check that `stmt` contains no `forLoop` (used for inner loop-body equivalence). -/
def swBreakNoForLoop : SWBreakStmt → Bool
  | .forLoop _ _ _ => false
  | .ifNz _ t e => swBreakNoForLoop t && swBreakNoForLoop e
  | .pair a b => swBreakNoForLoop a && swBreakNoForLoop b
  | _ => true

/-- Structural-recursion bounded early-exit loop iterator core (`evalSWBreakForIterCore`). -/
def evalSWBreakForIterCore
    (stepFn : BitVec 64 → SlotEnv → World → SlotEnv × World × LoopCtrl) :
    Nat → Nat → SlotEnv → World → SlotEnv × World
  | _, 0, env, w => (env, w)
  | base, k + 1, env, w =>
    let (env1, w1, ctrl) := stepFn (BitVec.ofNat 64 base) env w
    match ctrl with
    | .brk => (env1, w1)
    | .cont => evalSWBreakForIterCore stepFn (base + 1) k env1 w1

/-- Pure structural-recursion evaluator for `SWBreakStmt` (exiting ONLY the innermost enclosing
`forLoop` on `.brk`, leaving `iterSlot` at the breaking iteration index — bit-for-bit aligned
with `eval_store_world_ssa` and x86-64 `test + jnz loop_exit`). -/
def evalSWBreakStmt (linkTable : List LinkEntry) :
    SWBreakStmt → SlotEnv → World → (SlotEnv × World × LoopCtrl)
  | .nop, env, w => (env, w, .cont)
  | .setConst dst imm, env, w => (updateSlot env dst imm, w, .cont)
  | .copy dst src, env, w => (updateSlot env dst (env src), w, .cont)
  | .binOp op dst lhs rhs, env, w =>
    (updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs)), w, .cont)
  | .load _ lw dst base idx, env, w =>
    (updateSlot env dst (readLoadWidth w.mem (env base + env idx) lw), w, .cont)
  | .loadBE _ lw dst base idx, env, w =>
    (updateSlot env dst (readLoadWidthBE w.mem (env base + env idx) lw), w, .cont)
  | .store _ sw base idx val, env, w =>
    (env, { mem := writeStoreWidth w.mem (env base + env idx) sw (env val) }, .cont)
  | .storeBE _ sw base idx val, env, w =>
    (env, { mem := writeStoreWidthBE w.mem (env base + env idx) sw (env val) }, .cont)
  | .call dst calleeIdx _ args, env, w
  | .callSW dst calleeIdx _ args, env, w =>
    match linkTable[calleeIdx]? with
    | some e =>
      let a0 := evalArgAt env args 0
      let a1 := evalArgAt env args 1
      let a2 := evalArgAt env args 2
      let a3 := evalArgAt env args 3
      (updateSlot env dst (e.contract.specRet a0 a1 a2 a3 w.mem),
       { mem := e.contract.specMem a0 a1 a2 a3 w.mem }, .cont)
    | none => (env, w, .cont)
  | .ifNz cond t e, env, w =>
    if env cond != 0#64 then evalSWBreakStmt linkTable t env w
    else evalSWBreakStmt linkTable e env w
  | .forLoop countSlot iterSlot body, env, w =>
    let env0 := updateSlot env iterSlot 0#64
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1, ctrl) := evalSWBreakStmt linkTable body e w0
      match ctrl with
      | .brk => (e1, w1, .brk)
      | .cont => (updateSlot e1 iterSlot (i + 1#64), w1, .cont)
    let res := evalSWBreakForIterCore stepFn 0 (env countSlot).toNat env0 w
    (res.1, res.2, .cont)
  | .breakIf condSlot, env, w =>
    if env condSlot != 0#64 then (env, w, .brk) else (env, w, .cont)
  | .pair s1 s2, env, w =>
    let (env1, w1, ctrl1) := evalSWBreakStmt linkTable s1 env w
    match ctrl1 with
    | .brk => (env1, w1, .brk)
    | .cont => evalSWBreakStmt linkTable s2 env1 w1

/-- Named loop-iterator evaluator specialized to `evalSWBreakStmt`. -/
abbrev evalSWBreakForIter (linkTable : List LinkEntry) (iterSlot : Nat) (body : SWBreakStmt) :
    Nat → Nat → SlotEnv → World → (SlotEnv × World) :=
  evalSWBreakForIterCore (fun i e w0 =>
    let (e1, w1, ctrl) := evalSWBreakStmt linkTable body e w0
    match ctrl with
    | .brk => (e1, w1, .brk)
    | .cont => (updateSlot e1 iterSlot (i + 1#64), w1, .cont))

/-- Top-level program evaluation for `SWBreakProg`. -/
def evalSWBreakProg (prog : SWBreakProg) (linkTable : List LinkEntry)
    (rdi rsi rdx rcx : BitVec 64) (mem0 : Mem) : BitVec 64 × Mem :=
  let res := evalSWBreakStmt linkTable prog.body (initSlotEnv rdi rsi rdx rcx) { mem := mem0 }
  (res.1 prog.retSlot, res.2.1.mem)

/-- Exact conservative extension: embedding any `StoreWorldStmt` via `ofStoreWorldStmt`
always returns `.cont` and agrees bit-for-bit with `X86_64StoreWorldSem.evalStoreWorldStmt`. -/
theorem evalSWBreakStmt_ofStoreWorldStmt (linkTable : List LinkEntry) :
    ∀ (s : StoreWorldStmt) (env : SlotEnv) (w : World),
      evalSWBreakStmt linkTable (ofStoreWorldStmt s) env w =
        ((evalStoreWorldStmt linkTable s env w).1, (evalStoreWorldStmt linkTable s env w).2, .cont)
  | .nop, _, _ => rfl
  | .setConst _ _, _, _ => rfl
  | .copy _ _, _, _ => rfl
  | .binOp _ _ _ _, _, _ => rfl
  | .load _ _ _ _ _, _, _ => rfl
  | .loadBE _ _ _ _ _, _, _ => rfl
  | .store _ _ _ _ _, _, _ => rfl
  | .storeBE _ _ _ _ _, _, _ => rfl
  | .call _ cIdx _ _, _, _ => by
      simp only [ofStoreWorldStmt, evalSWBreakStmt, evalStoreWorldStmt]
      cases linkTable[cIdx]? <;> rfl
  | .callSW _ cIdx _ _, _, _ => by
      simp only [ofStoreWorldStmt, evalSWBreakStmt, evalStoreWorldStmt]
      cases linkTable[cIdx]? <;> rfl
  | .ifNz cond t e, env, w => by
      simp only [ofStoreWorldStmt, evalSWBreakStmt, evalStoreWorldStmt]
      split
      · exact evalSWBreakStmt_ofStoreWorldStmt linkTable t env w
      · exact evalSWBreakStmt_ofStoreWorldStmt linkTable e env w
  | .forLoop countSlot iterSlot body, env, w => by
      have hloop : ∀ (base k : Nat) (e0 : SlotEnv) (w0 : World),
          evalSWBreakForIter linkTable iterSlot (ofStoreWorldStmt body) base k e0 w0 =
            evalSWForIter (fun i e w' =>
              let (e1, w1) := evalStoreWorldStmt linkTable body e w'
              (updateSlot e1 iterSlot (i + 1#64), w1)) base k e0 w0 := by
        intro base k
        induction k generalizing base with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro e0 w0
          simp only [evalSWBreakForIter, evalSWBreakForIterCore, evalSWForIter]
          rw [evalSWBreakStmt_ofStoreWorldStmt linkTable body e0 w0]
          exact ih (base + 1) _ _
      simp only [ofStoreWorldStmt, evalSWBreakStmt, evalStoreWorldStmt]
      have hl := hloop 0 (env countSlot).toNat (updateSlot env iterSlot 0#64) w
      unfold evalSWBreakForIter at hl
      rw [hl]
  | .pair s1 s2, env, w => by
      simp only [ofStoreWorldStmt, evalSWBreakStmt, evalStoreWorldStmt]
      rw [evalSWBreakStmt_ofStoreWorldStmt linkTable s1 env w]
      exact evalSWBreakStmt_ofStoreWorldStmt linkTable s2 _ _

/-- Structural-recursion loop-iteration safety predicate core (`SWBreakForIterSafeCore`). -/
def SWBreakForIterSafeCore
    (stepEval : BitVec 64 → SlotEnv → World → SlotEnv × World × LoopCtrl)
    (stepSafe : BitVec 64 → SlotEnv → World → Prop) :
    Nat → Nat → SlotEnv → World → Prop
  | _, 0, _, _ => True
  | base, k + 1, env, w =>
    stepSafe (BitVec.ofNat 64 base) env w ∧
    let (env1, w1, ctrl) := stepEval (BitVec.ofNat 64 base) env w
    match ctrl with
    | .brk => True
    | .cont => SWBreakForIterSafeCore stepEval stepSafe (base + 1) k env1 w1

/-- Structural-recursion memory safety predicate for `SWBreakStmt` (leaf/RAM, skipping
post-break unreachable tails!). -/
def SWBreakStmtSafe (linkTable : List LinkEntry) (readable writable : List MemRange) :
    SWBreakStmt → SlotEnv → World → Prop
  | .nop, _, _ => True
  | .setConst _ _, _, _ => True
  | .copy _ _, _, _ => True
  | .binOp _ _ _ _, _, _ => True
  | .load rc lw _ base idx, env, _ =>
    rc = .ram ∧ inAnyRangeSpanB (env base + env idx) lw.byteWidth readable = true
  | .loadBE rc lw _ base idx, env, _ =>
    rc = .ram ∧ inAnyRangeSpanB (env base + env idx) lw.byteWidth readable = true
  | .store rc sw base idx _, env, _ =>
    rc = .ram ∧ inAnyRangeSpanB (env base + env idx) sw.byteWidth writable = true
  | .storeBE rc sw base idx _, env, _ =>
    rc = .ram ∧ inAnyRangeSpanB (env base + env idx) sw.byteWidth writable = true
  | .call _ _ _ _, _, _ => False
  | .callSW _ _ _ _, _, _ => False
  | .ifNz cond t e, env, w =>
    if env cond != 0#64 then SWBreakStmtSafe linkTable readable writable t env w
    else SWBreakStmtSafe linkTable readable writable e env w
  | .forLoop countSlot iterSlot body, env, w =>
    (env countSlot).toNat < 2 ^ 62 ∧
    SWBreakForIterSafeCore
      (fun i e w0 =>
        let (e1, w1, ctrl) := evalSWBreakStmt linkTable body e w0
        match ctrl with
        | .brk => (e1, w1, .brk)
        | .cont => (updateSlot e1 iterSlot (i + 1#64), w1, .cont))
      (fun _ e w0 => SWBreakStmtSafe linkTable readable writable body e w0)
      0 (env countSlot).toNat (updateSlot env iterSlot 0#64) w
  | .breakIf _, _, _ => True
  | .pair s1 s2, env, w =>
    SWBreakStmtSafe linkTable readable writable s1 env w ∧
    let (env1, w1, ctrl1) := evalSWBreakStmt linkTable s1 env w
    match ctrl1 with
    | .brk => True
    | .cont => SWBreakStmtSafe linkTable readable writable s2 env1 w1

/-- Named loop-iteration safety predicate specialized to `SWBreakStmtSafe`. -/
abbrev SWBreakForIterSafe (linkTable : List LinkEntry) (readable writable : List MemRange)
    (iterSlot : Nat) (body : SWBreakStmt) : Nat → Nat → SlotEnv → World → Prop :=
  SWBreakForIterSafeCore
    (fun i e w0 =>
      let (e1, w1, ctrl) := evalSWBreakStmt linkTable body e w0
      match ctrl with
      | .brk => (e1, w1, .brk)
      | .cont => (updateSlot e1 iterSlot (i + 1#64), w1, .cont))
    (fun _ e w0 => SWBreakStmtSafe linkTable readable writable body e w0)

private theorem evalSWBreakForIter_preserves_unwritten (linkTable : List LinkEntry)
    (slot iterSlot : Nat) (body : SWBreakStmt)
    (hne : iterSlot ≠ slot)
    (ihb : ∀ env w, (evalSWBreakStmt linkTable body env w).1 slot = env slot) :
    ∀ (base k : Nat) (env : SlotEnv) (w : World),
      (evalSWBreakForIter linkTable iterSlot body base k env w).1 slot = env slot := by
  intro base k
  induction k generalizing base with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro env w
    simp only [evalSWBreakForIter, evalSWBreakForIterCore]
    cases hctrl : (evalSWBreakStmt linkTable body env w).2.2 with
    | brk => exact ihb env w
    | cont =>
      rw [ih (base + 1) _ _]
      simp only [updateSlot]
      have hbf : (slot == iterSlot) = false := beq_false_of_ne (Ne.symm hne)
      rw [hbf]
      exact ihb env w

/-- Any slot not syntactically written by `s` is preserved by `evalSWBreakStmt`. -/
theorem evalSWBreakStmt_preserves_unwritten (linkTable : List LinkEntry) (slot : Nat) :
    ∀ (s : SWBreakStmt) (env : SlotEnv) (w : World),
      swBreakSlotNotWritten slot s = true →
      (evalSWBreakStmt linkTable s env w).1 slot = env slot
  | .nop, _, _, _ => rfl
  | .setConst dst _, env, _, h => by
      simp only [swBreakSlotNotWritten, bne_iff_ne] at h
      simp [evalSWBreakStmt, updateSlot, beq_false_of_ne (Ne.symm h)]
  | .copy dst _, env, _, h => by
      simp only [swBreakSlotNotWritten, bne_iff_ne] at h
      simp [evalSWBreakStmt, updateSlot, beq_false_of_ne (Ne.symm h)]
  | .binOp _ dst _ _, env, _, h => by
      simp only [swBreakSlotNotWritten, bne_iff_ne] at h
      simp [evalSWBreakStmt, updateSlot, beq_false_of_ne (Ne.symm h)]
  | .load _ _ dst _ _, env, _, h => by
      simp only [swBreakSlotNotWritten, bne_iff_ne] at h
      simp [evalSWBreakStmt, updateSlot, beq_false_of_ne (Ne.symm h)]
  | .loadBE _ _ dst _ _, env, _, h => by
      simp only [swBreakSlotNotWritten, bne_iff_ne] at h
      simp [evalSWBreakStmt, updateSlot, beq_false_of_ne (Ne.symm h)]
  | .store _ _ _ _ _, _, _, _ => rfl
  | .storeBE _ _ _ _ _, _, _, _ => rfl
  | .call dst cIdx _ _, env, _, h => by
      simp only [swBreakSlotNotWritten, bne_iff_ne] at h
      simp only [evalSWBreakStmt]
      cases linkTable[cIdx]? <;> simp [updateSlot, beq_false_of_ne (Ne.symm h)]
  | .callSW dst cIdx _ _, env, _, h => by
      simp only [swBreakSlotNotWritten, bne_iff_ne] at h
      simp only [evalSWBreakStmt]
      cases linkTable[cIdx]? <;> simp [updateSlot, beq_false_of_ne (Ne.symm h)]
  | .ifNz cond t e, env, w, h => by
      simp only [swBreakSlotNotWritten, Bool.and_eq_true] at h
      simp only [evalSWBreakStmt]
      split
      · exact evalSWBreakStmt_preserves_unwritten linkTable slot t env w h.1
      · exact evalSWBreakStmt_preserves_unwritten linkTable slot e env w h.2
  | .forLoop countSlot iterSlot body, env, w, h => by
      simp only [swBreakSlotNotWritten, Bool.and_eq_true, bne_iff_ne] at h
      simp only [evalSWBreakStmt]
      rw [evalSWBreakForIter_preserves_unwritten linkTable slot iterSlot body h.1
        (fun e1 w1 => evalSWBreakStmt_preserves_unwritten linkTable slot body e1 w1 h.2)]
      simp [updateSlot, beq_false_of_ne (Ne.symm h.1)]
  | .breakIf condSlot, env, w, _ => by
      simp only [evalSWBreakStmt]; split <;> rfl
  | .pair s1 s2, env, w, h => by
      simp only [swBreakSlotNotWritten, Bool.and_eq_true] at h
      simp only [evalSWBreakStmt]
      cases hctrl : (evalSWBreakStmt linkTable s1 env w).2.2 with
      | brk => exact evalSWBreakStmt_preserves_unwritten linkTable slot s1 env w h.1
      | cont =>
        rw [evalSWBreakStmt_preserves_unwritten linkTable slot s2 _ _ h.2]
        exact evalSWBreakStmt_preserves_unwritten linkTable slot s1 env w h.1

private theorem memFramePreserved_refl (writable : List MemRange) (m : Mem) :
    memFramePreserved m m writable := by
  intro _ _; rfl

private theorem memFramePreserved_trans (writable : List MemRange) {m0 m1 m2 : Mem}
    (h1 : memFramePreserved m0 m1 writable) (h2 : memFramePreserved m1 m2 writable) :
    memFramePreserved m0 m2 writable := by
  intro a ha; rw [h2 a ha, h1 a ha]

/-- Frame preservation: every safe `SWBreakStmt` leaves all memory outside `writable` untouched. -/
theorem evalSWBreakStmt_frame_preserved (linkTable : List LinkEntry)
    (readable writable : List MemRange) :
    ∀ (s : SWBreakStmt) (env : SlotEnv) (w : World),
      SWBreakStmtSafe linkTable readable writable s env w →
      memFramePreserved w.mem (evalSWBreakStmt linkTable s env w).2.1.mem writable
  | .nop, _, w, _ => memFramePreserved_refl writable w.mem
  | .setConst _ _, _, w, _ => memFramePreserved_refl writable w.mem
  | .copy _ _, _, w, _ => memFramePreserved_refl writable w.mem
  | .binOp _ _ _ _, _, w, _ => memFramePreserved_refl writable w.mem
  | .load _ _ _ _ _, _, w, _ => memFramePreserved_refl writable w.mem
  | .loadBE _ _ _ _ _, _, w, _ => memFramePreserved_refl writable w.mem
  | .store _ sw base idx val, env, w, ⟨_, hauth⟩ =>
      writeStoreWidth_preserves_frame w.mem (env base + env idx) sw (env val) writable hauth
  | .storeBE _ sw base idx val, env, w, ⟨_, hauth⟩ =>
      writeStoreWidthBE_preserves_frame w.mem (env base + env idx) sw (env val) writable hauth
  | .call _ _ _ _, _, _, h => False.elim h
  | .callSW _ _ _ _, _, _, h => False.elim h
  | .ifNz cond t e, env, w, hsafe => by
      simp only [SWBreakStmtSafe] at hsafe
      simp only [evalSWBreakStmt]
      split at hsafe
      · rename_i hnz; simp only [hnz, ↓reduceIte]
        exact evalSWBreakStmt_frame_preserved linkTable readable writable t env w hsafe
      · rename_i hnz; simp only [hnz]
        exact evalSWBreakStmt_frame_preserved linkTable readable writable e env w hsafe
  | .forLoop countSlot iterSlot body, env, w, ⟨_, hiterSafe⟩ => by
      have hloop : ∀ (base k : Nat) (e0 : SlotEnv) (w0 : World),
          SWBreakForIterSafe linkTable readable writable iterSlot body base k e0 w0 →
          memFramePreserved w0.mem
            (evalSWBreakForIter linkTable iterSlot body base k e0 w0).2.mem writable := by
        intro base k
        induction k generalizing base with
        | zero => intro _ w0 _; exact memFramePreserved_refl writable w0.mem
        | succ k ih =>
          intro e0 w0 ⟨hsb, hrest⟩
          simp only [evalSWBreakForIter, evalSWBreakForIterCore]
          have hf1 := evalSWBreakStmt_frame_preserved linkTable readable writable body e0 w0 hsb
          cases hctrl : (evalSWBreakStmt linkTable body e0 w0).2.2 with
          | brk => exact hf1
          | cont =>
            dsimp only at hrest
            rw [hctrl] at hrest
            exact memFramePreserved_trans writable hf1 (ih (base + 1) _ _ hrest)
      exact hloop 0 (env countSlot).toNat (updateSlot env iterSlot 0#64) w hiterSafe
  | .breakIf condSlot, env, w, _ => by
      simp only [evalSWBreakStmt]; split <;> exact memFramePreserved_refl writable w.mem
  | .pair s1 s2, env, w, ⟨hs1, hs2⟩ => by
      simp only [evalSWBreakStmt]
      have hf1 := evalSWBreakStmt_frame_preserved linkTable readable writable s1 env w hs1
      cases hctrl : (evalSWBreakStmt linkTable s1 env w).2.2 with
      | brk => exact hf1
      | cont =>
        dsimp only at hs2
        rw [hctrl] at hs2
        exact memFramePreserved_trans writable hf1
          (evalSWBreakStmt_frame_preserved linkTable readable writable s2 _ _ hs2)

/-! ============================================================================
    SECTION 2: Bounded Termination & Guarded Skip-Tail Semantic Equivalence
    ============================================================================ -/

/-- Exact number of loop iterations executed by `evalSWBreakForIter` (stopping immediately on `.brk`). -/
def evalSWBreakForIters (linkTable : List LinkEntry) (iterSlot : Nat) (body : SWBreakStmt) :
    Nat → Nat → SlotEnv → World → Nat
  | _, 0, _, _ => 0
  | base, k + 1, env, w =>
    let (env1, w1, ctrl) := evalSWBreakStmt linkTable body env w
    match ctrl with
    | .brk => 1
    | .cont =>
      1 + evalSWBreakForIters linkTable iterSlot body (base + 1) k
        (updateSlot env1 iterSlot (BitVec.ofNat 64 base + 1#64)) w1

/-- **Bounded Termination Theorem:** Every `forLoop` with `break_if` executes AT MOST `k`
iterations (strictly capped by the static/runtime loop bound `k`; ZERO unbounded divergence!). -/
theorem evalSWBreakForIters_le_bound (linkTable : List LinkEntry) (iterSlot : Nat)
    (body : SWBreakStmt) :
    ∀ (base k : Nat) (env : SlotEnv) (w : World),
      evalSWBreakForIters linkTable iterSlot body base k env w ≤ k := by
  intro base k
  induction k generalizing base with
  | zero => intro _ _; exact Nat.le_refl 0
  | succ k ih =>
    intro env w
    simp only [evalSWBreakForIters]
    cases (evalSWBreakStmt linkTable body env w).2.2 with
    | brk => dsimp only; omega
    | cont =>
      dsimp only
      have h := ih (base + 1)
        (updateSlot (evalSWBreakStmt linkTable body env w).1 iterSlot (BitVec.ofNat 64 base + 1#64))
        (evalSWBreakStmt linkTable body env w).2.1
      rw [Nat.add_comm 1]
      exact Nat.succ_le_succ h

/-- **Strict Early-Exit Improvement Theorem:** Whenever `body` breaks on iteration `base` with
`k + 2` remaining iterations (`≥ 2`), `evalSWBreakForIters` executes strictly fewer iterations
(`1 < k + 2`) than a full-trip `forLoop`! -/
theorem evalSWBreakForIters_lt_when_break (linkTable : List LinkEntry) (iterSlot : Nat)
    (body : SWBreakStmt) (base k : Nat) (env : SlotEnv) (w : World)
    (hbrk : (evalSWBreakStmt linkTable body env w).2.2 = .brk) :
    evalSWBreakForIters linkTable iterSlot body base (k + 2) env w < k + 2 := by
  simp only [evalSWBreakForIters, hbrk]
  omega

/-- Canonical translation of a loop-free `SWBreakStmt` (with `break_if`) into a pure
`X86_64StoreWorldSem.StoreWorldStmt` using a fresh boolean guard slot `doneSlot`
(exact formalization of the Wave 15 `if %done {} else { ... }` skip-tail idiom!). -/
def guardSkipTail (doneSlot : Nat) : SWBreakStmt → StoreWorldStmt
  | .nop => .nop
  | .setConst dst imm => .setConst dst imm
  | .copy dst src => .copy dst src
  | .binOp op dst lhs rhs => .binOp op dst lhs rhs
  | .load rc lw dst base idx => .load rc lw dst base idx
  | .loadBE rc lw dst base idx => .loadBE rc lw dst base idx
  | .store rc sw base idx val => .store rc sw base idx val
  | .storeBE rc sw base idx val => .storeBE rc sw base idx val
  | .call dst idx h args => .call dst idx h args
  | .callSW dst idx h args => .callSW dst idx h args
  | .ifNz c t e => .ifNz c (guardSkipTail doneSlot t) (guardSkipTail doneSlot e)
  | .forLoop _ _ _ => .nop
  | .breakIf c => .ifNz c (.setConst doneSlot 1#64) .nop
  | .pair s1 s2 => .pair (guardSkipTail doneSlot s1) (.ifNz doneSlot .nop (guardSkipTail doneSlot s2))

/-- Slot agreement except at a single fresh slot `doneSlot`. -/
def envEqExcept (exc : Nat) (e1 e2 : SlotEnv) : Prop :=
  ∀ s, s ≠ exc → e1 s = e2 s

/-- Syntactic check that `slot` is never read or written by `stmt` (strict freshness). -/
def swBreakSlotFresh (slot : Nat) : SWBreakStmt → Bool
  | .nop => true
  | .setConst dst _ => dst != slot
  | .copy dst src => (dst != slot) && (src != slot)
  | .binOp _ dst lhs rhs => (dst != slot) && (lhs != slot) && (rhs != slot)
  | .load _ _ dst base idx | .loadBE _ _ dst base idx =>
    (dst != slot) && (base != slot) && (idx != slot)
  | .store _ _ base idx val | .storeBE _ _ base idx val =>
    (base != slot) && (idx != slot) && (val != slot)
  | .call dst _ _ args | .callSW dst _ _ args =>
    (dst != slot) && args.all (fun a => a != slot)
  | .ifNz c t e => (c != slot) && swBreakSlotFresh slot t && swBreakSlotFresh slot e
  | .forLoop cnt it b => (cnt != slot) && (it != slot) && swBreakSlotFresh slot b
  | .breakIf c => c != slot
  | .pair a b => swBreakSlotFresh slot a && swBreakSlotFresh slot b

private theorem updateSlot_envEqExcept {exc dst : Nat} {v : BitVec 64} {e1 e2 : SlotEnv}
    (h : envEqExcept exc e1 e2) :
    envEqExcept exc (updateSlot e1 dst v) (updateSlot e2 dst v) := by
  intro s hs
  simp only [updateSlot]
  split
  · rfl
  · exact h s hs

private theorem evalArgAt_eq_of_fresh {exc : Nat} {e1 e2 : SlotEnv}
    (heq : envEqExcept exc e1 e2) (args : List Nat) (hargs : args.all (fun a => a != exc) = true)
    (i : Nat) : evalArgAt e1 args i = evalArgAt e2 args i := by
  unfold evalArgAt
  cases h : args[i]? with
  | none => rfl
  | some s =>
    have hmem : s ∈ args := List.mem_of_getElem? h
    have hne : s ≠ exc := bne_iff_ne.mp (List.all_eq_true.mp hargs s hmem)
    exact heq s hne

/-- Body-level equivalence: evaluating `guardSkipTail doneSlot body` starting with `doneSlot = 0`
produces the exact same memory and non-`doneSlot` slots as `evalSWBreakStmt`, and sets
`doneSlot = 1` iff `evalSWBreakStmt` returned `.brk` (and `0` iff `.cont`). -/
theorem evalSWBreakStmt_eq_guardSkipTail (linkTable : List LinkEntry) (doneSlot : Nat) :
    ∀ (s : SWBreakStmt) (envB envG : SlotEnv) (w : World),
      swBreakNoForLoop s = true →
      swBreakSlotFresh doneSlot s = true →
      envEqExcept doneSlot envB envG →
      envG doneSlot = 0#64 →
      let rb := evalSWBreakStmt linkTable s envB w
      let rg := evalStoreWorldStmt linkTable (guardSkipTail doneSlot s) envG w
      envEqExcept doneSlot rb.1 rg.1 ∧
      rb.2.1 = rg.2 ∧
      rg.1 doneSlot = (match rb.2.2 with | .cont => 0#64 | .brk => 1#64)
  | .nop, _, _, _, _, _, heq, hdone => ⟨heq, rfl, hdone⟩
  | .setConst dst imm, _, _, _, _, hfr, heq, hdone => by
      simp only [swBreakSlotFresh, bne_iff_ne] at hfr
      refine ⟨updateSlot_envEqExcept heq, rfl, ?_⟩
      simp [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail, updateSlot, beq_false_of_ne (Ne.symm hfr), hdone]
  | .copy dst src, envB, envG, _, _, hfr, heq, hdone => by
      simp only [swBreakSlotFresh, Bool.and_eq_true, bne_iff_ne] at hfr
      have hsrc : envB src = envG src := heq src hfr.2
      refine ⟨by simpa [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail, hsrc] using
        updateSlot_envEqExcept (dst := dst) (v := envG src) heq, rfl, ?_⟩
      simp [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail, updateSlot, beq_false_of_ne (Ne.symm hfr.1), hdone]
  | .binOp op dst lhs rhs, envB, envG, _, _, hfr, heq, hdone => by
      simp only [swBreakSlotFresh, Bool.and_eq_true, bne_iff_ne] at hfr
      have hl : envB lhs = envG lhs := heq lhs hfr.1.2
      have hr : envB rhs = envG rhs := heq rhs hfr.2
      refine ⟨by simpa [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail, hl, hr] using
        updateSlot_envEqExcept (dst := dst) (v := evalScalarBinOp op (envG lhs) (envG rhs)) heq, rfl, ?_⟩
      simp [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail, updateSlot, beq_false_of_ne (Ne.symm hfr.1.1), hdone]
  | .load rc lw dst base idx, envB, envG, w, _, hfr, heq, hdone => by
      simp only [swBreakSlotFresh, Bool.and_eq_true, bne_iff_ne] at hfr
      have hb : envB base = envG base := heq base hfr.1.2
      have hi : envB idx = envG idx := heq idx hfr.2
      refine ⟨by simpa [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail, hb, hi] using
        updateSlot_envEqExcept (dst := dst) (v := readLoadWidth w.mem (envG base + envG idx) lw) heq, rfl, ?_⟩
      simp [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail, updateSlot, beq_false_of_ne (Ne.symm hfr.1.1), hdone]
  | .loadBE rc lw dst base idx, envB, envG, w, _, hfr, heq, hdone => by
      simp only [swBreakSlotFresh, Bool.and_eq_true, bne_iff_ne] at hfr
      have hb : envB base = envG base := heq base hfr.1.2
      have hi : envB idx = envG idx := heq idx hfr.2
      refine ⟨by simpa [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail, hb, hi] using
        updateSlot_envEqExcept (dst := dst) (v := readLoadWidthBE w.mem (envG base + envG idx) lw) heq, rfl, ?_⟩
      simp [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail, updateSlot, beq_false_of_ne (Ne.symm hfr.1.1), hdone]
  | .store rc sw base idx val, envB, envG, w, _, hfr, heq, hdone => by
      simp only [swBreakSlotFresh, Bool.and_eq_true, bne_iff_ne] at hfr
      have hb : envB base = envG base := heq base hfr.1.1
      have hi : envB idx = envG idx := heq idx hfr.1.2
      have hv : envB val = envG val := heq val hfr.2
      exact ⟨heq, by simp [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail, hb, hi, hv], hdone⟩
  | .storeBE rc sw base idx val, envB, envG, w, _, hfr, heq, hdone => by
      simp only [swBreakSlotFresh, Bool.and_eq_true, bne_iff_ne] at hfr
      have hb : envB base = envG base := heq base hfr.1.1
      have hi : envB idx = envG idx := heq idx hfr.1.2
      have hv : envB val = envG val := heq val hfr.2
      exact ⟨heq, by simp [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail, hb, hi, hv], hdone⟩
  | .call dst cIdx h args, envB, envG, w, _, hfr, heq, hdone => by
      simp only [swBreakSlotFresh, Bool.and_eq_true, bne_iff_ne] at hfr
      have ha0 := evalArgAt_eq_of_fresh heq args hfr.2 0
      have ha1 := evalArgAt_eq_of_fresh heq args hfr.2 1
      have ha2 := evalArgAt_eq_of_fresh heq args hfr.2 2
      have ha3 := evalArgAt_eq_of_fresh heq args hfr.2 3
      simp only [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail, ha0, ha1, ha2, ha3]
      cases linkTable[cIdx]? with
      | none => exact ⟨heq, rfl, hdone⟩
      | some e =>
        refine ⟨updateSlot_envEqExcept heq, rfl, ?_⟩
        simp [updateSlot, beq_false_of_ne (Ne.symm hfr.1), hdone]
  | .callSW dst cIdx h args, envB, envG, w, _, hfr, heq, hdone => by
      simp only [swBreakSlotFresh, Bool.and_eq_true, bne_iff_ne] at hfr
      have ha0 := evalArgAt_eq_of_fresh heq args hfr.2 0
      have ha1 := evalArgAt_eq_of_fresh heq args hfr.2 1
      have ha2 := evalArgAt_eq_of_fresh heq args hfr.2 2
      have ha3 := evalArgAt_eq_of_fresh heq args hfr.2 3
      simp only [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail, ha0, ha1, ha2, ha3]
      cases linkTable[cIdx]? with
      | none => exact ⟨heq, rfl, hdone⟩
      | some e =>
        refine ⟨updateSlot_envEqExcept heq, rfl, ?_⟩
        simp [updateSlot, beq_false_of_ne (Ne.symm hfr.1), hdone]
  | .ifNz cond t e, envB, envG, w, hnf, hfr, heq, hdone => by
      simp only [swBreakNoForLoop, Bool.and_eq_true] at hnf
      simp only [swBreakSlotFresh, Bool.and_eq_true, bne_iff_ne] at hfr
      have hc : envB cond = envG cond := heq cond hfr.1.1
      simp only [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail, hc]
      split
      · exact evalSWBreakStmt_eq_guardSkipTail linkTable doneSlot t envB envG w hnf.1 hfr.1.2 heq hdone
      · exact evalSWBreakStmt_eq_guardSkipTail linkTable doneSlot e envB envG w hnf.2 hfr.2 heq hdone
  | .forLoop _ _ _, _, _, _, hnf, _, _, _ => by simp [swBreakNoForLoop] at hnf
  | .breakIf condSlot, envB, envG, w, _, hfr, heq, hdone => by
      simp only [swBreakSlotFresh, bne_iff_ne] at hfr
      have hc : envB condSlot = envG condSlot := heq condSlot hfr
      simp only [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail, hc]
      split
      · refine ⟨?_, rfl, by simp [updateSlot]⟩
        intro s hs; simp [updateSlot, beq_false_of_ne hs, heq s hs]
      · exact ⟨heq, rfl, hdone⟩
  | .pair s1 s2, envB, envG, w, hnf, hfr, heq, hdone => by
      simp only [swBreakNoForLoop, Bool.and_eq_true] at hnf
      simp only [swBreakSlotFresh, Bool.and_eq_true] at hfr
      have ih1 := evalSWBreakStmt_eq_guardSkipTail linkTable doneSlot s1 envB envG w hnf.1 hfr.1 heq hdone
      dsimp only at ih1
      obtain ⟨heq1, hw1, hdone1⟩ := ih1
      simp only [evalSWBreakStmt, evalStoreWorldStmt, guardSkipTail]
      cases hctrl1 : (evalSWBreakStmt linkTable s1 envB w).2.2 with
      | brk =>
        rw [hctrl1] at hdone1
        have hnz : ((evalStoreWorldStmt linkTable (guardSkipTail doneSlot s1) envG w).1 doneSlot != 0#64) = true := by
          rw [hdone1]; decide
        simp only [hnz, ↓reduceIte]
        exact ⟨heq1, hw1, hdone1⟩
      | cont =>
        rw [hctrl1] at hdone1
        have hz : ((evalStoreWorldStmt linkTable (guardSkipTail doneSlot s1) envG w).1 doneSlot != 0#64) = false := by
          rw [hdone1]; decide
        simp only [hz, Bool.false_eq_true, ↓reduceIte]
        rw [← hw1]
        exact evalSWBreakStmt_eq_guardSkipTail linkTable doneSlot s2
          (evalSWBreakStmt linkTable s1 envB w).1
          (evalStoreWorldStmt linkTable (guardSkipTail doneSlot s1) envG w).1
          (evalSWBreakStmt linkTable s1 envB w).2.1
          hnf.2 hfr.2 heq1 hdone1

private theorem evalSWForIter_skip_when_done (linkTable : List LinkEntry)
    (doneSlot iterSlot : Nat) (body : StoreWorldStmt) (hne : iterSlot ≠ doneSlot) :
    ∀ (base k : Nat) (env : SlotEnv) (w : World),
      env doneSlot = 1#64 →
      (∀ s, s ≠ doneSlot → s ≠ iterSlot →
        (evalSWForIter (fun i e w' =>
          let (e1, w1) := evalStoreWorldStmt linkTable (.ifNz doneSlot .nop body) e w'
          (updateSlot e1 iterSlot (i + 1#64), w1)) base k env w).1 s = env s) ∧
      (evalSWForIter (fun i e w' =>
          let (e1, w1) := evalStoreWorldStmt linkTable (.ifNz doneSlot .nop body) e w'
          (updateSlot e1 iterSlot (i + 1#64), w1)) base k env w).2 = w := by
  intro base k
  induction k generalizing base with
  | zero => intro _ _ _; exact ⟨fun _ _ _ => rfl, rfl⟩
  | succ k ih =>
    intro env w hd
    have hnz : (env doneSlot != 0#64) = true := by rw [hd]; decide
    have hstep0 : evalStoreWorldStmt linkTable (.ifNz doneSlot .nop body) env w = (env, w) := by
      simp [evalStoreWorldStmt, hnz]
    rw [evalSWForIter]
    dsimp only
    rw [hstep0]
    dsimp only
    have hd' : updateSlot env iterSlot (BitVec.ofNat 64 base + 1#64) doneSlot = 1#64 := by
      simp [updateSlot, beq_false_of_ne (Ne.symm hne), hd]
    obtain ⟨hs, hw⟩ := ih (base + 1) _ w hd'
    refine ⟨fun s hsd hsi => ?_, hw⟩
    rw [hs s hsd hsi]
    simp [updateSlot, beq_false_of_ne hsi]

/-- **Early-Exit Semantic Equivalence Theorem (`forLoop_breakIf_eq_guarded_skip_tail`):**
For ANY loop-free body `body : SWBreakStmt` with a fresh guard slot `doneSlot` (`doneSlot ≠ iterSlot`),
bounded early-exit `evalSWBreakForIter` produces the **EXACT SAME** final `World` memory AND
agrees on EVERY non-iterator/non-guard slot with running pure `X86_64StoreWorldSem.evalSWForIter`
on the guarded skip-tail loop `.ifNz doneSlot .nop (guardSkipTail doneSlot body)`! -/
theorem forLoop_breakIf_eq_guarded_skip_tail (linkTable : List LinkEntry)
    (doneSlot iterSlot : Nat) (body : SWBreakStmt)
    (hne : iterSlot ≠ doneSlot)
    (hnf : swBreakNoForLoop body = true)
    (hfr : swBreakSlotFresh doneSlot body = true) :
    ∀ (base k : Nat) (envB envG : SlotEnv) (w : World),
      envEqExcept doneSlot envB envG →
      envG doneSlot = 0#64 →
      let rb := evalSWBreakForIter linkTable iterSlot body base k envB w
      let rg := evalSWForIter (fun i e w' =>
        let (e1, w1) := evalStoreWorldStmt linkTable (.ifNz doneSlot .nop (guardSkipTail doneSlot body)) e w'
        (updateSlot e1 iterSlot (i + 1#64), w1)) base k envG w
      (∀ s, s ≠ doneSlot → s ≠ iterSlot → rb.1 s = rg.1 s) ∧ rb.2 = rg.2 := by
  intro base k
  induction k generalizing base with
  | zero =>
    intro envB envG _ heq _
    exact ⟨fun s hsd _ => heq s hsd, rfl⟩
  | succ k ih =>
    intro envB envG w heq hdone
    have hz : (envG doneSlot != 0#64) = false := by rw [hdone]; decide
    have hbody := evalSWBreakStmt_eq_guardSkipTail linkTable doneSlot body envB envG w hnf hfr heq hdone
    dsimp only at hbody
    obtain ⟨heq1, hw1, hdone1⟩ := hbody
    have hstepG : evalStoreWorldStmt linkTable (.ifNz doneSlot .nop (guardSkipTail doneSlot body)) envG w =
        evalStoreWorldStmt linkTable (guardSkipTail doneSlot body) envG w := by
      simp [evalStoreWorldStmt, hz]
    dsimp only
    rw [evalSWBreakForIter, evalSWBreakForIterCore, evalSWForIter]
    dsimp only
    rw [hstepG]
    cases hctrl : (evalSWBreakStmt linkTable body envB w).2.2 with
    | brk =>
      rw [hctrl] at hdone1
      have hd' : updateSlot (evalStoreWorldStmt linkTable (guardSkipTail doneSlot body) envG w).1
          iterSlot (BitVec.ofNat 64 base + 1#64) doneSlot = 1#64 := by
        simp [updateSlot, beq_false_of_ne (Ne.symm hne), hdone1]
      obtain ⟨hskS, hskW⟩ := evalSWForIter_skip_when_done linkTable doneSlot iterSlot
        (guardSkipTail doneSlot body) hne (base + 1) k
        (updateSlot (evalStoreWorldStmt linkTable (guardSkipTail doneSlot body) envG w).1 iterSlot (BitVec.ofNat 64 base + 1#64))
        (evalStoreWorldStmt linkTable (guardSkipTail doneSlot body) envG w).2 hd'
      refine ⟨fun s hsd hsi => ?_, ?_⟩
      · rw [hskS s hsd hsi]
        simp only [updateSlot, beq_false_of_ne hsi, Bool.false_eq_true, ↓reduceIte]
        exact heq1 s hsd
      · rw [hskW, hw1]
    | cont =>
      rw [hctrl] at hdone1
      have hd' : updateSlot (evalStoreWorldStmt linkTable (guardSkipTail doneSlot body) envG w).1
          iterSlot (BitVec.ofNat 64 base + 1#64) doneSlot = 0#64 := by
        simp [updateSlot, beq_false_of_ne (Ne.symm hne), hdone1]
      rw [← hw1]
      exact ih (base + 1) _ _ _ (updateSlot_envEqExcept heq1) hd'

/-! ============================================================================
    SECTION 3: Single-Pass `ExecRALinked` Validator & General Soundness
               (`validateRABreakLinked` + `validateRABreakLinked_sound`)
    ============================================================================ -/

/-- Well-formedness check on `RALinkedPlan` for a leaf `SWBreakProg`. -/
def wfRABreakPlan (plan : RALinkedPlan) (prog : SWBreakProg) : Bool :=
  (plan.numSlots == prog.numSlots) &&
  (plan.slotLocs.length == plan.numSlots) &&
  (plan.argCount ≤ 4) &&
  (plan.argCount ≤ plan.numSlots) &&
  (prog.retSlot < plan.numSlots) &&
  listNoDup plan.savedRegs &&
  plan.savedRegs.all isSavedAllocGpr &&
  (plan.frameBytes ≤ 32768) &&
  (plan.frameBytes % 8 == 0) &&
  plan.slotLocs.all (wfRALinkedSlotLoc plan.savedRegs plan.frameBytes)

/-- **Single-Pass Chunked Register-Allocation Statement Validator for `SWBreakStmt`:**
Validates the exact x86-64 byte grammar emitted by `store_world_regalloc --canonical-linked-pcc`
including bounded early-exit `.breakIf condSlot`:
- `forLoop` reads `jae relExit` BEFORE scanning `body`, deriving `pcExitExpected = applyRel32 pcBodyStart relExit`
  and threading `breakCtx := some (pcExitExpected, loopInv)` into `body`.
- `.breakIf condSlot` requires `breakCtx = some (pcExitExpected, loopInv)` (fail-closed outside
  any enclosing loop!), requires `valid.contains condSlot && listSubsetNat loopInv valid`,
  consumes `raTestInsts locC ++ [0x0f, 0x85]` + `relBreak`, and checks
  `applyRel32 pcAfter relBreak == some pcExitExpected`! -/
def validateRABreakLinkedStmt (plan : RALinkedPlan) (breakCtx : Option (Nat × List Nat)) :
    SWBreakStmt → List UInt8 → List (List UInt8) → Nat → List Nat → ScanValRes
  | .nop, cur, rest, pc, valid => .ok cur rest pc valid
  | .setConst dst imm, cur, rest, pc, valid =>
    match plan.loc? dst with
    | none => .err
    | some (.const imm') =>
      if imm == imm' then .ok cur rest pc (addUniqueNat dst valid) else .err
    | some (.reg r) =>
      match consumeLinkedInsts (emitMovImmInsts r imm) cur rest pc with
      | .err => .err
      | .ok c1 r1 pc1 => .ok c1 r1 pc1 (addUniqueNat dst (evictSameLoc plan dst valid))
    | some (.spill d) =>
      match consumeLinkedInsts (emitMovImmInsts .rax imm ++ [storeSpillInst d .rax]) cur rest pc with
      | .err => .err
      | .ok c1 r1 pc1 => .ok c1 r1 pc1 (addUniqueNat dst (evictSameLoc plan dst valid))
  | .copy dst src, cur, rest, pc, valid =>
    if valid.contains src then
      match plan.loc? src, plan.loc? dst with
      | some locSrc, some (.reg rDst) =>
        match consumeLinkedInsts (loadLocToRegInsts rDst locSrc) cur rest pc with
        | .err => .err
        | .ok c1 r1 pc1 => .ok c1 r1 pc1 (addUniqueNat dst (evictSameLoc plan dst valid))
      | some locSrc, some (.spill dDst) =>
        match consumeLinkedInsts (loadLocToRegInsts .rax locSrc ++ [storeSpillInst dDst .rax]) cur rest pc with
        | .err => .err
        | .ok c1 r1 pc1 => .ok c1 r1 pc1 (addUniqueNat dst (evictSameLoc plan dst valid))
      | _, _ => .err
    else .err
  | .binOp op dst lhs rhs, cur, rest, pc, valid =>
    if valid.contains lhs && valid.contains rhs then
      match plan.loc? lhs, plan.loc? rhs, plan.loc? dst with
      | some locL, some locR, some locD =>
        match storeRegToLocInsts .rax locD with
        | none => .err
        | some stInsts =>
          let insts := loadLocToRegInsts .rax locL ++ loadLocToRegInsts .rcx locR ++
                       binOpCoreInsts op ++ stInsts
          match consumeLinkedInsts insts cur rest pc with
          | .err => .err
          | .ok c1 r1 pc1 => .ok c1 r1 pc1 (addUniqueNat dst (evictSameLoc plan dst valid))
      | _, _, _ => .err
    else .err
  | .load rc lw dst base idx, cur, rest, pc, valid =>
    if rc == .ram && valid.contains base && valid.contains idx then
      match plan.loc? base, plan.loc? idx, plan.loc? dst with
      | some locB, some locI, some locD =>
        match storeRegToLocInsts .rax locD with
        | none => .err
        | some stInsts =>
          let insts := loadLocToRegInsts .rax locB ++ loadLocToRegInsts .rcx locI ++
                       [loadMemCoreInst lw] ++ stInsts
          match consumeLinkedInsts insts cur rest pc with
          | .err => .err
          | .ok c1 r1 pc1 => .ok c1 r1 pc1 (addUniqueNat dst (evictSameLoc plan dst valid))
      | _, _, _ => .err
    else .err
  | .store rc sw base idx val, cur, rest, pc, valid =>
    if rc == .ram && valid.contains base && valid.contains idx && valid.contains val then
      match plan.loc? base, plan.loc? idx, plan.loc? val with
      | some locB, some locI, some locV =>
        let insts := loadLocToRegInsts .rax locB ++ loadLocToRegInsts .rcx locI ++
                     loadLocToRegInsts .rdx locV ++ [storeMemCoreInst sw]
        match consumeLinkedInsts insts cur rest pc with
        | .err => .err
        | .ok c1 r1 pc1 => .ok c1 r1 pc1 valid
      | _, _, _ => .err
    else .err
  | .loadBE _ _ _ _ _, _, _, _, _ => .err
  | .storeBE _ _ _ _ _, _, _, _, _ => .err
  | .call _ _ _ _, _, _, _, _ => .err
  | .callSW _ _ _ _, _, _, _, _ => .err
  | .ifNz cond thenBody elseBody, cur, rest, pc, valid =>
    if valid.contains cond then
      match plan.loc? cond with
      | none => .err
      | some locC =>
        match consumeLinkedInsts (raTestInsts locC) cur rest pc with
        | .err => .err
        | .ok c1 r1 pc1 =>
          match consumeBytesAt [0x0f, 0x84] c1 r1 pc1 with
          | .err => .err
          | .ok c2 r2 pc2 =>
            match readRel32At c2 r2 pc2 with
            | .err => .err
            | .ok c3 r3 pcThenStart relToElse =>
              match validateRABreakLinkedStmt plan breakCtx thenBody c3 r3 pcThenStart valid with
              | .err => .err
              | .ok c4 r4 pcThenEnd validT =>
                match consumeBytesAt [0xe9] c4 r4 pcThenEnd with
                | .err => .err
                | .ok c5 r5 pc5 =>
                  match readRel32At c5 r5 pc5 with
                  | .err => .err
                  | .ok c6 r6 pcElseStart relToJoin =>
                    if applyRel32 pcThenStart relToElse == some pcElseStart then
                      match validateRABreakLinkedStmt plan breakCtx elseBody c6 r6 pcElseStart valid with
                      | .err => .err
                      | .ok c7 r7 pcJoin validE =>
                        if applyRel32 pcElseStart relToJoin == some pcJoin then
                          .ok c7 r7 pcJoin (listInterNat validT validE)
                        else .err
                    else .err
    else .err
  | .forLoop countSlot iterSlot body, cur, rest, pc, valid =>
    if valid.contains countSlot && swBreakSlotNotWritten countSlot body &&
       swBreakSlotNotWritten iterSlot body && (countSlot != iterSlot) then
      match plan.loc? countSlot, plan.loc? iterSlot with
      | some locCnt, some locIter =>
        let initInsts? : Option (List LinkedX86Inst) := match locIter with
          | .reg rIter => some [.base (.xorSelf32 rIter)]
          | .spill dIter => some [.base (.xorSelf32 .rax), storeSpillInst dIter .rax]
          | .const _ => none
        let incInsts? : Option (List LinkedX86Inst) := match locIter with
          | .reg rIter => some [.base (.incReg rIter)]
          | .spill dIter => some [loadSpillInst .rax dIter, .base (.incReg .rax), storeSpillInst dIter .rax]
          | .const _ => none
        match initInsts?, incInsts? with
        | some initInsts, some incInsts =>
          match consumeLinkedInsts initInsts cur rest pc with
          | .err => .err
          | .ok c1 r1 pcHead =>
            let loopInv := addUniqueNat iterSlot (evictSameLoc plan iterSlot valid)
            if loopInv.contains countSlot && loopInv.contains iterSlot then
              let cmpInsts := loadLocToRegInsts .rax locIter ++ loadLocToRegInsts .rcx locCnt ++
                              [.base (.cmpRR .rax .rcx)]
              match consumeLinkedInsts cmpInsts c1 r1 pcHead with
              | .err => .err
              | .ok c2 r2 pc2 =>
                match consumeBytesAt [0x0f, 0x83] c2 r2 pc2 with
                | .err => .err
                | .ok c3 r3 pc3 =>
                  match readRel32At c3 r3 pc3 with
                  | .err => .err
                  | .ok c4 r4 pcBodyStart relExit =>
                    match applyRel32 pcBodyStart relExit with
                    | none => .err
                    | some pcExitExpected =>
                      match validateRABreakLinkedStmt plan (some (pcExitExpected, loopInv))
                              body c4 r4 pcBodyStart loopInv with
                      | .err => .err
                      | .ok c5 r5 pcInc validBodyOut =>
                        if listSubsetNat loopInv validBodyOut then
                          match consumeLinkedInsts incInsts c5 r5 pcInc with
                          | .err => .err
                          | .ok c6 r6 pc6 =>
                            match consumeBytesAt [0xe9] c6 r6 pc6 with
                            | .err => .err
                            | .ok c7 r7 pc7 =>
                              match readRel32At c7 r7 pc7 with
                              | .err => .err
                              | .ok c8 r8 pcExit relBack =>
                                if pcExit == pcExitExpected &&
                                   applyRel32 pcExit relBack == some pcHead then
                                  .ok c8 r8 pcExit loopInv
                                else .err
                        else .err
            else .err
        | _, _ => .err
      | _, _ => .err
    else .err
  | .breakIf condSlot, cur, rest, pc, valid =>
    match breakCtx with
    | none => .err
    | some (pcExitExpected, loopInv) =>
      if valid.contains condSlot && listSubsetNat loopInv valid then
        match plan.loc? condSlot with
        | none => .err
        | some locC =>
          match consumeLinkedInsts (raTestInsts locC) cur rest pc with
          | .err => .err
          | .ok c1 r1 pc1 =>
            match consumeBytesAt [0x0f, 0x85] c1 r1 pc1 with
            | .err => .err
            | .ok c2 r2 pc2 =>
              match readRel32At c2 r2 pc2 with
              | .err => .err
              | .ok c3 r3 pcAfter relBreak =>
                if applyRel32 pcAfter relBreak == some pcExitExpected then
                  .ok c3 r3 pcAfter valid
                else .err
      else .err
  | .pair s1 s2, cur, rest, pc, valid =>
    match validateRABreakLinkedStmt plan breakCtx s1 cur rest pc valid with
    | .err => .err
    | .ok c1 r1 pc1 v1 => validateRABreakLinkedStmt plan breakCtx s2 c1 r1 pc1 v1

/-- **Master Independent Register-Allocation Validator with Bounded `break_if`:**
Validates the full machine binary (`imageChunks`) in a single streaming pass over `SWBreakProg`. -/
def validateRABreakLinked (prog : SWBreakProg) (plan : RALinkedPlan)
    (imageChunks : List (List UInt8)) : Bool :=
  if wfRABreakPlan plan prog then
    match consumeLinkedInsts (prologueSaveInsts plan) [] imageChunks 0 with
    | .err => false
    | .ok c1 r1 pc1 =>
      match validatePrologueArgs plan 0 raArgGprs c1 r1 pc1 [] with
      | .err => false
      | .ok c2 r2 pc2 valid0 =>
        match validateRABreakLinkedStmt plan none prog.body c2 r2 pc2 valid0 with
        | .err => false
        | .ok c3 r3 pc3 validEnd =>
          if validEnd.contains prog.retSlot then
            match plan.loc? prog.retSlot with
            | none => false
            | some retLoc =>
              match consumeLinkedInsts (epilogueRestoreInsts plan retLoc) c3 r3 pc3 with
              | .err => false
              | .ok c4 r4 _ => isEmptyChunks c4 r4
          else false
  else false

/-- Honest entry preconditions for executing a validated `SWBreakProg` binary. -/
def BreakEntryOK (prog : SWBreakProg) (plan : RALinkedPlan)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) : Prop :=
  raPlanCallerStack plan ≤ stackLimit ∧
  StackMemDisjoint init.rsp0 stackLimit init.readable writable ∧
  SWBreakStmtSafe [] init.readable writable prog.body
    (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }

/-- Complete machine-level postcondition for a verified `SWBreakProg` binary. -/
def BreakLinkedPost (prog : SWBreakProg) (plan : RALinkedPlan)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (post : RALinkedState) : Prop :=
  let spec := evalSWBreakProg prog [] init.rdi init.rsi init.rdx init.rcx init.mem0
  post.halted = true ∧
  post.retPc = init.retAddr ∧
  post.regs .rsp = init.rsp0 + 8#64 ∧
  post.regs .rax = spec.1 ∧
  (∀ a : BitVec 64, ¬ inStackRegion init.rsp0 stackLimit a → post.mem a = spec.2 a) ∧
  (∀ a : BitVec 64, unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem a = spec.2 a) ∧
  memFramePreserved init.mem0 (unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem) writable ∧
  post.regs .rbx = init.rbx0 ∧
  post.regs .rbp = init.rbp0 ∧
  post.regs .r12 = init.r12_0 ∧
  post.regs .r13 = init.r13_0 ∧
  post.regs .r14 = init.r14_0 ∧
  post.regs .r15 = init.r15_0 ∧
  post.peakStack ≤ raPlanCallerStack plan

/-! ### Section 3A: Cursor, Stack-Disjointness, and Instruction-Execution Lemmas -/

private theorem mem_listInterNat_b {x : Nat} {xs ys : List Nat} :
    x ∈ listInterNat xs ys ↔ x ∈ xs ∧ x ∈ ys := by
  simp [listInterNat, List.mem_filter]

private theorem mem_of_listSubsetNat_b {xs ys : List Nat} (h : listSubsetNat xs ys = true) :
    ∀ x ∈ xs, x ∈ ys := by
  intro x hx
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h x hx)

private theorem mem_addUniqueNat_b {x a : Nat} {xs : List Nat} :
    x ∈ addUniqueNat a xs ↔ x = a ∨ x ∈ xs := by
  unfold addUniqueNat
  cases hc : xs.contains a with
  | true =>
    have ha : a ∈ xs := List.contains_iff_mem.mp hc
    simp only [↓reduceIte]
    exact ⟨fun hx => Or.inr hx, fun h => h.elim (fun heq => heq ▸ ha) id⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]

private theorem mem_evictSameLoc_b {plan : RALinkedPlan} {dst s : Nat} {valid : List Nat}
    {dstLoc : RALinkedSlotLoc} (hdst : plan.loc? dst = some dstLoc) :
    s ∈ evictSameLoc plan dst valid ↔
      s ∈ valid ∧ ∃ sLoc, plan.loc? s = some sLoc ∧ dstLoc.samePhysicalLoc sLoc = false := by
  unfold evictSameLoc
  rw [hdst]
  simp only [List.mem_filter]
  constructor
  · rintro ⟨hs, hf⟩
    cases hloc : plan.loc? s with
    | none => rw [hloc] at hf; cases hf
    | some sLoc =>
      rw [hloc] at hf
      exact ⟨hs, sLoc, rfl, by simpa using hf⟩
  · rintro ⟨hs, sLoc, hloc, hne⟩
    exact ⟨hs, by simp [hloc, hne]⟩

private theorem popOneByte_sound_b :
    ∀ (cur : List UInt8) (rest : List (List UInt8)) (b : UInt8) (c' : List UInt8) (r' : List (List UInt8)),
      popOneByte cur rest = some (b, c', r') →
      cur ++ rest.flatten = b :: (c' ++ r'.flatten)
  | b0 :: bs0, rest, b, c', r', h => by
      simp only [popOneByte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
  | [], [], _, _, _, h => by simp [popOneByte] at h
  | [], [] :: rs, b, c', r', h => by
      simp only [popOneByte] at h
      simpa [List.flatten] using popOneByte_sound_b [] rs b c' r' h
  | [], (b0 :: bs0) :: rs, b, c', r', h => by
      simp only [popOneByte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl

private theorem u32ToLeBytes_leBytesToU32_b (b0 b1 b2 b3 : UInt8) :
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

private theorem popFromRest_sound_b :
    ∀ (rest : List (List UInt8)) (b : UInt8) (bs : List UInt8) (rs : List (List UInt8)),
      X86_64CallLinkSem.popFromRest rest = .some b bs rs →
      rest.flatten = b :: (bs ++ rs.flatten)
  | [], _, _, _, h => by simp [X86_64CallLinkSem.popFromRest] at h
  | (b0 :: bs0) :: cs, b, bs, rs, h => by
    simp only [X86_64CallLinkSem.popFromRest, X86_64CallLinkSem.PopRes.some.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  | [] :: cs, b, bs, rs, h => by
    simp only [X86_64CallLinkSem.popFromRest] at h
    simpa [List.flatten] using popFromRest_sound_b cs b bs rs h

private theorem consumeBytes_sound_b (expected : List UInt8) :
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
      cases hp : X86_64CallLinkSem.popFromRest rest with
      | none => rw [hp] at h; cases h
      | some b bs rs =>
        rw [hp] at h; dsimp only at h
        cases hbeq : (b == e) with
        | false => rw [hbeq] at h; simp at h
        | true =>
          rw [hbeq] at h; simp only [↓reduceIte] at h
          have hbe : b = e := eq_of_beq hbeq; subst hbe
          have hpop := popFromRest_sound_b rest b bs rs hp
          have htail := ih bs rs cur' rest' h
          simp only [List.nil_append, hpop, htail, List.cons_append]

private theorem cursorMatches_consumeAt_b {code : List UInt8}
    {cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' : Nat}
    {expected : List UInt8}
    (hm : CursorMatches code cur rest pc)
    (hcon : consumeBytesAt expected cur rest pc = .ok cur' rest' pc') :
    hasBytesAt code pc expected ∧ CursorMatches code cur' rest' pc' ∧
    pc' = pc + expected.length := by
  rcases hm with ⟨hdrop, hle⟩
  unfold consumeBytesAt at hcon
  cases hc : consumeBytes expected cur rest with
  | err => rw [hc] at hcon; cases hcon
  | ok c1 r1 =>
    rw [hc] at hcon; dsimp only at hcon
    split at hcon
    · injection hcon with he1 he2 he3; subst he1 he2 he3
      have hcat := consumeBytes_sound_b expected cur rest c1 r1 hc
      have hdropEq : code.drop pc = expected ++ (c1 ++ r1.flatten) := by
        rw [hdrop, hcat]
      have hlen : pc + expected.length ≤ code.length := by
        have hl := congrArg List.length hdropEq
        simp only [List.length_drop, List.length_append] at hl
        omega
      have hdropAfter : code.drop (pc + expected.length) = c1 ++ r1.flatten := by
        rw [← List.drop_drop, hdropEq, List.drop_left]
      exact ⟨by unfold hasBytesAt; rw [hdropEq, hdropAfter], ⟨hdropAfter, hlen⟩, rfl⟩
    · cases hcon

private theorem readRel32At_sound_b {code : List UInt8}
    {cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' : Nat} {rel32 : BitVec 32}
    (hm : CursorMatches code cur rest pc)
    (h : readRel32At cur rest pc = .ok cur' rest' pc' rel32) :
    ∃ b0 b1 b2 b3 : UInt8,
      rel32 = leBytesToU32 b0 b1 b2 b3 ∧
      hasBytesAt code pc [b0, b1, b2, b3] ∧
      CursorMatches code cur' rest' pc' ∧
      pc' = pc + 4 := by
  rcases hm with ⟨hdrop, hle⟩
  unfold readRel32At at h
  cases h0 : popOneByte cur rest with
  | none => rw [h0] at h; cases h
  | some p0 =>
    rcases p0 with ⟨b0, c0, r0⟩; rw [h0] at h; dsimp only at h
    cases h1 : popOneByte c0 r0 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨b1, c1, r1⟩; rw [h1] at h; dsimp only at h
      cases h2 : popOneByte c1 r1 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨b2, c2, r2⟩; rw [h2] at h; dsimp only at h
        cases h3 : popOneByte c2 r2 with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rcases p3 with ⟨b3, c3, r3⟩; rw [h3] at h; dsimp only at h
          split at h
          · injection h with he1 he2 he3 he4; subst he1 he2 he3 he4
            have hcat := popOneByte_sound_b cur rest b0 c0 r0 h0
            rw [popOneByte_sound_b c0 r0 b1 c1 r1 h1,
                popOneByte_sound_b c1 r1 b2 c2 r2 h2,
                popOneByte_sound_b c2 r2 b3 c3 r3 h3] at hcat
            have hdropEq : code.drop pc = [b0, b1, b2, b3] ++ (c3 ++ r3.flatten) := by
              rw [hdrop, hcat]; rfl
            have hlen : pc + 4 ≤ code.length := by
              have hl := congrArg List.length hdropEq
              simp only [List.length_drop, List.length_append, List.length_cons, List.length_nil] at hl
              omega
            have hdropAfter : code.drop (pc + 4) = c3 ++ r3.flatten := by
              rw [← List.drop_drop, hdropEq]; rfl
            exact ⟨b0, b1, b2, b3, rfl, by unfold hasBytesAt; rw [hdropEq]; exact congrArg ([b0, b1, b2, b3] ++ ·) hdropAfter.symm,
              ⟨hdropAfter, hlen⟩, rfl⟩
          · cases h

private theorem hasBytesAt_append_b {img a b : List UInt8} {pc : Nat}
    (ha : hasBytesAt img pc a) (hb : hasBytesAt img (pc + a.length) b) :
    hasBytesAt img pc (a ++ b) :=
  X86_64CallLinkSem.hasBytesAt_append.mpr ⟨ha, hb⟩

private theorem hasBytesAt_jcc_of_readRel32_b {img cur c1 c2 : List UInt8}
    {rest r1 r2 : List (List UInt8)} {pc pc1 pc2 : Nat} {cc : CondCode} {rel32 : BitVec 32}
    (hm : CursorMatches img cur rest pc)
    (hop : consumeBytesAt [0x0f, X86_64RegAllocSem.ccJccOp2 cc] cur rest pc = .ok c1 r1 pc1)
    (hrel : readRel32At c1 r1 pc1 = .ok c2 r2 pc2 rel32) :
    hasBytesAt img pc (encodeLinkedInst (.base (.jccRel32 cc rel32))) ∧
    CursorMatches img c2 r2 pc2 ∧ pc2 = pc + 6 := by
  obtain ⟨hb1, hm1, hpc1⟩ := cursorMatches_consumeAt_b hm hop
  obtain ⟨b0, b1, b2, b3, hrelEq, hb2, hm2, hpc2⟩ := readRel32At_sound_b hm1 hrel
  have hu32 : u32ToLeBytes rel32 = [b0, b1, b2, b3] := by
    rw [hrelEq]; exact u32ToLeBytes_leBytesToU32_b b0 b1 b2 b3
  have henc : encodeLinkedInst (.base (.jccRel32 cc rel32)) =
      [0x0f, X86_64RegAllocSem.ccJccOp2 cc] ++ [b0, b1, b2, b3] := by
    simp [encodeLinkedInst, encodeInst, hu32]
  rw [henc]; rw [hpc1] at hb2
  exact ⟨hasBytesAt_append_b hb1 hb2, hm2, by simp only [List.length_cons, List.length_nil] at hpc1; omega⟩

private theorem hasBytesAt_jmp_of_readRel32_b {img cur c1 c2 : List UInt8}
    {rest r1 r2 : List (List UInt8)} {pc pc1 pc2 : Nat} {rel32 : BitVec 32}
    (hm : CursorMatches img cur rest pc)
    (hop : consumeBytesAt [0xe9] cur rest pc = .ok c1 r1 pc1)
    (hrel : readRel32At c1 r1 pc1 = .ok c2 r2 pc2 rel32) :
    hasBytesAt img pc (encodeLinkedInst (.base (.jmpRel32 rel32))) ∧
    CursorMatches img c2 r2 pc2 ∧ pc2 = pc + 5 := by
  obtain ⟨hb1, hm1, hpc1⟩ := cursorMatches_consumeAt_b hm hop
  obtain ⟨b0, b1, b2, b3, hrelEq, hb2, hm2, hpc2⟩ := readRel32At_sound_b hm1 hrel
  have hu32 : u32ToLeBytes rel32 = [b0, b1, b2, b3] := by
    rw [hrelEq]; exact u32ToLeBytes_leBytesToU32_b b0 b1 b2 b3
  have henc : encodeLinkedInst (.base (.jmpRel32 rel32)) = [0xe9] ++ [b0, b1, b2, b3] := by
    simp [encodeLinkedInst, encodeInst, hu32]
  rw [henc]; rw [hpc1] at hb2
  exact ⟨hasBytesAt_append_b hb1 hb2, hm2, by simp only [List.length_cons, List.length_nil] at hpc1; omega⟩

private theorem consumeLinkedInsts_append_b :
    ∀ {xs ys : List LinkedX86Inst} {cur cEnd : List UInt8}
      {rest rEnd : List (List UInt8)} {pc pcEnd : Nat},
      consumeLinkedInsts (xs ++ ys) cur rest pc = .ok cEnd rEnd pcEnd →
      ∃ cMid rMid pcMid,
        consumeLinkedInsts xs cur rest pc = .ok cMid rMid pcMid ∧
        consumeLinkedInsts ys cMid rMid pcMid = .ok cEnd rEnd pcEnd
  | [], _, cur, _, rest, _, pc, _, h => ⟨cur, rest, pc, rfl, h⟩
  | x :: xs, ys, cur, cEnd, rest, rEnd, pc, pcEnd, h => by
      simp only [List.cons_append, consumeLinkedInsts] at h
      cases hc : consumeBytesAt (encodeLinkedInst x) cur rest pc with
      | err => rw [hc] at h; cases h
      | ok c1 r1 pc1 =>
        rw [hc] at h
        obtain ⟨cM, rM, pcM, h1, h2⟩ := consumeLinkedInsts_append_b (xs := xs) (ys := ys) h
        exact ⟨cM, rM, pcM, by simp [consumeLinkedInsts, hc, h1], h2⟩

private theorem consumeLinkedInsts_cursor_b :
    ∀ {insts : List LinkedX86Inst} {img cur cEnd : List UInt8}
      {rest rEnd : List (List UInt8)} {pc pcEnd : Nat},
      CursorMatches img cur rest pc →
      consumeLinkedInsts insts cur rest pc = .ok cEnd rEnd pcEnd →
      CursorMatches img cEnd rEnd pcEnd
  | [], _, _, _, _, _, _, _, hm, h => by
      simp only [consumeLinkedInsts, ScanResPc.ok.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; exact hm
  | x :: xs, _, cur, cEnd, rest, rEnd, pc, pcEnd, hm, h => by
      simp only [consumeLinkedInsts] at h
      cases hc : consumeBytesAt (encodeLinkedInst x) cur rest pc with
      | err => rw [hc] at h; cases h
      | ok c1 r1 pc1 =>
        rw [hc] at h
        obtain ⟨_, hm1, _⟩ := cursorMatches_consumeAt_b hm hc
        exact consumeLinkedInsts_cursor_b hm1 h

private theorem validateRABreakLinkedStmt_cursor {img : List UInt8} {pl : RALinkedPlan}
    (s : SWBreakStmt) :
    ∀ {breakCtx cur cEnd rest rEnd pc pcEnd valid validEnd},
      CursorMatches img cur rest pc →
      validateRABreakLinkedStmt pl breakCtx s cur rest pc valid = .ok cEnd rEnd pcEnd validEnd →
      CursorMatches img cEnd rEnd pcEnd := by
  induction s with
  | nop =>
    intro _ _ _ _ _ _ _ _ _ hm h
    simp only [validateRABreakLinkedStmt, ScanValRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact hm
  | setConst dst imm =>
    intro _ cur _ rest _ pc _ _ _ hm h
    simp only [validateRABreakLinkedStmt] at h
    cases hloc : pl.loc? dst with
    | none => rw [hloc] at h; cases h
    | some loc =>
      rw [hloc] at h; cases loc with
      | const imm' =>
        dsimp only at h
        split at h
        · injection h with e1 e2 e3 _; subst e1 e2 e3; exact hm
        · cases h
      | reg r =>
        dsimp only at h
        cases hc : consumeLinkedInsts (emitMovImmInsts r imm) cur rest pc with
        | err => rw [hc] at h; cases h
        | ok c1 r1 pc1 =>
          rw [hc] at h; injection h with e1 e2 e3 _; subst e1 e2 e3
          exact consumeLinkedInsts_cursor_b hm hc
      | spill d =>
        dsimp only at h
        cases hc : consumeLinkedInsts (emitMovImmInsts .rax imm ++ [storeSpillInst d .rax]) cur rest pc with
        | err => rw [hc] at h; cases h
        | ok c1 r1 pc1 =>
          rw [hc] at h; injection h with e1 e2 e3 _; subst e1 e2 e3
          exact consumeLinkedInsts_cursor_b hm hc
  | copy dst src =>
    intro _ cur _ rest _ pc _ _ _ hm h
    simp only [validateRABreakLinkedStmt] at h
    split at h
    · cases h1 : pl.loc? src with
      | none => rw [h1] at h; cases h
      | some lS =>
        rw [h1] at h
        cases h2 : pl.loc? dst with
        | none => rw [h2] at h; cases h
        | some lD =>
          rw [h2] at h
          cases lD with
          | const _ => cases h
          | reg rDst =>
            dsimp only at h
            cases hc : consumeLinkedInsts (loadLocToRegInsts rDst lS) cur rest pc with
            | err => rw [hc] at h; cases h
            | ok c1 r1 pc1 =>
              rw [hc] at h; injection h with e1 e2 e3 _; subst e1 e2 e3
              exact consumeLinkedInsts_cursor_b hm hc
          | spill dDst =>
            dsimp only at h
            cases hc : consumeLinkedInsts (loadLocToRegInsts .rax lS ++ [storeSpillInst dDst .rax]) cur rest pc with
            | err => rw [hc] at h; cases h
            | ok c1 r1 pc1 =>
              rw [hc] at h; injection h with e1 e2 e3 _; subst e1 e2 e3
              exact consumeLinkedInsts_cursor_b hm hc
    · cases h
  | binOp op dst lhs rhs =>
    intro _ cur _ rest _ pc _ _ _ hm h
    simp only [validateRABreakLinkedStmt] at h
    split at h
    · cases h1 : pl.loc? lhs with
      | none => rw [h1] at h; cases h
      | some lL =>
        rw [h1] at h
        cases h2 : pl.loc? rhs with
        | none => rw [h2] at h; cases h
        | some lR =>
          rw [h2] at h
          cases h3 : pl.loc? dst with
          | none => rw [h3] at h; cases h
          | some lD =>
            rw [h3] at h; dsimp only at h
            cases hst : storeRegToLocInsts .rax lD with
            | none => rw [hst] at h; cases h
            | some stInsts =>
              rw [hst] at h; dsimp only at h
              cases hc : consumeLinkedInsts (loadLocToRegInsts .rax lL ++ loadLocToRegInsts .rcx lR ++
                  binOpCoreInsts op ++ stInsts) cur rest pc with
              | err => rw [hc] at h; cases h
              | ok c1 r1 pc1 =>
                rw [hc] at h; injection h with e1 e2 e3 _; subst e1 e2 e3
                exact consumeLinkedInsts_cursor_b hm hc
    · cases h
  | load rc lw dst base idx =>
    intro _ cur _ rest _ pc _ _ _ hm h
    simp only [validateRABreakLinkedStmt] at h
    split at h
    · cases h1 : pl.loc? base with
      | none => rw [h1] at h; cases h
      | some lB =>
        rw [h1] at h
        cases h2 : pl.loc? idx with
        | none => rw [h2] at h; cases h
        | some lI =>
          rw [h2] at h
          cases h3 : pl.loc? dst with
          | none => rw [h3] at h; cases h
          | some lD =>
            rw [h3] at h; dsimp only at h
            cases hst : storeRegToLocInsts .rax lD with
            | none => rw [hst] at h; cases h
            | some stInsts =>
              rw [hst] at h; dsimp only at h
              cases hc : consumeLinkedInsts (loadLocToRegInsts .rax lB ++ loadLocToRegInsts .rcx lI ++
                  [loadMemCoreInst lw] ++ stInsts) cur rest pc with
              | err => rw [hc] at h; cases h
              | ok c1 r1 pc1 =>
                rw [hc] at h; injection h with e1 e2 e3 _; subst e1 e2 e3
                exact consumeLinkedInsts_cursor_b hm hc
    · cases h
  | store rc sw base idx val =>
    intro _ cur _ rest _ pc _ _ _ hm h
    simp only [validateRABreakLinkedStmt] at h
    split at h
    · cases h1 : pl.loc? base with
      | none => rw [h1] at h; cases h
      | some lB =>
        rw [h1] at h
        cases h2 : pl.loc? idx with
        | none => rw [h2] at h; cases h
        | some lI =>
          rw [h2] at h
          cases h3 : pl.loc? val with
          | none => rw [h3] at h; cases h
          | some lV =>
            rw [h3] at h; dsimp only at h
            cases hc : consumeLinkedInsts (loadLocToRegInsts .rax lB ++ loadLocToRegInsts .rcx lI ++
                loadLocToRegInsts .rdx lV ++ [storeMemCoreInst sw]) cur rest pc with
            | err => rw [hc] at h; cases h
            | ok c1 r1 pc1 =>
              rw [hc] at h; injection h with e1 e2 e3 _; subst e1 e2 e3
              exact consumeLinkedInsts_cursor_b hm hc
    · cases h
  | loadBE _ _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ h; simp [validateRABreakLinkedStmt] at h
  | storeBE _ _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ h; simp [validateRABreakLinkedStmt] at h
  | call _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ h; simp [validateRABreakLinkedStmt] at h
  | callSW _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ h; simp [validateRABreakLinkedStmt] at h
  | ifNz cond t e iht ihe =>
    intro bctx cur _ rest _ pc _ valid _ hm h
    simp only [validateRABreakLinkedStmt] at h
    split at h
    · cases hloc : pl.loc? cond with
      | none => rw [hloc] at h; cases h
      | some locC =>
        rw [hloc] at h; dsimp only at h
        cases hts : consumeLinkedInsts (raTestInsts locC) cur rest pc with
        | err => rw [hts] at h; cases h
        | ok c1 r1 pc1 =>
          rw [hts] at h; dsimp only at h; have hm1 := consumeLinkedInsts_cursor_b hm hts
          cases hje : consumeBytesAt [0x0f, 0x84] c1 r1 pc1 with
          | err => rw [hje] at h; cases h
          | ok c2 r2 pc2 =>
            rw [hje] at h; dsimp only at h; obtain ⟨_, hm2, _⟩ := cursorMatches_consumeAt_b hm1 hje
            cases hr1 : readRel32At c2 r2 pc2 with
            | err => rw [hr1] at h; cases h
            | ok c3 r3 pc3 _ =>
              rw [hr1] at h; dsimp only at h; obtain ⟨_, _, _, _, _, _, hm3, _⟩ := readRel32At_sound_b hm2 hr1
              cases hvt : validateRABreakLinkedStmt pl bctx t c3 r3 pc3 valid with
              | err => rw [hvt] at h; cases h
              | ok c4 r4 pc4 _ =>
                rw [hvt] at h; dsimp only at h; have hm4 := iht hm3 hvt
                cases hjm : consumeBytesAt [0xe9] c4 r4 pc4 with
                | err => rw [hjm] at h; cases h
                | ok c5 r5 pc5 =>
                  rw [hjm] at h; dsimp only at h; obtain ⟨_, hm5, _⟩ := cursorMatches_consumeAt_b hm4 hjm
                  cases hr2 : readRel32At c5 r5 pc5 with
                  | err => rw [hr2] at h; cases h
                  | ok c6 r6 pc6 _ =>
                    rw [hr2] at h; dsimp only at h; obtain ⟨_, _, _, _, _, _, hm6, _⟩ := readRel32At_sound_b hm5 hr2
                    split at h
                    · cases hve : validateRABreakLinkedStmt pl bctx e c6 r6 pc6 valid with
                      | err => rw [hve] at h; cases h
                      | ok c7 r7 pc7 _ =>
                        rw [hve] at h; dsimp only at h; have hm7 := ihe hm6 hve
                        split at h
                        · injection h with e1 e2 e3 _; subst e1 e2 e3; exact hm7
                        · cases h
                    · cases h
    · cases h
  | forLoop cnt it body ihb =>
    intro _ cur _ rest _ pc _ valid _ hm h
    simp only [validateRABreakLinkedStmt] at h
    split at h
    · cases h1 : pl.loc? cnt with
      | none => rw [h1] at h; cases h
      | some lC =>
        rw [h1] at h
        cases h2 : pl.loc? it with
        | none => rw [h2] at h; cases h
        | some lI =>
          rw [h2] at h
          cases lI with
          | const _ => cases h
          | reg rIt =>
            dsimp only at h
            cases hi : consumeLinkedInsts [.base (.xorSelf32 rIt)] cur rest pc with
            | err => rw [hi] at h; cases h
            | ok c1 r1 pc1 =>
              rw [hi] at h; dsimp only at h; have hm1 := consumeLinkedInsts_cursor_b hm hi
              split at h
              · cases hcm : consumeLinkedInsts (loadLocToRegInsts .rax (.reg rIt) ++ loadLocToRegInsts .rcx lC ++ [.base (.cmpRR .rax .rcx)]) c1 r1 pc1 with
                | err => rw [hcm] at h; cases h
                | ok c2 r2 pc2 =>
                  rw [hcm] at h; dsimp only at h; have hm2 := consumeLinkedInsts_cursor_b hm1 hcm
                  cases hja : consumeBytesAt [0x0f, 0x83] c2 r2 pc2 with
                  | err => rw [hja] at h; cases h
                  | ok c3 r3 pc3 =>
                    rw [hja] at h; dsimp only at h; obtain ⟨_, hm3, _⟩ := cursorMatches_consumeAt_b hm2 hja
                    cases hr1 : readRel32At c3 r3 pc3 with
                    | err => rw [hr1] at h; cases h
                    | ok c4 r4 pc4 relE =>
                      rw [hr1] at h; dsimp only at h; obtain ⟨_, _, _, _, _, _, hm4, _⟩ := readRel32At_sound_b hm3 hr1
                      cases ha1 : applyRel32 pc4 relE with
                      | none => rw [ha1] at h; cases h
                      | some pcE =>
                        rw [ha1] at h; dsimp only at h
                        cases hvb : validateRABreakLinkedStmt pl (some (pcE, addUniqueNat it (evictSameLoc pl it valid))) body c4 r4 pc4 (addUniqueNat it (evictSameLoc pl it valid)) with
                        | err => rw [hvb] at h; cases h
                        | ok c5 r5 pc5 _ =>
                          rw [hvb] at h; dsimp only at h; have hm5 := ihb hm4 hvb
                          split at h
                          · cases hin : consumeLinkedInsts [.base (.incReg rIt)] c5 r5 pc5 with
                            | err => rw [hin] at h; cases h
                            | ok c6 r6 pc6 =>
                              rw [hin] at h; dsimp only at h; have hm6 := consumeLinkedInsts_cursor_b hm5 hin
                              cases hjm : consumeBytesAt [0xe9] c6 r6 pc6 with
                              | err => rw [hjm] at h; cases h
                              | ok c7 r7 pc7 =>
                                rw [hjm] at h; dsimp only at h; obtain ⟨_, hm7, _⟩ := cursorMatches_consumeAt_b hm6 hjm
                                cases hr2 : readRel32At c7 r7 pc7 with
                                | err => rw [hr2] at h; cases h
                                | ok c8 r8 pc8 _ =>
                                  rw [hr2] at h; dsimp only at h; obtain ⟨_, _, _, _, _, _, hm8, _⟩ := readRel32At_sound_b hm7 hr2
                                  split at h
                                  · injection h with e1 e2 e3 _; subst e1 e2 e3; exact hm8
                                  · cases h
                          · cases h
              · cases h
          | spill dIt =>
            dsimp only at h
            cases hi : consumeLinkedInsts [.base (.xorSelf32 .rax), storeSpillInst dIt .rax] cur rest pc with
            | err => rw [hi] at h; cases h
            | ok c1 r1 pc1 =>
              rw [hi] at h; dsimp only at h; have hm1 := consumeLinkedInsts_cursor_b hm hi
              split at h
              · cases hcm : consumeLinkedInsts (loadLocToRegInsts .rax (.spill dIt) ++ loadLocToRegInsts .rcx lC ++ [.base (.cmpRR .rax .rcx)]) c1 r1 pc1 with
                | err => rw [hcm] at h; cases h
                | ok c2 r2 pc2 =>
                  rw [hcm] at h; dsimp only at h; have hm2 := consumeLinkedInsts_cursor_b hm1 hcm
                  cases hja : consumeBytesAt [0x0f, 0x83] c2 r2 pc2 with
                  | err => rw [hja] at h; cases h
                  | ok c3 r3 pc3 =>
                    rw [hja] at h; dsimp only at h; obtain ⟨_, hm3, _⟩ := cursorMatches_consumeAt_b hm2 hja
                    cases hr1 : readRel32At c3 r3 pc3 with
                    | err => rw [hr1] at h; cases h
                    | ok c4 r4 pc4 relE =>
                      rw [hr1] at h; dsimp only at h; obtain ⟨_, _, _, _, _, _, hm4, _⟩ := readRel32At_sound_b hm3 hr1
                      cases ha1 : applyRel32 pc4 relE with
                      | none => rw [ha1] at h; cases h
                      | some pcE =>
                        rw [ha1] at h; dsimp only at h
                        cases hvb : validateRABreakLinkedStmt pl (some (pcE, addUniqueNat it (evictSameLoc pl it valid))) body c4 r4 pc4 (addUniqueNat it (evictSameLoc pl it valid)) with
                        | err => rw [hvb] at h; cases h
                        | ok c5 r5 pc5 _ =>
                          rw [hvb] at h; dsimp only at h; have hm5 := ihb hm4 hvb
                          split at h
                          · cases hin : consumeLinkedInsts [loadSpillInst .rax dIt, .base (.incReg .rax), storeSpillInst dIt .rax] c5 r5 pc5 with
                            | err => rw [hin] at h; cases h
                            | ok c6 r6 pc6 =>
                              rw [hin] at h; dsimp only at h; have hm6 := consumeLinkedInsts_cursor_b hm5 hin
                              cases hjm : consumeBytesAt [0xe9] c6 r6 pc6 with
                              | err => rw [hjm] at h; cases h
                              | ok c7 r7 pc7 =>
                                rw [hjm] at h; dsimp only at h; obtain ⟨_, hm7, _⟩ := cursorMatches_consumeAt_b hm6 hjm
                                cases hr2 : readRel32At c7 r7 pc7 with
                                | err => rw [hr2] at h; cases h
                                | ok c8 r8 pc8 _ =>
                                  rw [hr2] at h; dsimp only at h; obtain ⟨_, _, _, _, _, _, hm8, _⟩ := readRel32At_sound_b hm7 hr2
                                  split at h
                                  · injection h with e1 e2 e3 _; subst e1 e2 e3; exact hm8
                                  · cases h
                          · cases h
              · cases h
    · cases h
  | breakIf condSlot =>
    intro bctx cur _ rest _ pc _ _ _ hm h
    simp only [validateRABreakLinkedStmt] at h
    cases bctx with
    | none => cases h
    | some ctx =>
      rcases ctx with ⟨pcE, lInv⟩; dsimp only at h
      split at h
      · cases hloc : pl.loc? condSlot with
        | none => rw [hloc] at h; cases h
        | some locC =>
          rw [hloc] at h; dsimp only at h
          cases hts : consumeLinkedInsts (raTestInsts locC) cur rest pc with
          | err => rw [hts] at h; cases h
          | ok c1 r1 pc1 =>
            rw [hts] at h; dsimp only at h; have hm1 := consumeLinkedInsts_cursor_b hm hts
            cases hj : consumeBytesAt [0x0f, 0x85] c1 r1 pc1 with
            | err => rw [hj] at h; cases h
            | ok c2 r2 pc2 =>
              rw [hj] at h; dsimp only at h; obtain ⟨_, hm2, _⟩ := cursorMatches_consumeAt_b hm1 hj
              cases hr : readRel32At c2 r2 pc2 with
              | err => rw [hr] at h; cases h
              | ok c3 r3 pc3 _ =>
                rw [hr] at h; dsimp only at h; obtain ⟨_, _, _, _, _, _, hm3, _⟩ := readRel32At_sound_b hm2 hr
                split at h
                · injection h with e1 e2 e3 _; subst e1 e2 e3; exact hm3
                · cases h
      · cases h
  | pair s1 s2 ih1 ih2 =>
    intro bctx cur _ rest _ pc _ valid _ hm h
    simp only [validateRABreakLinkedStmt] at h
    cases h1 : validateRABreakLinkedStmt pl bctx s1 cur rest pc valid with
    | err => rw [h1] at h; cases h
    | ok c1 r1 pc1 v1 =>
      rw [h1] at h; exact ih2 (ih1 hm h1) h


/-! ### Section 3B: Low-Level Execution, Prologue/Epilogue, Loop & Statement Soundness -/

private theorem bv64_sub_ofNat_sub_ofNat_b (x : BitVec 64) (a b : Nat) :
    x - BitVec.ofNat 64 a - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.sub_sub]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem stackSlot_disjoint_of_diff_b (rsp0 : BitVec 64) {off1 off2 : Nat}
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
          = ((rsp0 - BitVec.ofNat 64 off1) + BitVec.ofNat 64 off1) + (BitVec.ofNat 64 off2 + BitVec.ofNat 64 k1) := by
            ac_rfl
        _ = rsp0 + (BitVec.ofNat 64 off2 + BitVec.ofNat 64 k1) := by rw [ha]
    have h2eq : (rsp0 - BitVec.ofNat 64 off2 + BitVec.ofNat 64 k2) +
        (BitVec.ofNat 64 off1 + BitVec.ofNat 64 off2) =
        rsp0 + (BitVec.ofNat 64 off1 + BitVec.ofNat 64 k2) := by
      have hb : (rsp0 - BitVec.ofNat 64 off2) + BitVec.ofNat 64 off2 = rsp0 := BitVec.sub_add_cancel _ _
      calc (rsp0 - BitVec.ofNat 64 off2 + BitVec.ofNat 64 k2) + (BitVec.ofNat 64 off1 + BitVec.ofNat 64 off2)
          = ((rsp0 - BitVec.ofNat 64 off2) + BitVec.ofNat 64 off2) + (BitVec.ofNat 64 off1 + BitVec.ofNat 64 k2) := by
            ac_rfl
        _ = rsp0 + (BitVec.ofNat 64 off1 + BitVec.ofNat 64 k2) := by rw [hb]
    have hsum := congrArg (fun z => z + (BitVec.ofNat 64 off1 + BitVec.ofNat 64 off2)) heq
    rw [h1eq, h2eq] at hsum
    have hsub := congrArg (fun z => z - rsp0) hsum
    simpa [BitVec.add_comm, BitVec.add_sub_cancel] using hsub
  have hnat := congrArg BitVec.toNat hcancel
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

private theorem stackSlot_in_callerFrame_b (rsp0 : BitVec 64) {callerStack off : Nat}
    (_hlim : callerStack + 8 < 2 ^ 64) (hoff : off ≤ callerStack) :
    ∀ k : Nat, k < 8 →
      inAddrRange (rsp0 - BitVec.ofNat 64 callerStack) (callerStack + 8)
        ((rsp0 - BitVec.ofNat 64 off) + BitVec.ofNat 64 k) := by
  intro k hk
  refine ⟨callerStack - off + k, by omega, ?_⟩
  have hsum : BitVec.ofNat 64 off + BitVec.ofNat 64 (callerStack - off) = BitVec.ofNat 64 callerStack := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.add_sub_of_le hoff]
  have hsum2 : BitVec.ofNat 64 (callerStack - off + k) =
      BitVec.ofNat 64 (callerStack - off) + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod]
  rw [hsum2, ← BitVec.add_assoc]
  congr 1
  calc rsp0 - BitVec.ofNat 64 off
      = (rsp0 - BitVec.ofNat 64 off) - BitVec.ofNat 64 (callerStack - off) +
          BitVec.ofNat 64 (callerStack - off) := by rw [BitVec.sub_add_cancel]
    _ = rsp0 - (BitVec.ofNat 64 off + BitVec.ofNat 64 (callerStack - off)) +
          BitVec.ofNat 64 (callerStack - off) := by rw [BitVec.sub_sub]
    _ = rsp0 - BitVec.ofNat 64 callerStack + BitVec.ofNat 64 (callerStack - off) := by rw [hsum]

private theorem callerFrame_sub_stackRegion_b {rsp0 : BitVec 64} {callerStack stackLimit : Nat}
    (_hlim : stackLimit + 8 < 2 ^ 64) (hle : callerStack ≤ stackLimit) {a : BitVec 64}
    (hin : inAddrRange (rsp0 - BitVec.ofNat 64 callerStack) (callerStack + 8) a) :
    inStackRegion rsp0 stackLimit a := by
  rcases hin with ⟨off, hoff, rfl⟩
  refine ⟨stackLimit - callerStack + off, by omega, ?_⟩
  have hsum : BitVec.ofNat 64 callerStack + BitVec.ofNat 64 (stackLimit - callerStack) =
      BitVec.ofNat 64 stackLimit := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.add_sub_of_le hle]
  have hsum2 : BitVec.ofNat 64 (stackLimit - callerStack + off) =
      BitVec.ofNat 64 (stackLimit - callerStack) + BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod]
  rw [hsum2, ← BitVec.add_assoc]
  congr 1
  calc rsp0 - BitVec.ofNat 64 callerStack
      = (rsp0 - BitVec.ofNat 64 callerStack) - BitVec.ofNat 64 (stackLimit - callerStack) +
          BitVec.ofNat 64 (stackLimit - callerStack) := by rw [BitVec.sub_add_cancel]
    _ = rsp0 - (BitVec.ofNat 64 callerStack + BitVec.ofNat 64 (stackLimit - callerStack)) +
          BitVec.ofNat 64 (stackLimit - callerStack) := by rw [BitVec.sub_sub]
    _ = rsp0 - BitVec.ofNat 64 stackLimit + BitVec.ofNat 64 (stackLimit - callerStack) := by rw [hsum]

private theorem writeStackSlot_outside_stack_b {rsp0 : BitVec 64} {callerStack stackLimit off : Nat}
    (hlim : stackLimit + 8 < 2 ^ 64) (hle : callerStack ≤ stackLimit) (hoff : off ≤ callerStack)
    (mem : Mem) (val a : BitVec 64) (hout : ¬ inStackRegion rsp0 stackLimit a) :
    writeMem64Le mem (rsp0 - BitVec.ofNat 64 off) val a = mem a := by
  apply writeMem64Le_outside
  intro k hk heq
  subst heq
  exact hout (callerFrame_sub_stackRegion_b hlim hle (stackSlot_in_callerFrame_b rsp0 (by omega) hoff k hk))

private theorem wfRABreakPlan_unpack {plan : RALinkedPlan} {prog : SWBreakProg}
    (hwf : wfRABreakPlan plan prog = true) :
    plan.numSlots = prog.numSlots ∧
    plan.slotLocs.length = plan.numSlots ∧
    plan.argCount ≤ 4 ∧
    plan.argCount ≤ plan.numSlots ∧
    prog.retSlot < plan.numSlots ∧
    listNoDup plan.savedRegs = true ∧
    (∀ r ∈ plan.savedRegs, isSavedAllocGpr r = true) ∧
    plan.frameBytes ≤ 32768 ∧
    plan.frameBytes % 8 = 0 ∧
    (∀ s loc, plan.loc? s = some loc → wfRALinkedSlotLoc plan.savedRegs plan.frameBytes loc = true) := by
  unfold wfRABreakPlan at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun s loc hloc => h10 loc (List.mem_of_getElem? hloc)⟩

private theorem isSavedAllocGpr_props_b {r : Gpr} (h : isSavedAllocGpr r = true) :
    r.isAllocatable = true ∧ r.isCalleeSaved = true ∧ r ≠ .rsp ∧ r ≠ .rbp ∧
    r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .rdi ∧ r ≠ .rsi := by
  cases r <;> simp_all [isSavedAllocGpr, Gpr.isAllocatable, Gpr.isCalleeSaved]

private theorem allocatable_ne_scratch_arg_b {r : Gpr} (h : r.isAllocatable = true) :
    r ≠ .rsp ∧ r ≠ .rbp ∧ r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .rdi ∧ r ≠ .rsi := by
  cases r <;> simp_all [Gpr.isAllocatable]

private theorem nodup_length_le_of_subset_b {α : Type} [DecidableEq α] :
    ∀ {l u : List α}, l.Nodup → (∀ x ∈ l, x ∈ u) → l.length ≤ u.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, u, hnd, hsub => by
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
    have ha : a ∈ u := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ u.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnot (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := nodup_length_le_of_subset_b hnd' hsub'
    have her : (u.erase a).length + 1 = u.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < u.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem savedRegs_len_le5_b {rs : List Gpr}
    (hnd : listNoDup rs = true) (hall : ∀ r ∈ rs, isSavedAllocGpr r = true) :
    rs.length ≤ 5 := by
  have hsub : ∀ x ∈ rs, x ∈ [Gpr.rbx, Gpr.r12, Gpr.r13, Gpr.r14, Gpr.r15] := by
    intro x hx
    have hs := hall x hx
    cases x <;> simp_all [isSavedAllocGpr]
  have hnodup : ∀ (l : List Gpr), listNoDup l = true → l.Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a as ih =>
      intro h
      simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih h.2⟩
      have hc : as.contains a = true := List.contains_iff_mem.mpr hmem
      rw [hc] at h; exact Bool.noConfusion h.1
  exact nodup_length_le_of_subset_b (hnodup rs hnd) hsub

private theorem wfRABreakPlan_callerStack_le (plan : RALinkedPlan) (prog : SWBreakProg)
    (hwf : wfRABreakPlan plan prog = true) :
    raPlanCallerStack plan ≤ 32816 := by
  obtain ⟨_, _, _, _, _, hnd, hall, hfb, _, _⟩ := wfRABreakPlan_unpack hwf
  have hlen := savedRegs_len_le5_b hnd hall
  unfold raPlanCallerStack
  split <;> omega

private theorem zeroExtend_truncate_eq_b {imm : BitVec 64} (hlt : imm.toNat < 2 ^ 31) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 imm) = imm := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem signExtend_bv8_ofNat_lt128_b (n : Nat) (hlt : n < 128) :
    BitVec.signExtend 64 (BitVec.ofNat 8 n) = BitVec.ofNat 64 n := by
  have hb : (BitVec.ofNat 8 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmsb : (BitVec.ofNat 8 n).msb = false := by
    rw [BitVec.msb_eq_decide, hb]; exact decide_eq_false (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth, hb, BitVec.toNat_ofNat]

private theorem signExtend_bv32_ofNat_lt2p31_b (n : Nat) (hlt : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have hb : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmsb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide, hb]; exact decide_eq_false (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth, hb, BitVec.toNat_ofNat]

private theorem wfLinkedInst_loadSpillInst_b (dst : Gpr) (d : Nat)
    (h8 : 8 ≤ d) (hmax : d ≤ 32768) (hmod : d % 8 = 0) :
    wfLinkedInst (loadSpillInst dst d) := by
  unfold loadSpillInst
  split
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

private theorem stepRANonCall_loadSpillInst_b (readable writable : List MemRange)
    (dst : Gpr) (hdst : dst ≠ .rsp) (d : Nat)
    (h8 : 8 ≤ d) (hmax : d ≤ 32768) (hmod : d % 8 = 0)
    (st : RALinkedState) (nextPc : Nat) :
    stepRANonCall readable writable (loadSpillInst dst d) st nextPc =
    some { st with regs := updateReg st.regs dst (readMem64Le st.mem (st.regs .rbp - BitVec.ofNat 64 d)), pc := nextPc } := by
  have hne : (dst == .rsp) = false := beq_false_of_ne hdst
  unfold loadSpillInst
  split
  · rename_i h120
    have hu8 : (UInt8.ofNat d).toNat = d := by
      change (BitVec.ofNat 8 d).toNat = d
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [stepRANonCall, hne, hu8]
  · split
    · rename_i _ h128
      have heq : d = 128 := eq_of_beq h128; subst heq; simp [stepRANonCall, hne]
    · simp [stepRANonCall, hne]

private theorem wfLinkedInst_storeSpillInst_b (d : Nat) (src : Gpr)
    (h8 : 8 ≤ d) (hmax : d ≤ 32768) (hmod : d % 8 = 0) :
    wfLinkedInst (storeSpillInst d src) := by
  unfold storeSpillInst
  split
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

private theorem stepRANonCall_storeSpillInst_b (readable writable : List MemRange)
    (d : Nat) (src : Gpr) (h8 : 8 ≤ d) (hmax : d ≤ 32768) (hmod : d % 8 = 0)
    (st : RALinkedState) (nextPc : Nat) :
    stepRANonCall readable writable (storeSpillInst d src) st nextPc =
    some { st with mem := writeMem64Le st.mem (st.regs .rbp - BitVec.ofNat 64 d) (st.regs src), pc := nextPc } := by
  unfold storeSpillInst
  split
  · rename_i h120
    have hu8 : (UInt8.ofNat d).toNat = d := by
      change (BitVec.ofNat 8 d).toNat = d
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [stepRANonCall, hu8]
  · split
    · rename_i _ h128
      have heq : d = 128 := eq_of_beq h128; subst heq; simp [stepRANonCall]
    · simp [stepRANonCall]

private theorem wfLinkedInst_subRspInst_b (frameBytes : Nat) :
    wfLinkedInst (subRspInst frameBytes) := by
  unfold subRspInst; split <;> trivial

private theorem wfLinkedInst_addRspInst_b (frameBytes : Nat) :
    wfLinkedInst (addRspInst frameBytes) := by
  unfold addRspInst; split <;> trivial

private theorem stepRANonCall_subRspInst_b (readable writable : List MemRange)
    (frameBytes : Nat) (hfbLe : frameBytes ≤ 32768) (st : RALinkedState) (nextPc : Nat) :
    stepRANonCall readable writable (subRspInst frameBytes) st nextPc =
    some { st with
      regs := updateReg st.regs .rsp (st.regs .rsp - BitVec.ofNat 64 frameBytes)
      pc := nextPc
      stackDepth := st.stackDepth + frameBytes
      peakStack := Nat.max st.peakStack (st.stackDepth + frameBytes) } := by
  unfold subRspInst
  split
  · rename_i hle
    have hlt : frameBytes < 128 := by omega
    have hnat : (BitVec.ofNat 8 frameBytes).toNat = frameBytes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [stepRANonCall, evalAluOp, hnat, hlt, signExtend_bv8_ofNat_lt128_b frameBytes hlt]
  · have hlt : frameBytes < 2 ^ 31 := by omega
    have hnat : (BitVec.ofNat 32 frameBytes).toNat = frameBytes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [stepRANonCall, evalAluOp, hnat, hlt, signExtend_bv32_ofNat_lt2p31_b frameBytes hlt]

private theorem stepRANonCall_addRspInst_b (readable writable : List MemRange)
    (frameBytes : Nat) (hfbLe : frameBytes ≤ 32768) (st : RALinkedState) (nextPc : Nat)
    (hge : st.stackDepth ≥ frameBytes) :
    stepRANonCall readable writable (addRspInst frameBytes) st nextPc =
    some { st with
      regs := updateReg st.regs .rsp (st.regs .rsp + BitVec.ofNat 64 frameBytes)
      pc := nextPc
      stackDepth := st.stackDepth - frameBytes } := by
  unfold addRspInst
  split
  · rename_i hle
    have hlt : frameBytes < 128 := by omega
    have hnat : (BitVec.ofNat 8 frameBytes).toNat = frameBytes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [stepRANonCall, evalAluOp, hnat, hlt, hge, signExtend_bv8_ofNat_lt128_b frameBytes hlt]
  · have hlt : frameBytes < 2 ^ 31 := by omega
    have hnat : (BitVec.ofNat 32 frameBytes).toNat = frameBytes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [stepRANonCall, evalAluOp, hnat, hlt, hge, signExtend_bv32_ofNat_lt2p31_b frameBytes hlt]

private theorem exec_single_nonCall_b {image : List UInt8}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {inst : LinkedX86Inst} {st st' : RALinkedState}
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeBytesAt (encodeLinkedInst inst) cur rest pc = .ok c1 r1 pc1)
    (hwf : wfLinkedInst inst)
    (hrun : st.halted = false) (hpc : st.pc = pc)
    (hstep : stepRANonCall readable writable inst st pc1 = some st') :
    StepRALinked image [] readable writable havoc st st' ∧ CursorMatches image c1 r1 pc1 := by
  obtain ⟨hb, hm1, hpc1⟩ := cursorMatches_consumeAt_b hm hcon
  have hdec : decodeLinkedAt image st.pc = some (inst, pc1) := by
    rw [hpc, hpc1]
    exact decodeLinkedAt_of_hasBytesAt image pc inst hwf hb
  exact ⟨StepRALinked.nonCall st st' inst pc1 hrun hdec hstep, hm1⟩

private theorem exec_emitMovImmInsts_b {image : List UInt8}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {dst : Gpr} {imm : BitVec 64} {st : RALinkedState}
    (hdst : dst ≠ .rsp)
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts (emitMovImmInsts dst imm) cur rest pc = .ok c1 r1 pc1)
    (hrun : st.halted = false) (hpc : st.pc = pc) :
    ∃ (f' : X86Flags),
      ExecRALinked image [] readable writable havoc 1 st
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
      obtain ⟨hstep, hm1⟩ := exec_single_nonCall_b (readable := readable)
        (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs dst 0#64, flags := flagsOfTest 0#64, pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, hne])
      exact ⟨flagsOfTest 0#64, ExecRALinked.single hstep, hm1⟩
  · split at hcon
    · rename_i hlt
      simp only [consumeLinkedInsts] at hcon
      cases hc : consumeBytesAt (encodeLinkedInst (.base (.movImm32Z dst (BitVec.truncate 32 imm)))) cur rest pc with
      | err => rw [hc] at hcon; cases hcon
      | ok ca ra pca =>
        rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
        obtain ⟨hstep, hm1⟩ := exec_single_nonCall_b (readable := readable)
          (writable := writable) (havoc := havoc)
          (st' := { st with regs := updateReg st.regs dst imm, pc := pca })
          hm hc trivial hrun hpc (by simp [stepRANonCall, hne, zeroExtend_truncate_eq_b hlt])
        exact ⟨st.flags, ExecRALinked.single hstep, hm1⟩
    · simp only [consumeLinkedInsts] at hcon
      cases hc : consumeBytesAt (encodeLinkedInst (.base (.movImm64 dst imm))) cur rest pc with
      | err => rw [hc] at hcon; cases hcon
      | ok ca ra pca =>
        rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
        obtain ⟨hstep, hm1⟩ := exec_single_nonCall_b (readable := readable)
          (writable := writable) (havoc := havoc)
          (st' := { st with regs := updateReg st.regs dst imm, pc := pca })
          hm hc trivial hrun hpc (by simp [stepRANonCall, hne])
        exact ⟨st.flags, ExecRALinked.single hstep, hm1⟩

private theorem exec_loadLocToRegInsts_b {image : List UInt8}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {plan : RALinkedPlan} {prog : SWBreakProg} {init : MemAbiInitState} {stackLimit : Nat}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {valid : List Nat} {env : SlotEnv} {w : World} {st : RALinkedState}
    {dst : Gpr} {s : Nat} {loc : RALinkedSlotLoc}
    (hwfPlan : wfRABreakPlan plan prog = true)
    (hdst : dst ≠ .rsp)
    (hs : s ∈ valid) (hloc : plan.loc? s = some loc)
    (hrel : RAStateRel plan init stackLimit pc valid env w st)
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts (loadLocToRegInsts dst loc) cur rest pc = .ok c1 r1 pc1) :
    ∃ (n : Nat) (f' : X86Flags),
      ExecRALinked image [] readable writable havoc n st
        { st with regs := updateReg st.regs dst (env s), flags := f', pc := pc1 } ∧
      CursorMatches image c1 r1 pc1 := by
  have hne : (dst == .rsp) = false := beq_false_of_ne hdst
  have hsm := hrel.slotsMatch s hs
  rw [hloc] at hsm
  have hwfLoc := (wfRABreakPlan_unpack hwfPlan).2.2.2.2.2.2.2.2.2 s loc hloc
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
      rw [hstEq]; exact ExecRALinked.refl st
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, consumeLinkedInsts] at hcon
      cases hc : consumeBytesAt (encodeLinkedInst (.base (.movRR dst r))) cur rest pc with
      | err => rw [hc] at hcon; cases hcon
      | ok ca ra pca =>
        rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
        obtain ⟨hstep, hm1⟩ := exec_single_nonCall_b (readable := readable)
          (writable := writable) (havoc := havoc)
          (st' := { st with regs := updateReg st.regs dst (env s), pc := pca })
          hm hc trivial hrel.notHalted hrel.pcEq (by simp [stepRANonCall, hne, hsm])
        exact ⟨1, st.flags, ExecRALinked.single hstep, hm1⟩
  | spill d =>
    dsimp only at hsm
    simp only [wfRALinkedSlotLoc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwfLoc
    rcases hwfLoc with ⟨⟨⟨hd8, _⟩, hdmod⟩, hdmax⟩
    simp only [loadLocToRegInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (loadSpillInst dst d)) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      have hwfI := wfLinkedInst_loadSpillInst_b dst d hd8 hdmax hdmod
      have hstEq := stepRANonCall_loadSpillInst_b readable writable dst hdst d hd8 hdmax hdmod st pca
      rw [hsm] at hstEq
      obtain ⟨hstep, hm1⟩ := exec_single_nonCall_b (readable := readable)
        (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs dst (env s), pc := pca })
        hm hc hwfI hrel.notHalted hrel.pcEq hstEq
      exact ⟨1, st.flags, ExecRALinked.single hstep, hm1⟩
  | const imm =>
    dsimp only at hsm
    subst hsm
    obtain ⟨f', hex, hm1⟩ := exec_emitMovImmInsts_b (readable := readable)
      (writable := writable) (havoc := havoc) hdst hm hcon hrel.notHalted hrel.pcEq
    exact ⟨1, f', hex, hm1⟩

private theorem raStateRel_update_scratch_b {plan : RALinkedPlan} {prog : SWBreakProg}
    {init : MemAbiInitState} {stackLimit pc pc' : Nat}
    {valid : List Nat} {env : SlotEnv} {w : World} {st : RALinkedState}
    {g : Gpr} {val : BitVec 64} {f' : X86Flags}
    (hwfPlan : wfRABreakPlan plan prog = true)
    (hg : g.isAllocatable = false ∧ g ≠ .rsp ∧ g ≠ .rbp)
    (hrel : RAStateRel plan init stackLimit pc valid env w st) :
    RAStateRel plan init stackLimit pc' valid env w
      { st with regs := updateReg st.regs g val, flags := f', pc := pc' } := by
  have hwfU := wfRABreakPlan_unpack hwfPlan
  refine {
    notHalted := hrel.notHalted
    pcEq := rfl
    rspEq := by simp [updateReg_ne _ _ (Ne.symm hg.2.1), hrel.rspEq]
    stackDepthEq := hrel.stackDepthEq
    rbpEq := by
      have hne : Gpr.rbp ≠ g := Ne.symm hg.2.2
      simp only [updateReg_ne _ _ hne]; exact hrel.rbpEq
    retSlotIntact := hrel.retSlotIntact
    savedRegsIntact := hrel.savedRegsIntact
    savedRbpIntact := hrel.savedRbpIntact
    unsavedCalleePreserved := by
      intro r hr hnot
      have hne : r ≠ g := fun heq => by
        subst heq; have := (isSavedAllocGpr_props_b hr).1; rw [hg.1] at this; cases this
      dsimp only
      rw [updateReg_ne _ _ hne]
      exact hrel.unsavedCalleePreserved r hr hnot
    slotsMatch := by
      intro s hs
      have hsm := hrel.slotsMatch s hs
      cases hloc : plan.loc? s with
      | none => rw [hloc] at hsm; exact hsm
      | some loc =>
        rw [hloc] at hsm
        have hwl := hwfU.2.2.2.2.2.2.2.2.2 s loc hloc
        cases loc with
        | reg r =>
          simp only [wfRALinkedSlotLoc, Bool.and_eq_true] at hwl
          have hne : r ≠ g := fun heq => by subst heq; rw [hg.1] at hwl; exact Bool.noConfusion hwl.1
          simpa [updateReg_ne _ _ hne] using hsm
        | spill d =>
          have hne : Gpr.rbp ≠ g := Ne.symm hg.2.2
          simpa [updateReg_ne _ _ hne] using hsm
        | const imm => exact hsm
    heapAgree := hrel.heapAgree
  }

private theorem exec_storeRegToLocInsts_b {image : List UInt8}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {plan : RALinkedPlan} {prog : SWBreakProg} {init : MemAbiInitState} {stackLimit : Nat}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {valid : List Nat} {env : SlotEnv} {w : World} {st : RALinkedState}
    {src : Gpr} {dst : Nat} {loc : RALinkedSlotLoc} {stInsts : List LinkedX86Inst}
    {val : BitVec 64}
    (hwfPlan : wfRABreakPlan plan prog = true)
    (hlim : stackLimit + 8 < 2 ^ 64)
    (hfit : raPlanCallerStack plan ≤ stackLimit)
    (hsrc : src.isAllocatable = false ∧ src ≠ .rsp ∧ src ≠ .rbp)
    (hsrcVal : st.regs src = val)
    (hloc : plan.loc? dst = some loc)
    (hstI : storeRegToLocInsts src loc = some stInsts)
    (hrel : RAStateRel plan init stackLimit pc valid env w st)
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts stInsts cur rest pc = .ok c1 r1 pc1) :
    ∃ (n : Nat) (st' : RALinkedState),
      ExecRALinked image [] readable writable havoc n st st' ∧
      st'.peakStack = st.peakStack ∧
      (∀ g : Gpr, g.isAllocatable = false → g ≠ .rsp → g ≠ .rbp → st'.regs g = st.regs g) ∧
      RAStateRel plan init stackLimit pc1 (addUniqueNat dst (evictSameLoc plan dst valid))
        (updateSlot env dst val) w st' ∧
      CursorMatches image c1 r1 pc1 := by
  have hwfU := wfRABreakPlan_unpack hwfPlan
  have hwl := hwfU.2.2.2.2.2.2.2.2.2 dst loc hloc
  have hcallerLe := wfRABreakPlan_callerStack_le plan prog hwfPlan
  cases loc with
  | const _ => simp [storeRegToLocInsts] at hstI
  | reg r =>
    simp only [wfRALinkedSlotLoc, Bool.and_eq_true] at hwl
    have hprops := allocatable_ne_scratch_arg_b hwl.1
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
      obtain ⟨hstep, hm1⟩ := exec_single_nonCall_b (readable := readable)
        (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs r val, pc := pca })
        hm hc trivial hrel.notHalted hrel.pcEq (by simp [stepRANonCall, hneRsp, hsrcVal])
      refine ⟨1, { st with regs := updateReg st.regs r val, pc := pca }, ExecRALinked.single hstep, rfl, ?_, ?_, hm1⟩
      · intro g hg _ _
        have hneG : g ≠ r := fun heq => by subst heq; rw [hwl.1] at hg; cases hg
        exact updateReg_ne st.regs val hneG
      · refine {
          notHalted := hrel.notHalted
          pcEq := rfl
          rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hprops.1)]; exact hrel.rspEq
          stackDepthEq := hrel.stackDepthEq
          rbpEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hprops.2.1)]; exact hrel.rbpEq
          retSlotIntact := hrel.retSlotIntact
          savedRegsIntact := hrel.savedRegsIntact
          savedRbpIntact := hrel.savedRbpIntact
          unsavedCalleePreserved := by
            intro g hg hnot
            have hneG : g ≠ r := by
              intro heq; subst heq
              have hcs := (isSavedAllocGpr_props_b hg).2.1
              have hcon2 := hwl.2; simp only [hcs, ↓reduceIte, List.contains_iff_mem] at hcon2
              exact hnot hcon2
            dsimp only; rw [updateReg_ne _ _ hneG]; exact hrel.unsavedCalleePreserved g hg hnot
          slotsMatch := by
            intro s hs
            rcases mem_addUniqueNat_b.mp hs with rfl | hev
            · rw [hloc]; simp [updateSlot]
            · rcases (mem_evictSameLoc_b hloc).mp hev with ⟨hsV, sLoc, hsLoc, hdiff⟩
              have hsm := hrel.slotsMatch s hsV; rw [hsLoc] at hsm ⊢
              have hneS : s ≠ dst := by
                intro heq; subst heq; rw [hloc] at hsLoc; injection hsLoc with h; subst h
                simp [RALinkedSlotLoc.samePhysicalLoc] at hdiff
              simp only [updateSlot, beq_false_of_ne hneS, Bool.false_eq_true, ↓reduceIte]
              cases sLoc with
              | reg rs =>
                dsimp only at hsm ⊢
                have hneR : rs ≠ r := fun heq => by
                  subst heq; simp [RALinkedSlotLoc.samePhysicalLoc] at hdiff
                rw [updateReg_ne _ _ hneR]; exact hsm
              | spill ds =>
                dsimp only at hsm ⊢
                rw [updateReg_ne _ _ (Ne.symm hprops.2.1)]; exact hsm
              | const imm => exact hsm
          heapAgree := hrel.heapAgree
        }
  | spill d =>
    simp only [wfRALinkedSlotLoc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwl
    rcases hwl with ⟨⟨⟨hd8, hdfb⟩, hdmod⟩, hdmax⟩
    simp only [storeRegToLocInsts, Option.some.injEq] at hstI; subst hstI
    simp only [consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (storeSpillInst d src)) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      have hwfI := wfLinkedInst_storeSpillInst_b d src hd8 hdmax hdmod
      let st1 : RALinkedState := { st with mem := writeMem64Le st.mem (st.regs .rbp - BitVec.ofNat 64 d) val, pc := pca }
      have hstEq := stepRANonCall_storeSpillInst_b readable writable d src hd8 hdmax hdmod st pca
      rw [hsrcVal] at hstEq
      obtain ⟨hstep, hm1⟩ := exec_single_nonCall_b (readable := readable)
        (writable := writable) (havoc := havoc) (st' := st1)
        hm hc hwfI hrel.notHalted hrel.pcEq hstEq
      have hfbPos : plan.frameBytes > 0 := by omega
      have hrbp : st.regs .rbp = init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8) := by
        have hr := hrel.rbpEq; simp only [hfbPos, ↓reduceIte] at hr; exact hr
      have haddr : st.regs .rbp - BitVec.ofNat 64 d =
          init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8 + d) := by
        rw [hrbp, bv64_sub_ofNat_sub_ofNat_b]
      have hoffLe : 8 * plan.savedRegs.length + 8 + d ≤ raPlanCallerStack plan := by
        unfold raPlanCallerStack; simp only [hfbPos, ↓reduceIte]; omega
      refine ⟨1, st1, ExecRALinked.single hstep, rfl, fun _ _ _ _ => rfl, ?_, hm1⟩
      refine {
        notHalted := hrel.notHalted
        pcEq := rfl
        rspEq := hrel.rspEq
        stackDepthEq := hrel.stackDepthEq
        rbpEq := hrel.rbpEq
        retSlotIntact := by
          dsimp only [st1]; rw [haddr]
          have hdisj := stackSlot_disjoint_of_diff_b init.rsp0 (off1 := 0)
            (off2 := 8 * plan.savedRegs.length + 8 + d) (by omega) (by omega) (Or.inl (by omega))
          have h0 : init.rsp0 - BitVec.ofNat 64 0 = init.rsp0 := by simp
          rw [h0] at hdisj
          rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdisj]; exact hrel.retSlotIntact
        savedRegsIntact := by
          intro i ri hget
          have hiLt : i < plan.savedRegs.length := (List.getElem?_eq_some_iff.mp hget).1
          dsimp only [st1]; rw [haddr]
          have hdisj := stackSlot_disjoint_of_diff_b init.rsp0 (off1 := 8 * (i + 1))
            (off2 := 8 * plan.savedRegs.length + 8 + d) (by omega) (by omega) (Or.inl (by omega))
          rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdisj]
          exact hrel.savedRegsIntact i ri hget
        savedRbpIntact := by
          intro _
          dsimp only [st1]; rw [haddr]
          have hdisj := stackSlot_disjoint_of_diff_b init.rsp0 (off1 := 8 * plan.savedRegs.length + 8)
            (off2 := 8 * plan.savedRegs.length + 8 + d) (by omega) (by omega) (Or.inl (by omega))
          rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdisj]
          exact hrel.savedRbpIntact hfbPos
        unsavedCalleePreserved := hrel.unsavedCalleePreserved
        slotsMatch := by
          intro s hs
          rcases mem_addUniqueNat_b.mp hs with rfl | hev
          · rw [hloc]; dsimp only [st1]; simp [readMem64Le_writeMem64Le_eq, updateSlot]
          · rcases (mem_evictSameLoc_b hloc).mp hev with ⟨hsV, sLoc, hsLoc, hdiff⟩
            have hsm := hrel.slotsMatch s hsV; rw [hsLoc] at hsm ⊢; dsimp only [st1] at hsm ⊢
            have hneS : s ≠ dst := by
              intro heq; subst heq; rw [hloc] at hsLoc; injection hsLoc with h; subst h
              simp [RALinkedSlotLoc.samePhysicalLoc] at hdiff
            simp only [updateSlot, beq_false_of_ne hneS, Bool.false_eq_true, ↓reduceIte]
            cases sLoc with
            | reg rs => exact hsm
            | spill ds =>
              dsimp only [st1] at hsm ⊢
              have hws := hwfU.2.2.2.2.2.2.2.2.2 s (.spill ds) hsLoc
              simp only [wfRALinkedSlotLoc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hws
              have hneD : ds ≠ d := by
                intro heq; subst heq; simp [RALinkedSlotLoc.samePhysicalLoc] at hdiff
              have hsep : 8 * plan.savedRegs.length + 8 + ds + 8 ≤
                  8 * plan.savedRegs.length + 8 + d ∨
                  8 * plan.savedRegs.length + 8 + d + 8 ≤
                  8 * plan.savedRegs.length + 8 + ds := by omega
              have haddrS : st.regs .rbp - BitVec.ofNat 64 ds =
                  init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8 + ds) := by
                rw [hrbp, bv64_sub_ofNat_sub_ofNat_b]
              rw [haddr, haddrS]
              have hdisj := stackSlot_disjoint_of_diff_b init.rsp0
                (off1 := 8 * plan.savedRegs.length + 8 + ds)
                (off2 := 8 * plan.savedRegs.length + 8 + d) (by omega) (by omega) hsep
              rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdisj, ← haddrS]
              exact hsm
            | const imm => exact hsm
        heapAgree := by
          intro a hout
          dsimp only [st1]
          rw [haddr, writeStackSlot_outside_stack_b hlim hfit hoffLe st.mem val a hout]
          exact hrel.heapAgree a hout
      }

private theorem evalCond_slt_b (a b : BitVec 64) :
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

private theorem evalCond_sle_b (a b : BitVec 64) :
    evalCond .sle (flagsOfSub a b) = BitVec.sle a b := by
  have hslt := evalCond_slt_b a b
  simp only [evalCond, flagsOfSub] at hslt ⊢
  rw [hslt]
  unfold BitVec.slt BitVec.sle
  by_cases heq : a = b
  · subst heq; simp
  · have hneq : a.toInt ≠ b.toInt := fun h => heq (BitVec.eq_of_toInt_eq h)
    simp only [beq_false_of_ne heq, Bool.false_or]
    by_cases hlt : a.toInt < b.toInt
    · simp [hlt, show a.toInt ≤ b.toInt by omega]
    · simp [hlt, show ¬ (a.toInt ≤ b.toInt) by omega]

private theorem evalCond_ule_b (a b : BitVec 64) :
    evalCond .ule (flagsOfSub a b) = BitVec.ule a b := by
  unfold evalCond flagsOfSub BitVec.ule
  by_cases hlt : a.toNat < b.toNat
  · simp [hlt, show a.toNat ≤ b.toNat by omega]
  · by_cases heq : a = b
    · subst heq; simp
    · have hne : a.toNat ≠ b.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      simp [hlt, beq_false_of_ne heq, show ¬ (a.toNat ≤ b.toNat) by omega]

private theorem setcc_movzx_mask_b (x : BitVec 64) (b : Bool) :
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

private theorem exec_cmp_setcc_movzx_b {image : List UInt8}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {cur c3 : List UInt8} {rest r3 : List (List UInt8)} {pc pc3 : Nat}
    {cc : CondCode} {st : RALinkedState}
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts [.base (.cmpRR .rax .rcx), .base (.setccAl cc), .base (.movzxAl .rax)] cur rest pc = .ok c3 r3 pc3)
    (hrun : st.halted = false) (hpc : st.pc = pc) :
    ∃ (f' : X86Flags),
      ExecRALinked image [] readable writable havoc 3 st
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
        obtain ⟨hs1, hm1⟩ := exec_single_nonCall_b (readable := readable)
          (writable := writable) (havoc := havoc) (st' := st1) hm h1 trivial hrun hpc
          (by simp [stepRANonCall, st1, f1])
        let bit : BitVec 64 := if evalCond cc f1 then 1#64 else 0#64
        let v1 := (st.regs .rax &&& ~~~0xff#64) ||| bit
        let st2 : RALinkedState := { st1 with regs := updateReg st.regs .rax v1, pc := pc2 }
        obtain ⟨hs2, hm2⟩ := exec_single_nonCall_b (readable := readable)
          (writable := writable) (havoc := havoc) (st := st1) (st' := st2) hm1 h2 trivial hrun rfl
          (by simp [stepRANonCall, st1, st2, v1, bit])
        let st3 : RALinkedState := { st2 with regs := updateReg (updateReg st.regs .rax v1) .rax bit, pc := pca }
        obtain ⟨hs3, hm3⟩ := exec_single_nonCall_b (readable := readable)
          (writable := writable) (havoc := havoc) (st := st2) (st' := st3) hm2 h3 trivial hrun rfl (by
            dsimp only [stepRANonCall, st2, st3]
            rw [updateReg_eq, show v1 &&& 0xff#64 = bit from setcc_movzx_mask_b (st.regs .rax) (evalCond cc f1)]
            rfl)
        have hregs : updateReg (updateReg st.regs .rax v1) .rax bit = updateReg st.regs .rax bit := by
          funext g; unfold updateReg; by_cases hg : g = .rax <;> simp [hg]
        have hst3 : st3 = { st with regs := updateReg st.regs .rax bit, flags := f1, pc := pca } := by
          dsimp only [st3, st2, st1]; rw [hregs]
        rw [hst3] at hs3
        exact ⟨f1, .step hs1 (.step hs2 (.single hs3)), hm3⟩

private theorem exec_binOpCoreInsts_b {image : List UInt8}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {op : ScalarBinOp} {st : RALinkedState}
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts (binOpCoreInsts op) cur rest pc = .ok c1 r1 pc1)
    (hrun : st.halted = false) (hpc : st.pc = pc) :
    ∃ (n : Nat) (f' : X86Flags),
      ExecRALinked image [] readable writable havoc n st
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
      obtain ⟨hstep, hm1⟩ := exec_single_nonCall_b (readable := readable)
        (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (evalScalarBinOp .add (st.regs .rax) (st.regs .rcx)), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, evalAluOp, evalScalarBinOp])
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | sub =>
    simp only [binOpCoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt _ cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := exec_single_nonCall_b (readable := readable)
        (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (evalScalarBinOp .sub (st.regs .rax) (st.regs .rcx)), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, evalAluOp, evalScalarBinOp])
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | band =>
    simp only [binOpCoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt _ cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := exec_single_nonCall_b (readable := readable)
        (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (evalScalarBinOp .band (st.regs .rax) (st.regs .rcx)), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, evalAluOp, evalScalarBinOp])
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | bor =>
    simp only [binOpCoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt _ cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := exec_single_nonCall_b (readable := readable)
        (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (evalScalarBinOp .bor (st.regs .rax) (st.regs .rcx)), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, evalAluOp, evalScalarBinOp])
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | bxor =>
    simp only [binOpCoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt _ cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := exec_single_nonCall_b (readable := readable)
        (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (evalScalarBinOp .bxor (st.regs .rax) (st.regs .rcx)), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, evalAluOp, evalScalarBinOp])
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | mul =>
    simp only [binOpCoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt _ cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := exec_single_nonCall_b (readable := readable)
        (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (st.regs .rax * st.regs .rcx), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall])
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | shl =>
    simp only [binOpCoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt _ cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := exec_single_nonCall_b (readable := readable)
        (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (evalScalarBinOp .shl (st.regs .rax) (st.regs .rcx)), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, evalShiftOp, evalScalarBinOp])
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | shr =>
    simp only [binOpCoreInsts, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt _ cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok ca ra pca =>
      rw [hc] at hcon; injection hcon with h1 h2 h3; subst h1 h2 h3
      obtain ⟨hstep, hm1⟩ := exec_single_nonCall_b (readable := readable)
        (writable := writable) (havoc := havoc)
        (st' := { st with regs := updateReg st.regs .rax (evalScalarBinOp .shr (st.regs .rax) (st.regs .rcx)), pc := pca })
        hm hc trivial hrun hpc (by simp [stepRANonCall, evalShiftOp, evalScalarBinOp])
      exact ⟨1, st.flags, .single hstep, hm1⟩
  | eq =>
    obtain ⟨f', hex, hm1⟩ := exec_cmp_setcc_movzx_b (readable := readable)
      (writable := writable) (havoc := havoc) hm hcon hrun hpc
    exact ⟨3, f', by simpa [evalCond, flagsOfSub, evalScalarBinOp] using hex, hm1⟩
  | ne =>
    obtain ⟨f', hex, hm1⟩ := exec_cmp_setcc_movzx_b (readable := readable)
      (writable := writable) (havoc := havoc) hm hcon hrun hpc
    exact ⟨3, f', by simpa [evalCond, flagsOfSub, evalScalarBinOp, bne] using hex, hm1⟩
  | ult =>
    obtain ⟨f', hex, hm1⟩ := exec_cmp_setcc_movzx_b (readable := readable)
      (writable := writable) (havoc := havoc) hm hcon hrun hpc
    exact ⟨3, f', by simpa [evalCond, flagsOfSub, evalScalarBinOp, BitVec.ult] using hex, hm1⟩
  | ule =>
    obtain ⟨f', hex, hm1⟩ := exec_cmp_setcc_movzx_b (readable := readable)
      (writable := writable) (havoc := havoc) hm hcon hrun hpc
    exact ⟨3, f', by simpa [evalCond_ule_b, evalScalarBinOp] using hex, hm1⟩
  | slt =>
    obtain ⟨f', hex, hm1⟩ := exec_cmp_setcc_movzx_b (readable := readable)
      (writable := writable) (havoc := havoc) hm hcon hrun hpc
    exact ⟨3, f', by simpa [evalCond_slt_b, evalScalarBinOp] using hex, hm1⟩
  | sle =>
    obtain ⟨f', hex, hm1⟩ := exec_cmp_setcc_movzx_b (readable := readable)
      (writable := writable) (havoc := havoc) hm hcon hrun hpc
    exact ⟨3, f', by simpa [evalCond_sle_b, evalScalarBinOp] using hex, hm1⟩

/-- Factored `raTestInsts` helper reused by BOTH `.ifNz` and `.breakIf`! -/
private theorem exec_raTestInsts_b {image : List UInt8}
    {writable : List MemRange} {havoc : RAHavoc}
    {plan : RALinkedPlan} {prog : SWBreakProg} {init : MemAbiInitState} {stackLimit : Nat}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {valid : List Nat} {env : SlotEnv} {w : World} {st : RALinkedState}
    {cond : Nat} {locC : RALinkedSlotLoc}
    (hwfPlan : wfRABreakPlan plan prog = true)
    (hcondMem : cond ∈ valid) (hlocC : plan.loc? cond = some locC)
    (hrel : RAStateRel plan init stackLimit pc valid env w st)
    (hm : CursorMatches image cur rest pc)
    (htest : consumeLinkedInsts (raTestInsts locC) cur rest pc = .ok c1 r1 pc1) :
    ∃ (nt : Nat) (stT : RALinkedState),
      ExecRALinked image [] init.readable writable havoc nt st stT ∧
      stT.peakStack = st.peakStack ∧
      stT.flags = flagsOfTest (env cond) ∧
      RAStateRel plan init stackLimit pc1 valid env w stT ∧
      CursorMatches image c1 r1 pc1 := by
  cases locC with
  | reg r =>
    simp only [raTestInsts, consumeLinkedInsts] at htest
    cases hcT : consumeBytesAt (encodeLinkedInst (.base (.testSelf r))) cur rest pc with
    | err => rw [hcT] at htest; cases htest
    | ok ca ra pca =>
      rw [hcT] at htest; injection htest with he1 he2 he3; subst he1 he2 he3
      have hrVal : st.regs r = env cond := by
        have hsm := hrel.slotsMatch cond hcondMem; rw [hlocC] at hsm; exact hsm
      let stT : RALinkedState := { st with flags := flagsOfTest (env cond), pc := pca }
      obtain ⟨hsT, hm1⟩ := exec_single_nonCall_b (readable := init.readable)
        (writable := writable) (havoc := havoc) (st := st) (st' := stT) hm hcT trivial
        hrel.notHalted hrel.pcEq (by simp [stepRANonCall, hrVal, stT])
      exact ⟨1, stT, .single hsT, rfl, rfl, { hrel with pcEq := rfl }, hm1⟩
  | spill d =>
    dsimp only [raTestInsts] at htest
    obtain ⟨cm, rm, pcm, hld, hts⟩ := consumeLinkedInsts_append_b htest
    obtain ⟨nL, fL, hexL, hmm⟩ := exec_loadLocToRegInsts_b (readable := init.readable)
      (writable := writable) (havoc := havoc) hwfPlan (by decide) hcondMem hlocC hrel hm hld
    let stL : RALinkedState := { st with regs := updateReg st.regs .rax (env cond), flags := fL, pc := pcm }
    have hrelL : RAStateRel plan init stackLimit pcm valid env w stL :=
      raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel
    simp only [consumeLinkedInsts] at hts
    cases hcT : consumeBytesAt (encodeLinkedInst (.base (.testSelf .rax))) cm rm pcm with
    | err => rw [hcT] at hts; cases hts
    | ok ca ra pca =>
      rw [hcT] at hts; injection hts with he1 he2 he3; subst he1 he2 he3
      let stT : RALinkedState := { stL with flags := flagsOfTest (env cond), pc := pca }
      obtain ⟨hsT, hm1⟩ := exec_single_nonCall_b (readable := init.readable)
        (writable := writable) (havoc := havoc) (st := stL) (st' := stT) hmm hcT trivial
        hrelL.notHalted hrelL.pcEq (by simp [stepRANonCall, stL, stT])
      exact ⟨nL + 1, stT, hexL.trans (.single hsT), rfl, rfl, { hrelL with pcEq := rfl }, hm1⟩
  | const imm =>
    dsimp only [raTestInsts] at htest
    obtain ⟨cm, rm, pcm, hld, hts⟩ := consumeLinkedInsts_append_b htest
    obtain ⟨nL, fL, hexL, hmm⟩ := exec_loadLocToRegInsts_b (readable := init.readable)
      (writable := writable) (havoc := havoc) hwfPlan (by decide) hcondMem hlocC hrel hm hld
    let stL : RALinkedState := { st with regs := updateReg st.regs .rax (env cond), flags := fL, pc := pcm }
    have hrelL : RAStateRel plan init stackLimit pcm valid env w stL :=
      raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel
    simp only [consumeLinkedInsts] at hts
    cases hcT : consumeBytesAt (encodeLinkedInst (.base (.testSelf .rax))) cm rm pcm with
    | err => rw [hcT] at hts; cases hts
    | ok ca ra pca =>
      rw [hcT] at hts; injection hts with he1 he2 he3; subst he1 he2 he3
      let stT : RALinkedState := { stL with flags := flagsOfTest (env cond), pc := pca }
      obtain ⟨hsT, hm1⟩ := exec_single_nonCall_b (readable := init.readable)
        (writable := writable) (havoc := havoc) (st := stL) (st' := stT) hmm hcT trivial
        hrelL.notHalted hrelL.pcEq (by simp [stepRANonCall, stL, stT])
      exact ⟨nL + 1, stT, hexL.trans (.single hsT), rfl, rfl, { hrelL with pcEq := rfl }, hm1⟩

private theorem exec_push_savedRegs_b {image : List UInt8}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {init : MemAbiInitState} {stackLimit : Nat}
    (hlim : stackLimit + 8 < 2 ^ 64) :
    ∀ (pushed rem : List Gpr)
      (cur c1 : List UInt8) (rest r1 : List (List UInt8)) (pc pc1 : Nat) (st : RALinkedState),
      (∀ r ∈ rem, isSavedAllocGpr r = true) →
      8 * (pushed.length + rem.length) ≤ stackLimit →
      st.halted = false →
      st.pc = pc →
      st.regs .rsp = init.rsp0 - BitVec.ofNat 64 (8 * pushed.length) →
      st.stackDepth = 8 * pushed.length →
      st.peakStack = 8 * pushed.length →
      (∀ g : Gpr, g ≠ .rsp → st.regs g = initRegVal init g) →
      readMem64Le st.mem init.rsp0 = init.retAddr →
      (∀ (i : Nat) (r : Gpr), pushed[i]? = some r →
        readMem64Le st.mem (init.rsp0 - BitVec.ofNat 64 (8 * (i + 1))) = initRegVal init r) →
      (∀ a : BitVec 64, ¬ inStackRegion init.rsp0 stackLimit a → st.mem a = init.mem0 a) →
      CursorMatches image cur rest pc →
      consumeLinkedInsts (rem.map (fun r => LinkedX86Inst.base (.pushReg r))) cur rest pc = .ok c1 r1 pc1 →
      ∃ (n : Nat) (st' : RALinkedState),
        ExecRALinked image [] readable writable havoc n st st' ∧
        st'.halted = false ∧
        st'.pc = pc1 ∧
        st'.regs .rsp = init.rsp0 - BitVec.ofNat 64 (8 * (pushed ++ rem).length) ∧
        st'.stackDepth = 8 * (pushed ++ rem).length ∧
        st'.peakStack = 8 * (pushed ++ rem).length ∧
        (∀ g : Gpr, g ≠ .rsp → st'.regs g = initRegVal init g) ∧
        readMem64Le st'.mem init.rsp0 = init.retAddr ∧
        (∀ (i : Nat) (r : Gpr), (pushed ++ rem)[i]? = some r →
          readMem64Le st'.mem (init.rsp0 - BitVec.ofNat 64 (8 * (i + 1))) = initRegVal init r) ∧
        (∀ a : BitVec 64, ¬ inStackRegion init.rsp0 stackLimit a → st'.mem a = init.mem0 a) ∧
        CursorMatches image c1 r1 pc1 := by
  intro pushed rem
  induction rem generalizing pushed with
  | nil =>
    intro cur c1 rest r1 pc pc1 st _ _ hrun hpc hrsp hdep hpk hregs hret hsaved hheap hm hcon
    simp only [List.map_nil, consumeLinkedInsts, ScanResPc.ok.injEq] at hcon
    rcases hcon with ⟨rfl, rfl, rfl⟩
    simp only [List.append_nil]
    exact ⟨0, st, .refl st, hrun, hpc, hrsp, hdep, hpk, hregs, hret, hsaved, hheap, hm⟩
  | cons r rs ih =>
    intro cur c1 rest r1 pc pc1 st hall hfit hrun hpc hrsp hdep hpk hregs hret hsaved hheap hm hcon
    simp only [List.map_cons, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (.base (.pushReg r))) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok cm rm pcm =>
      rw [hc] at hcon
      have hrProps := isSavedAllocGpr_props_b (hall r (List.mem_cons_self ..))
      have hrVal : st.regs r = initRegVal init r := hregs r hrProps.2.2.1
      have hrsp' : st.regs .rsp - 8#64 = init.rsp0 - BitVec.ofNat 64 (8 * (pushed.length + 1)) := by
        rw [hrsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_sub_ofNat_sub_ofNat_b]
        congr 2
      let depth1 := 8 * (pushed.length + 1)
      let st1 : RALinkedState := {
        st with
        regs := updateReg st.regs .rsp (init.rsp0 - BitVec.ofNat 64 depth1)
        mem := writeMem64Le st.mem (init.rsp0 - BitVec.ofNat 64 depth1) (initRegVal init r)
        pc := pcm
        stackDepth := depth1
        peakStack := depth1
      }
      obtain ⟨hstep, hmm⟩ := exec_single_nonCall_b (readable := readable)
        (writable := writable) (havoc := havoc) (st := st) (st' := st1) hm hc trivial hrun hpc (by
          dsimp only [stepRANonCall]
          rw [hrsp', hrVal, hdep, hpk]
          have h1 : 8 * pushed.length + 8 = depth1 := by dsimp [depth1]; omega
          have h2 : Nat.max (8 * pushed.length) (8 * pushed.length + 8) = depth1 := by
            simp only [Nat.max, depth1]; omega
          rw [h2, h1])
      have hfit' : 8 * ((pushed ++ [r]).length + rs.length) ≤ stackLimit := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hfit ⊢; omega
      have hdepth1Le : depth1 ≤ stackLimit := by
        simp only [List.length_cons] at hfit; dsimp [depth1]; omega
      have hret1 : readMem64Le st1.mem init.rsp0 = init.retAddr := by
        dsimp only [st1]
        have hdisj := stackSlot_disjoint_of_diff_b init.rsp0 (off1 := 0) (off2 := depth1)
          (by omega) (by omega) (Or.inl (by dsimp [depth1]; omega))
        have h0 : init.rsp0 - BitVec.ofNat 64 0 = init.rsp0 := by simp
        rw [h0] at hdisj
        rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdisj]; exact hret
      have hsaved1 : ∀ (i : Nat) (ri : Gpr), (pushed ++ [r])[i]? = some ri →
          readMem64Le st1.mem (init.rsp0 - BitVec.ofNat 64 (8 * (i + 1))) = initRegVal init ri := by
        intro i ri hget
        dsimp only [st1]
        by_cases hi : i < pushed.length
        · rw [List.getElem?_append_left hi] at hget
          have hdisj := stackSlot_disjoint_of_diff_b init.rsp0 (off1 := 8 * (i + 1)) (off2 := depth1)
            (by omega) (by omega) (Or.inl (by dsimp [depth1]; omega))
          rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdisj]
          exact hsaved i ri hget
        · rw [List.getElem?_append_right (by omega)] at hget
          cases hdiff : i - pushed.length with
          | zero =>
            rw [hdiff] at hget; simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            have heq : 8 * (i + 1) = depth1 := by dsimp [depth1]; omega
            rw [heq, readMem64Le_writeMem64Le_eq]
          | succ k => rw [hdiff] at hget; simp at hget
      have hheap1 : ∀ a : BitVec 64, ¬ inStackRegion init.rsp0 stackLimit a → st1.mem a = init.mem0 a := by
        intro a hout; dsimp only [st1]
        rw [writeStackSlot_outside_stack_b hlim (Nat.le_refl stackLimit) hdepth1Le st.mem _ a hout]
        exact hheap a hout
      have hlenEq : (pushed ++ [r]).length = pushed.length + 1 := by simp
      obtain ⟨n2, st2, hex2, hr2, hpc2, hrsp2, hdep2, hpk2, hregs2, hret2, hsav2, hhp2, hm2⟩ :=
        ih (pushed ++ [r]) cm c1 rm r1 pcm pc1 st1
          (fun g hg => hall g (List.mem_cons_of_mem _ hg)) hfit'
          hrun rfl (by simp [st1, depth1, hlenEq]) (by simp [st1, depth1, hlenEq])
          (by simp [st1, depth1, hlenEq])
          (fun g hg => by dsimp only [st1]; rw [updateReg_ne _ _ hg]; exact hregs g hg)
          hret1 hsaved1 hheap1 hmm hcon
      have happ : pushed ++ r :: rs = (pushed ++ [r]) ++ rs := by simp
      rw [happ]
      exact ⟨n2 + 1, st2, .step hstep hex2, hr2, hpc2, hrsp2, hdep2, hpk2, hregs2, hret2, hsav2, hhp2, hm2⟩

private theorem exec_prologueArgs_b {image : List UInt8}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {plan : RALinkedPlan} {prog : SWBreakProg} {init : MemAbiInitState} {stackLimit : Nat}
    (hwfPlan : wfRABreakPlan plan prog = true)
    (hlim : stackLimit + 8 < 2 ^ 64)
    (hfit : raPlanCallerStack plan ≤ stackLimit) :
    ∀ (idx : Nat) (argRegs : List Gpr)
      (cur c1 : List UInt8) (rest r1 : List (List UInt8)) (pc pc1 : Nat)
      (valid valid1 : List Nat) (env : SlotEnv) (w : World) (st : RALinkedState),
      (∀ k : Nat, k < argRegs.length →
        match argRegs[k]? with
        | some r => r.isAllocatable = false ∧ r ≠ .rsp ∧ r ≠ .rbp ∧
            st.regs r = initSlotEnv init.rdi init.rsi init.rdx init.rcx (idx + k)
        | none => True) →
      (∀ s ∈ valid, env s = initSlotEnv init.rdi init.rsi init.rdx init.rcx s) →
      RAStateRel plan init stackLimit pc valid env w st →
      CursorMatches image cur rest pc →
      validatePrologueArgs plan idx argRegs cur rest pc valid = .ok c1 r1 pc1 valid1 →
      ∃ (n : Nat) (st' : RALinkedState),
        ExecRALinked image [] readable writable havoc n st st' ∧
        st'.peakStack = st.peakStack ∧
        RAStateRel plan init stackLimit pc1 valid1
          (initSlotEnv init.rdi init.rsi init.rdx init.rcx) w st' ∧
        CursorMatches image c1 r1 pc1 := by
  intro idx argRegs
  induction argRegs generalizing idx with
  | nil =>
    intro cur c1 rest r1 pc pc1 valid valid1 env w st _ henv hrel hm hval
    simp only [validatePrologueArgs, ScanValRes.ok.injEq] at hval
    rcases hval with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨0, st, .refl st, rfl, ?_, hm⟩
    exact { hrel with slotsMatch := fun s hs => (by
      have hsm := hrel.slotsMatch s hs
      rw [henv s hs] at hsm; exact hsm) }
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
            obtain ⟨n1, st1, hex1, hpk1, hpres1, hrel1, hmm⟩ :=
              exec_storeRegToLocInsts_b (readable := readable)
                (writable := writable) (havoc := havoc)
                hwfPlan hlim hfit ⟨hrInfo.1, hrInfo.2.1, hrInfo.2.2.1⟩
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
              rcases mem_addUniqueNat_b.mp hs with rfl | hev
              · simp [updateSlot]
              · rcases (mem_evictSameLoc_b hloc).mp hev with ⟨hsV, _⟩
                by_cases heq : s = idx
                · subst heq; simp [updateSlot]
                · simp [updateSlot, beq_false_of_ne heq, henv s hsV]
            obtain ⟨n2, st2, hex2, hpk2, hrel2, hm2⟩ :=
              ih (idx + 1) cm c1 rm r1 pcm pc1 _ valid1 _ w st1 hargs1 henv1 hrel1 hmm hval
            exact ⟨n1 + n2, st2, hex1.trans hex2, hpk2.trans hpk1, hrel2, hm2⟩
    · simp only [ScanValRes.ok.injEq] at hval
      rcases hval with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨0, st, .refl st, rfl, ?_, hm⟩
      exact { hrel with slotsMatch := fun s hs => (by
        have hsm := hrel.slotsMatch s hs
        rw [henv s hs] at hsm; exact hsm) }

private theorem exec_prologue_b {imageChunks : List (List UInt8)}
    {writable : List MemRange} {havoc : RAHavoc}
    {prog : SWBreakProg} {plan : RALinkedPlan}
    {init : MemAbiInitState} {stackLimit : Nat} {stackMem0 : Mem}
    {c1 c2 : List UInt8} {r1 r2 : List (List UInt8)} {pc1 pc2 : Nat} {valid0 : List Nat}
    (hwfPlan : wfRABreakPlan plan prog = true)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hfit : raPlanCallerStack plan ≤ stackLimit)
    (hconSave : consumeLinkedInsts (prologueSaveInsts plan) [] imageChunks 0 = .ok c1 r1 pc1)
    (hconArgs : validatePrologueArgs plan 0 raArgGprs c1 r1 pc1 [] = .ok c2 r2 pc2 valid0) :
    ∃ (n : Nat) (st' : RALinkedState),
      ExecRALinked imageChunks.flatten [] init.readable writable havoc n
        (mkInitialRAState init stackLimit stackMem0) st' ∧
      st'.peakStack = raPlanCallerStack plan ∧
      RAStateRel plan init stackLimit pc2 valid0
        (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } st' ∧
      CursorMatches imageChunks.flatten c2 r2 pc2 := by
  have hwfU := wfRABreakPlan_unpack hwfPlan
  have hlim := hdisj.1
  have hcallerLe := wfRABreakPlan_callerStack_le plan prog hwfPlan
  have hm0 : CursorMatches imageChunks.flatten [] imageChunks 0 := ⟨rfl, Nat.zero_le _⟩
  unfold prologueSaveInsts at hconSave
  obtain ⟨cm, rm, pcm, hpush, hframe⟩ := consumeLinkedInsts_append_b hconSave
  have hpushFit : 8 * (([] : List Gpr).length + plan.savedRegs.length) ≤ stackLimit := by
    simp only [List.length_nil, Nat.zero_add]
    unfold raPlanCallerStack at hfit; split at hfit <;> omega
  have hret0 : readMem64Le (mkInitialRAState init stackLimit stackMem0).mem init.rsp0 = init.retAddr :=
    mkUnifiedMem_retAddr init.rsp0 stackLimit hlim init.mem0 stackMem0 init.retAddr
  have hheap0 : ∀ a : BitVec 64, ¬ inStackRegion init.rsp0 stackLimit a →
      (mkInitialRAState init stackLimit stackMem0).mem a = init.mem0 a :=
    fun a hout => mkUnifiedMem_outside init.rsp0 stackLimit hlim init.mem0 stackMem0 init.retAddr a hout
  obtain ⟨np, stp, hexP, hrunP, hpcP, hrspP, hdepP, hpkP, hregsP, hretP, hsavP, hhpP, hmP⟩ :=
    exec_push_savedRegs_b (image := imageChunks.flatten)
      (readable := init.readable) (writable := writable) (havoc := havoc)
      hlim [] plan.savedRegs [] cm imageChunks rm 0 pcm
      (mkInitialRAState init stackLimit stackMem0)
      hwfU.2.2.2.2.2.2.1 hpushFit rfl rfl (by simp [mkInitialRAState, initRegVal])
      rfl rfl (fun g _ => rfl) hret0 (fun i _ h => by cases i <;> simp at h) hheap0 hm0 hpush
  simp only [List.nil_append] at hrspP hdepP hpkP hsavP
  have hmid :
      ∃ (nf : Nat) (stf : RALinkedState),
        ExecRALinked imageChunks.flatten [] init.readable writable havoc nf stp stf ∧
        stf.peakStack = raPlanCallerStack plan ∧
        (∀ k : Nat, k < raArgGprs.length →
          match raArgGprs[k]? with
          | some r => r.isAllocatable = false ∧ r ≠ .rsp ∧ r ≠ .rbp ∧
              stf.regs r = initSlotEnv init.rdi init.rsi init.rdx init.rcx (0 + k)
          | none => True) ∧
        RAStateRel plan init stackLimit pc1 []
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
            rw [hc3] at hframe; dsimp only at hframe; injection hframe with he1 he2 he3; subst he1 he2 he3
            have hrbpVal : stp.regs .rbp = init.rbp0 := hregsP .rbp (by decide)
            let offRbp := 8 * plan.savedRegs.length + 8
            have hrsp1 : stp.regs .rsp - 8#64 = init.rsp0 - BitVec.ofNat 64 offRbp := by
              rw [hrspP, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_sub_ofNat_sub_ofNat_b]
            let st1 : RALinkedState := {
              stp with
              regs := updateReg stp.regs .rsp (init.rsp0 - BitVec.ofNat 64 offRbp)
              mem := writeMem64Le stp.mem (init.rsp0 - BitVec.ofNat 64 offRbp) init.rbp0
              pc := pca
              stackDepth := offRbp
              peakStack := offRbp
            }
            obtain ⟨hs1, hma⟩ := exec_single_nonCall_b (readable := init.readable)
              (writable := writable) (havoc := havoc) (st := stp) (st' := st1) hmP hc1 trivial hrunP hpcP (by
                dsimp only [stepRANonCall]
                rw [hrsp1, hrbpVal, hdepP, hpkP]
                have hm : Nat.max (8 * plan.savedRegs.length) offRbp = offRbp := by
                  simp only [Nat.max, offRbp]; omega
                have h1 : 8 * plan.savedRegs.length + 8 = offRbp := rfl
                rw [h1, hm])
            let st2 : RALinkedState := {
              st1 with
              regs := updateReg st1.regs .rbp (init.rsp0 - BitVec.ofNat 64 offRbp)
              pc := pcb
            }
            obtain ⟨hs2, hmb⟩ := exec_single_nonCall_b (readable := init.readable)
              (writable := writable) (havoc := havoc) (st := st1) (st' := st2) hma hc2 trivial hrunP rfl (by
                simp [stepRANonCall, st1, st2])
            have hfbLe : plan.frameBytes ≤ 32768 := hwfU.2.2.2.2.2.2.2.1
            have hcallerEq : raPlanCallerStack plan = offRbp + plan.frameBytes := by
              unfold raPlanCallerStack; simp only [hfb, ↓reduceIte, offRbp]; omega
            have hrsp2 : st2.regs .rsp - BitVec.ofNat 64 plan.frameBytes =
                init.rsp0 - BitVec.ofNat 64 (raPlanCallerStack plan) := by
              have hr2 : st2.regs .rsp = init.rsp0 - BitVec.ofNat 64 offRbp := by
                dsimp only [st2, st1]; rw [updateReg_ne _ _ (by decide : Gpr.rsp ≠ Gpr.rbp), updateReg_eq]
              rw [hr2, bv64_sub_ofNat_sub_ofNat_b, ← hcallerEq]
            let st3 : RALinkedState := {
              st2 with
              regs := updateReg st2.regs .rsp (init.rsp0 - BitVec.ofNat 64 (raPlanCallerStack plan))
              pc := pcc
              stackDepth := raPlanCallerStack plan
              peakStack := raPlanCallerStack plan
            }
            have hstep3 := stepRANonCall_subRspInst_b init.readable writable plan.frameBytes hfbLe st2 pcc
            have hdep2 : st2.stackDepth + plan.frameBytes = raPlanCallerStack plan := by
              simp [st2, st1, hcallerEq]
            have hpk2 : Nat.max st2.peakStack (raPlanCallerStack plan) = raPlanCallerStack plan := by
              simp only [Nat.max, st2, st1]; omega
            rw [hrsp2, hdep2, hpk2] at hstep3
            obtain ⟨hs3, hmc⟩ := exec_single_nonCall_b (readable := init.readable)
              (writable := writable) (havoc := havoc) (st := st2) (st' := st3) hmb hc3
              (wfLinkedInst_subRspInst_b plan.frameBytes) hrunP rfl hstep3
            have hoffLe : offRbp ≤ stackLimit := by omega
            refine ⟨3, st3, .step hs1 (.step hs2 (.single hs3)), rfl, ?_, ?_, hmc⟩
            · intro k hk
              have hargEq : ∀ g : Gpr, g ≠ .rsp → g ≠ .rbp → st3.regs g = initRegVal init g := by
                intro g h1 h2
                dsimp only [st3, st2, st1]
                rw [updateReg_ne _ _ h1, updateReg_ne _ _ h2, updateReg_ne _ _ h1]
                exact hregsP g h1
              cases k with
              | zero => exact ⟨rfl, by decide, by decide, by rw [hargEq .rdi (by decide) (by decide)]; rfl⟩
              | succ k1 =>
                cases k1 with
                | zero => exact ⟨rfl, by decide, by decide, by rw [hargEq .rsi (by decide) (by decide)]; rfl⟩
                | succ k2 =>
                  cases k2 with
                  | zero => exact ⟨rfl, by decide, by decide, by rw [hargEq .rdx (by decide) (by decide)]; rfl⟩
                  | succ k3 =>
                    cases k3 with
                    | zero => exact ⟨rfl, by decide, by decide, by rw [hargEq .rcx (by decide) (by decide)]; rfl⟩
                    | succ k4 => simp [raArgGprs] at hk; omega
            · refine {
                notHalted := hrunP
                pcEq := rfl
                rspEq := by simp [st3]
                stackDepthEq := rfl
                rbpEq := by
                  simp only [hfb, ↓reduceIte, st3, st2, st1]
                  rw [updateReg_ne _ _ (by decide : Gpr.rbp ≠ Gpr.rsp), updateReg_eq]
                retSlotIntact := by
                  dsimp only [st3, st2, st1]
                  have hdisj0 := stackSlot_disjoint_of_diff_b init.rsp0 (off1 := 0) (off2 := offRbp)
                    (by omega) (by omega) (Or.inl (by dsimp [offRbp]; omega))
                  have h0 : init.rsp0 - BitVec.ofNat 64 0 = init.rsp0 := by simp
                  rw [h0] at hdisj0
                  rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdisj0]; exact hretP
                savedRegsIntact := by
                  intro i ri hget
                  have hiLt : i < plan.savedRegs.length := (List.getElem?_eq_some_iff.mp hget).1
                  dsimp only [st3, st2, st1]
                  have hdisjI := stackSlot_disjoint_of_diff_b init.rsp0 (off1 := 8 * (i + 1)) (off2 := offRbp)
                    (by omega) (by omega) (Or.inl (by dsimp [offRbp]; omega))
                  rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdisjI]
                  exact hsavP i ri hget
                savedRbpIntact := by
                  intro _
                  dsimp only [st3, st2, st1]
                  exact readMem64Le_writeMem64Le_eq stp.mem _ init.rbp0
                unsavedCalleePreserved := by
                  intro r hr _
                  have hp := isSavedAllocGpr_props_b hr
                  dsimp only [st3, st2, st1]
                  rw [updateReg_ne _ _ hp.2.2.1, updateReg_ne _ _ hp.2.2.2.1, updateReg_ne _ _ hp.2.2.1]
                  exact hregsP r hp.2.2.1
                slotsMatch := fun _ h => by cases h
                heapAgree := by
                  intro a hout
                  dsimp only [st3, st2, st1]
                  rw [writeStackSlot_outside_stack_b hlim (Nat.le_refl stackLimit) hoffLe stp.mem init.rbp0 a hout]
                  exact hhpP a hout
              }
    · simp only [hfb, ↓reduceIte, consumeLinkedInsts, ScanResPc.ok.injEq] at hframe
      rcases hframe with ⟨rfl, rfl, rfl⟩
      have hcallerEq : raPlanCallerStack plan = 8 * plan.savedRegs.length := by
        unfold raPlanCallerStack; simp only [hfb, ↓reduceIte]; omega
      refine ⟨0, stp, .refl stp, by rw [hpkP, hcallerEq], ?_, ?_, hmP⟩
      · intro k hk
        cases k with
        | zero => exact ⟨rfl, by decide, by decide, by rw [hregsP .rdi (by decide)]; rfl⟩
        | succ k1 =>
          cases k1 with
          | zero => exact ⟨rfl, by decide, by decide, by rw [hregsP .rsi (by decide)]; rfl⟩
          | succ k2 =>
            cases k2 with
            | zero => exact ⟨rfl, by decide, by decide, by rw [hregsP .rdx (by decide)]; rfl⟩
            | succ k3 =>
              cases k3 with
              | zero => exact ⟨rfl, by decide, by decide, by rw [hregsP .rcx (by decide)]; rfl⟩
              | succ k4 => simp [raArgGprs] at hk; omega
      · refine {
          notHalted := hrunP
          pcEq := hpcP
          rspEq := by rw [hrspP, hcallerEq]
          stackDepthEq := by rw [hdepP, hcallerEq]
          rbpEq := by simp only [hfb, ↓reduceIte]; exact hregsP .rbp (by decide)
          retSlotIntact := hretP
          savedRegsIntact := hsavP
          savedRbpIntact := fun h => absurd h hfb
          unsavedCalleePreserved := fun r hr _ => hregsP r (isSavedAllocGpr_props_b hr).2.2.1
          slotsMatch := fun _ h => by cases h
          heapAgree := hhpP
        }
  obtain ⟨nf, stf, hexF, hpkF, hargsF, hrelF, hmF⟩ := hmid
  obtain ⟨na, sta, hexA, hpkA, hrelA, hmA⟩ :=
    exec_prologueArgs_b (readable := init.readable) (writable := writable) (havoc := havoc)
      hwfPlan hlim hfit 0 raArgGprs c1 c2 r1 r2 pc1 pc2 [] valid0
      (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } stf
      hargsF (fun _ h => by cases h) hrelF hmF hconArgs
  exact ⟨np + nf + na, sta, (hexP.trans hexF).trans hexA, hpkA.trans hpkF, hrelA, hmA⟩

private theorem listNoDup_reverse_b {α : Type} [DecidableEq α] :
    ∀ {l : List α}, listNoDup l = true → listNoDup l.reverse = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : a ∉ as := fun hm => by
      have hc : as.contains a = true := List.contains_iff_mem.mpr hm
      rw [hc] at h; exact Bool.noConfusion h.1
    have hrev := listNoDup_reverse_b h.2
    simp only [List.reverse_cons]
    have happ : ∀ (xs : List α), listNoDup xs = true → a ∉ xs → listNoDup (xs ++ [a]) = true := by
      intro xs
      induction xs with
      | nil => intro _ _; simp [listNoDup]
      | cons y ys ih =>
        intro hnd hna
        simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
        have hny : y ∉ ys := fun hm => by
          have hc : ys.contains y = true := List.contains_iff_mem.mpr hm
          rw [hc] at hnd; exact Bool.noConfusion hnd.1
        have hya : y ≠ a := fun heq => hna (heq ▸ List.mem_cons_self ..)
        have hna' : a ∉ ys := fun hm => hna (List.mem_cons_of_mem _ hm)
        simp only [List.cons_append, listNoDup, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨?_, ih hnd.2 hna'⟩
        cases hc : (ys ++ [a]).contains y with
        | false => rfl
        | true =>
          rcases List.mem_append.mp (List.contains_iff_mem.mp hc) with h1 | h2
          · exact absurd h1 hny
          · simp only [List.mem_singleton] at h2; exact absurd h2 hya
    exact happ as.reverse hrev (fun hm => hnot (List.mem_reverse.mp hm))

private theorem exec_pop_rev_b {image : List UInt8}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {init : MemAbiInitState} :
    ∀ (rev : List Gpr)
      (cur c1 : List UInt8) (rest r1 : List (List UInt8)) (pc pc1 : Nat) (st : RALinkedState),
      listNoDup rev = true →
      (∀ r ∈ rev, isSavedAllocGpr r = true) →
      st.halted = false →
      st.pc = pc →
      st.regs .rsp = init.rsp0 - BitVec.ofNat 64 (8 * rev.length) →
      st.stackDepth = 8 * rev.length →
      (∀ (i : Nat) (r : Gpr), rev[i]? = some r →
        readMem64Le st.mem (init.rsp0 - BitVec.ofNat 64 (8 * (rev.length - i))) = initRegVal init r) →
      CursorMatches image cur rest pc →
      consumeLinkedInsts (rev.map (fun r => LinkedX86Inst.base (.popReg r))) cur rest pc = .ok c1 r1 pc1 →
      ∃ (n : Nat) (st' : RALinkedState),
        ExecRALinked image [] readable writable havoc n st st' ∧
        st'.halted = false ∧
        st'.pc = pc1 ∧
        st'.regs .rsp = init.rsp0 ∧
        st'.stackDepth = 0 ∧
        st'.peakStack = st.peakStack ∧
        st'.mem = st.mem ∧
        (∀ r ∈ rev, st'.regs r = initRegVal init r) ∧
        (∀ g : Gpr, g ≠ .rsp → g ∉ rev → st'.regs g = st.regs g) ∧
        CursorMatches image c1 r1 pc1 := by
  intro rev
  induction rev with
  | nil =>
    intro cur c1 rest r1 pc pc1 st _ _ hrun hpc hrsp hdep _ hm hcon
    simp only [List.map_nil, consumeLinkedInsts, ScanResPc.ok.injEq] at hcon
    rcases hcon with ⟨rfl, rfl, rfl⟩
    simp only [List.length_nil, Nat.mul_zero, BitVec.sub_zero] at hrsp hdep
    exact ⟨0, st, .refl st, hrun, hpc, hrsp, hdep, rfl, rfl, fun _ h => (by cases h), fun _ _ _ => rfl, hm⟩
  | cons a restRev ih =>
    intro cur c1 rest r1 pc pc1 st hnd hall hrun hpc hrsp hdep hsav hm hcon
    simp only [List.map_cons, consumeLinkedInsts] at hcon
    cases hc : consumeBytesAt (encodeLinkedInst (.base (.popReg a))) cur rest pc with
    | err => rw [hc] at hcon; cases hcon
    | ok cm rm pcm =>
      rw [hc] at hcon; dsimp only at hcon
      simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      have haNotIn : a ∉ restRev := fun hm => by
        have hc2 : restRev.contains a = true := List.contains_iff_mem.mpr hm
        rw [hc2] at hnd; exact Bool.noConfusion hnd.1
      have haProps := isSavedAllocGpr_props_b (hall a (List.mem_cons_self ..))
      have hreadA : readMem64Le st.mem (st.regs .rsp) = initRegVal init a := by
        rw [hrsp]; have h0 := hsav 0 a rfl; simpa using h0
      have hrsp1 : st.regs .rsp + 8#64 = init.rsp0 - BitVec.ofNat 64 (8 * restRev.length) := by
        rw [hrsp]
        have hmul : 8 * (a :: restRev).length = 8 * restRev.length + 8 := by simp; omega
        rw [hmul, ← bv64_sub_ofNat_sub_ofNat_b, show BitVec.ofNat 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
      let st1 : RALinkedState := {
        st with
        regs := updateReg (updateReg st.regs .rsp (init.rsp0 - BitVec.ofNat 64 (8 * restRev.length))) a (initRegVal init a)
        pc := pcm
        stackDepth := 8 * restRev.length
      }
      obtain ⟨hstep, hmm⟩ := exec_single_nonCall_b (readable := readable)
        (writable := writable) (havoc := havoc) (st' := st1) hm hc trivial hrun hpc (by
          dsimp only [stepRANonCall]
          rw [hdep, hreadA, hrsp1]
          have hge : 8 * (a :: restRev).length ≥ 8 := by simp; omega
          have hsub : 8 * (a :: restRev).length - 8 = 8 * restRev.length := by simp; omega
          simp only [hge, ↓reduceIte, hsub]; rfl)
      have hsavRest : ∀ (i : Nat) (r : Gpr), restRev[i]? = some r →
          readMem64Le st1.mem (init.rsp0 - BitVec.ofNat 64 (8 * (restRev.length - i))) = initRegVal init r := by
        intro i r hget
        have h := hsav (i + 1) r hget
        have heq : (a :: restRev).length - (i + 1) = restRev.length - i := by simp
        rw [heq] at h; exact h
      obtain ⟨n2, st2, hex2, hr2, hpc2, hrsp2, hdep2, hpk2, hmem2, hpop2, hpres2, hm2⟩ :=
        ih cm c1 rm r1 pcm pc1 st1 hnd.2 (fun r hr => hall r (List.mem_cons_of_mem _ hr))
          hrun rfl (by dsimp only [st1]; rw [updateReg_ne _ _ (Ne.symm haProps.2.2.1), updateReg_eq])
          rfl hsavRest hmm hcon
      refine ⟨n2 + 1, st2, .step hstep hex2, hr2, hpc2, hrsp2, hdep2, hpk2, hmem2, ?_, ?_, hm2⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | htail
        · rw [hpres2 r haProps.2.2.1 haNotIn]; dsimp only [st1]; exact updateReg_eq _ _ _
        · exact hpop2 r htail
      · intro g hneRsp hnotIn
        have hneA : g ≠ a := fun h => hnotIn (h ▸ List.mem_cons_self ..)
        have hnotR : g ∉ restRev := fun h => hnotIn (List.mem_cons_of_mem _ h)
        rw [hpres2 g hneRsp hnotR]; dsimp only [st1]
        rw [updateReg_ne _ _ hneA, updateReg_ne _ _ hneRsp]

private theorem exec_pop_savedRegs_b {image : List UInt8}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {init : MemAbiInitState}
    (rem : List Gpr)
    (cur c1 : List UInt8) (rest r1 : List (List UInt8)) (pc pc1 : Nat) (st : RALinkedState)
    (hnd : listNoDup rem = true)
    (hall : ∀ r ∈ rem, isSavedAllocGpr r = true)
    (hrun : st.halted = false)
    (hpc : st.pc = pc)
    (hrsp : st.regs .rsp = init.rsp0 - BitVec.ofNat 64 (8 * rem.length))
    (hdep : st.stackDepth = 8 * rem.length)
    (hsav : ∀ (i : Nat) (r : Gpr), rem[i]? = some r →
      readMem64Le st.mem (init.rsp0 - BitVec.ofNat 64 (8 * (i + 1))) = initRegVal init r)
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts (rem.reverse.map (fun r => LinkedX86Inst.base (.popReg r))) cur rest pc = .ok c1 r1 pc1) :
    ∃ (n : Nat) (st' : RALinkedState),
      ExecRALinked image [] readable writable havoc n st st' ∧
      st'.halted = false ∧
      st'.pc = pc1 ∧
      st'.regs .rsp = init.rsp0 ∧
      st'.stackDepth = 0 ∧
      st'.peakStack = st.peakStack ∧
      st'.mem = st.mem ∧
      (∀ r ∈ rem, st'.regs r = initRegVal init r) ∧
      (∀ g : Gpr, g ≠ .rsp → g ∉ rem → st'.regs g = st.regs g) ∧
      CursorMatches image c1 r1 pc1 := by
  have hsavRev : ∀ (i : Nat) (r : Gpr), rem.reverse[i]? = some r →
      readMem64Le st.mem (init.rsp0 - BitVec.ofNat 64 (8 * (rem.reverse.length - i))) = initRegVal init r := by
    intro i r hget
    have hiLt : i < rem.length := by
      have h := (List.getElem?_eq_some_iff.mp hget).1; simpa using h
    have hidx : rem[rem.length - 1 - i]? = some r := by
      rw [List.getElem?_reverse hiLt] at hget; exact hget
    have h := hsav (rem.length - 1 - i) r hidx
    have heq : rem.reverse.length - i = rem.length - 1 - i + 1 := by simp; omega
    rw [heq]; exact h
  obtain ⟨n, st', hex, hr, hpc', hrsp', hdep', hpk', hmem', hpop, hpres, hm'⟩ :=
    exec_pop_rev_b (readable := readable) (writable := writable) (havoc := havoc)
      rem.reverse cur c1 rest r1 pc pc1 st (listNoDup_reverse_b hnd)
      (fun r hr => hall r (List.mem_reverse.mp hr)) hrun hpc
      (by simpa using hrsp) (by simpa using hdep) hsavRev hm hcon
  exact ⟨n, st', hex, hr, hpc', hrsp', hdep', hpk', hmem',
    fun r hr => hpop r (List.mem_reverse.mpr hr),
    fun g hg hnot => hpres g hg (fun hm => hnot (List.mem_reverse.mp hm)), hm'⟩

private theorem exec_epilogue_b {image : List UInt8}
    {writable : List MemRange} {havoc : RAHavoc}
    {prog : SWBreakProg} {plan : RALinkedPlan}
    {init : MemAbiInitState} {stackLimit : Nat}
    {cur c1 : List UInt8} {rest r1 : List (List UInt8)} {pc pc1 : Nat}
    {validEnd : List Nat} {envEnd : SlotEnv} {wEnd : World} {st : RALinkedState}
    {retLoc : RALinkedSlotLoc}
    (hwfPlan : wfRABreakPlan plan prog = true)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hframeSpec : memFramePreserved init.mem0 wEnd.mem writable)
    (hpeakLe : st.peakStack ≤ raPlanCallerStack plan)
    (hspec : evalSWBreakProg prog [] init.rdi init.rsi init.rdx init.rcx init.mem0 = (envEnd prog.retSlot, wEnd.mem))
    (hretValid : prog.retSlot ∈ validEnd)
    (hretLoc : plan.loc? prog.retSlot = some retLoc)
    (hrel : RAStateRel plan init stackLimit pc validEnd envEnd wEnd st)
    (hm : CursorMatches image cur rest pc)
    (hcon : consumeLinkedInsts (epilogueRestoreInsts plan retLoc) cur rest pc = .ok c1 r1 pc1) :
    ∃ (n : Nat) (post : RALinkedState),
      ExecRALinked image [] init.readable writable havoc n st post ∧
      BreakLinkedPost prog plan init writable stackLimit post ∧
      CursorMatches image c1 r1 pc1 := by
  have hwfU := wfRABreakPlan_unpack hwfPlan
  unfold epilogueRestoreInsts at hcon
  obtain ⟨cC, rC, pcC, hbeforeRet, hretInst⟩ := consumeLinkedInsts_append_b hcon
  obtain ⟨cB, rB, pcB, hbeforePop, hpopSaved⟩ := consumeLinkedInsts_append_b hbeforeRet
  obtain ⟨cA, rA, pcA, hloadRet, hframePop⟩ := consumeLinkedInsts_append_b hbeforePop
  obtain ⟨n1, f1, hex1, hmA⟩ := exec_loadLocToRegInsts_b
    (readable := init.readable) (writable := writable) (havoc := havoc)
    hwfPlan (by decide) hretValid hretLoc hrel hm hloadRet
  let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (envEnd prog.retSlot), flags := f1, pc := pcA }
  have hrel1 : RAStateRel plan init stackLimit pcA validEnd envEnd wEnd st1 :=
    raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel
  have hrax1 : st1.regs .rax = envEnd prog.retSlot := by simp [st1]
  have hstep2 :
      ∃ (n2 : Nat) (st2 : RALinkedState),
        ExecRALinked image [] init.readable writable havoc n2 st1 st2 ∧
        st2.halted = false ∧
        st2.pc = pcB ∧
        st2.regs .rsp = init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length) ∧
        st2.stackDepth = 8 * plan.savedRegs.length ∧
        st2.peakStack = st.peakStack ∧
        st2.mem = st.mem ∧
        st2.regs .rax = envEnd prog.retSlot ∧
        st2.regs .rbp = init.rbp0 ∧
        (∀ r : Gpr, isSavedAllocGpr r = true → r ∉ plan.savedRegs → st2.regs r = initRegVal init r) ∧
        CursorMatches image cB rB pcB := by
    by_cases hfb : plan.frameBytes > 0
    · simp only [hfb, ↓reduceIte, consumeLinkedInsts] at hframePop
      cases hc1 : consumeBytesAt (encodeLinkedInst (addRspInst plan.frameBytes)) cA rA pcA with
      | err => rw [hc1] at hframePop; cases hframePop
      | ok ca ra pca =>
        rw [hc1] at hframePop; dsimp only at hframePop
        cases hc2 : consumeBytesAt (encodeLinkedInst (.base (.popReg .rbp))) ca ra pca with
        | err => rw [hc2] at hframePop; cases hframePop
        | ok cb rb pcb =>
          rw [hc2] at hframePop; dsimp only at hframePop; injection hframePop with he1 he2 he3; subst he1 he2 he3
          have hfbLe : plan.frameBytes ≤ 32768 := hwfU.2.2.2.2.2.2.2.1
          have hcallerEq : raPlanCallerStack plan = 8 * plan.savedRegs.length + 8 + plan.frameBytes := by
            unfold raPlanCallerStack; simp only [hfb, ↓reduceIte]; omega
          have hrspA : st1.regs .rsp + BitVec.ofNat 64 plan.frameBytes =
              init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8) := by
            rw [hrel1.rspEq, hcallerEq, ← bv64_sub_ofNat_sub_ofNat_b, BitVec.sub_add_cancel]
          let stA : RALinkedState := {
            st1 with
            regs := updateReg st1.regs .rsp (init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8))
            pc := pca
            stackDepth := 8 * plan.savedRegs.length + 8
          }
          have hge1 : st1.stackDepth ≥ plan.frameBytes := by
            rw [hrel1.stackDepthEq, hcallerEq]; omega
          have hsub1 : st1.stackDepth - plan.frameBytes = 8 * plan.savedRegs.length + 8 := by
            rw [hrel1.stackDepthEq, hcallerEq]; omega
          have hstepA := stepRANonCall_addRspInst_b init.readable writable plan.frameBytes hfbLe st1 pca hge1
          rw [hrspA, hsub1] at hstepA
          obtain ⟨hs1, hma⟩ := exec_single_nonCall_b (readable := init.readable)
            (writable := writable) (havoc := havoc) (st := st1) (st' := stA) hmA hc1
            (wfLinkedInst_addRspInst_b plan.frameBytes) hrel1.notHalted hrel1.pcEq hstepA
          have hreadRbp : readMem64Le stA.mem (stA.regs .rsp) = init.rbp0 := by
            dsimp only [stA]; rw [updateReg_eq]; exact hrel1.savedRbpIntact hfb
          have hrspB : stA.regs .rsp + 8#64 = init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length) := by
            dsimp only [stA]; rw [updateReg_eq, ← bv64_sub_ofNat_sub_ofNat_b,
              show BitVec.ofNat 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
          let stB : RALinkedState := {
            stA with
            regs := updateReg (updateReg stA.regs .rsp (init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length))) .rbp init.rbp0
            pc := pcb
            stackDepth := 8 * plan.savedRegs.length
          }
          obtain ⟨hs2, hmb⟩ := exec_single_nonCall_b (readable := init.readable)
            (writable := writable) (havoc := havoc) (st := stA) (st' := stB) hma hc2 trivial hrel1.notHalted rfl (by
              dsimp only [stepRANonCall]
              rw [hreadRbp, hrspB]
              have hge : stA.stackDepth ≥ 8 := by dsimp [stA]; omega
              have hsub : stA.stackDepth - 8 = 8 * plan.savedRegs.length := by dsimp [stA]; omega
              simp only [hge, hsub, ↓reduceIte]; rfl)
          refine ⟨2, stB, .step hs1 (.single hs2), hrel1.notHalted, rfl, ?_, rfl, rfl, rfl, ?_, ?_, ?_, hmb⟩
          · dsimp only [stB]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
          · dsimp only [stB, stA]
            rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide)]
            exact hrax1
          · dsimp only [stB]; exact updateReg_eq _ _ _
          · intro r hr hnot
            have hp := isSavedAllocGpr_props_b hr
            dsimp only [stB, stA]
            rw [updateReg_ne _ _ hp.2.2.2.1, updateReg_ne _ _ hp.2.2.1, updateReg_ne _ _ hp.2.2.1]
            exact hrel1.unsavedCalleePreserved r hr hnot
    · simp only [hfb, ↓reduceIte, consumeLinkedInsts, ScanResPc.ok.injEq] at hframePop
      rcases hframePop with ⟨rfl, rfl, rfl⟩
      have hcallerEq : raPlanCallerStack plan = 8 * plan.savedRegs.length := by
        unfold raPlanCallerStack; simp only [hfb, ↓reduceIte]; omega
      have hrbp0 : st1.regs .rbp = init.rbp0 := by
        have hr := hrel1.rbpEq; simp only [hfb, ↓reduceIte] at hr; exact hr
      refine ⟨0, st1, .refl st1, hrel1.notHalted, hrel1.pcEq, ?_, ?_, rfl, rfl, hrax1, hrbp0,
        hrel1.unsavedCalleePreserved, hmA⟩
      · rw [hrel1.rspEq, hcallerEq]
      · rw [hrel1.stackDepthEq, hcallerEq]
  obtain ⟨n2, st2, hex2, hrun2, hpc2, hrsp2, hdep2, hpk2, hmem2, hrax2, hrbp2, hunsav2, hmB⟩ := hstep2
  obtain ⟨n3, st3, hex3, hrun3, hpc3, hrsp3, _, hpk3, hmem3, hpop3, hpres3, hmC⟩ :=
    exec_pop_savedRegs_b (readable := init.readable) (writable := writable)
      (havoc := havoc) plan.savedRegs cB cC rB rC pcB pcC st2
      hwfU.2.2.2.2.2.1 hwfU.2.2.2.2.2.2.1 hrun2 hpc2 hrsp2 hdep2
      (fun i r hget => by rw [hmem2]; exact hrel.savedRegsIntact i r hget) hmB hpopSaved
  simp only [consumeLinkedInsts] at hretInst
  cases hcRet : consumeBytesAt (encodeLinkedInst (.base .ret)) cC rC pcC with
  | err => rw [hcRet] at hretInst; cases hretInst
  | ok ca ra pca =>
    rw [hcRet] at hretInst; injection hretInst with he1 he2 he3; subst he1 he2 he3
    have hreadRet : readMem64Le st3.mem (st3.regs .rsp) = init.retAddr := by
      rw [hrsp3, hmem3, hmem2]; exact hrel.retSlotIntact
    let post : RALinkedState := {
      st3 with
      regs := updateReg st3.regs .rsp (init.rsp0 + 8#64)
      pc := pca
      halted := true
      retPc := init.retAddr
    }
    obtain ⟨hsRet, hmEnd⟩ := exec_single_nonCall_b (readable := init.readable)
      (writable := writable) (havoc := havoc) (st := st3) (st' := post) hmC hcRet trivial hrun3 hpc3 (by
        dsimp only [stepRANonCall]; rw [hreadRet, hrsp3])
    have hcalleeSaved : ∀ r : Gpr, isSavedAllocGpr r = true → post.regs r = initRegVal init r := by
      intro r hr
      have hp := isSavedAllocGpr_props_b hr
      dsimp only [post]; rw [updateReg_ne _ _ hp.2.2.1]
      by_cases hmR : r ∈ plan.savedRegs
      · exact hpop3 r hmR
      · rw [hpres3 r hp.2.2.1 hmR]; exact hunsav2 r hr hmR
    have hnotSaved : ∀ g : Gpr, g = .rax ∨ g = .rbp → g ∉ plan.savedRegs := by
      intro g hg hmem
      have hs := hwfU.2.2.2.2.2.2.1 g hmem
      rcases hg with rfl | rfl <;> cases hs
    have hheapOut : ∀ a : BitVec 64, ¬ inStackRegion init.rsp0 stackLimit a → post.mem a = wEnd.mem a := by
      intro a hout; dsimp only [post]; rw [hmem3, hmem2]; exact hrel.heapAgree a hout
    have hproj : ∀ a : BitVec 64, unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem a = wEnd.mem a :=
      unifiedToHeapMem_eq_spec hdisj hframeSpec hheapOut
    have hframePost : memFramePreserved init.mem0 (unifiedToHeapMem init.rsp0 stackLimit init.mem0 post.mem) writable := by
      intro a hout; rw [hproj a]; exact hframeSpec a hout
    refine ⟨n1 + n2 + n3 + 1, post, ((hex1.trans hex2).trans hex3).trans (.single hsRet), ?_, hmEnd⟩
    unfold BreakLinkedPost; dsimp only
    rw [hspec]
    refine ⟨rfl, rfl, by simp [post], ?_, hheapOut, hproj, hframePost,
      hcalleeSaved .rbx rfl, ?_,
      hcalleeSaved .r12 rfl, hcalleeSaved .r13 rfl, hcalleeSaved .r14 rfl, hcalleeSaved .r15 rfl,
      by dsimp only [post]; rw [hpk3, hpk2]; exact hpeakLe⟩
    · dsimp only [post]
      rw [updateReg_ne _ _ (by decide), hpres3 .rax (by decide) (hnotSaved .rax (Or.inl rfl)), hrax2]
    · dsimp only [post]
      rw [updateReg_ne _ _ (by decide), hpres3 .rbp (by decide) (hnotSaved .rbp (Or.inr rfl)), hrbp2]

private theorem raStateRel_subset_valid_b {plan init stackLimit pc v1 v2 env w st}
    (hsub : ∀ s ∈ v1, s ∈ v2)
    (hrel : RAStateRel plan init stackLimit pc v2 env w st) :
    RAStateRel plan init stackLimit pc v1 env w st :=
  { hrel with slotsMatch := fun s hs => hrel.slotsMatch s (hsub s hs) }

private theorem raStateRel_write_reg_b {plan : RALinkedPlan} {prog : SWBreakProg}
    {init : MemAbiInitState} {stackLimit pc pc' : Nat}
    {valid : List Nat} {env : SlotEnv} {w : World} {st : RALinkedState}
    {dst : Nat} {r : Gpr} {val : BitVec 64} {f' : X86Flags}
    (hwfPlan : wfRABreakPlan plan prog = true)
    (hloc : plan.loc? dst = some (.reg r))
    (hrel : RAStateRel plan init stackLimit pc valid env w st) :
    RAStateRel plan init stackLimit pc' (addUniqueNat dst (evictSameLoc plan dst valid))
      (updateSlot env dst val) w
      { st with regs := updateReg st.regs r val, flags := f', pc := pc' } := by
  have hwfU := wfRABreakPlan_unpack hwfPlan
  have hwl := hwfU.2.2.2.2.2.2.2.2.2 dst (.reg r) hloc
  simp only [wfRALinkedSlotLoc, Bool.and_eq_true] at hwl
  have hprops := allocatable_ne_scratch_arg_b hwl.1
  refine {
    notHalted := hrel.notHalted
    pcEq := rfl
    rspEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hprops.1)]; exact hrel.rspEq
    stackDepthEq := hrel.stackDepthEq
    rbpEq := by dsimp only; rw [updateReg_ne _ _ (Ne.symm hprops.2.1)]; exact hrel.rbpEq
    retSlotIntact := hrel.retSlotIntact
    savedRegsIntact := hrel.savedRegsIntact
    savedRbpIntact := hrel.savedRbpIntact
    unsavedCalleePreserved := by
      intro g hg hnot
      have hneG : g ≠ r := by
        intro heq; subst heq
        have hcs := (isSavedAllocGpr_props_b hg).2.1
        have hcon2 := hwl.2; simp only [hcs, ↓reduceIte, List.contains_iff_mem] at hcon2
        exact hnot hcon2
      dsimp only; rw [updateReg_ne _ _ hneG]; exact hrel.unsavedCalleePreserved g hg hnot
    slotsMatch := by
      intro s hs
      rcases mem_addUniqueNat_b.mp hs with rfl | hev
      · rw [hloc]; simp [updateSlot]
      · rcases (mem_evictSameLoc_b hloc).mp hev with ⟨hsV, sLoc, hsLoc, hdiff⟩
        have hsm := hrel.slotsMatch s hsV; rw [hsLoc] at hsm ⊢
        have hneS : s ≠ dst := by
          intro heq; subst heq; rw [hloc] at hsLoc; injection hsLoc with h; subst h
          simp [RALinkedSlotLoc.samePhysicalLoc] at hdiff
        simp only [updateSlot, beq_false_of_ne hneS, Bool.false_eq_true, ↓reduceIte]
        cases sLoc with
        | reg rs =>
          dsimp only at hsm ⊢
          have hneR : rs ≠ r := fun heq => by
            subst heq; simp [RALinkedSlotLoc.samePhysicalLoc] at hdiff
          rw [updateReg_ne _ _ hneR]; exact hsm
        | spill ds =>
          dsimp only at hsm ⊢
          rw [updateReg_ne _ _ (Ne.symm hprops.2.1)]; exact hsm
        | const imm => exact hsm
    heapAgree := hrel.heapAgree
  }

/-- **Bounded Early-Exit `forLoop` Iteration Induction (`exec_forLoop_break_iter`):**
Proves that `evalSWBreakForIter` matches the validated `cmpRR + jae + body (with break_if -> pcExit) + inc + jmp`
machine loop for EVERY iteration count `k`, exiting immediately to `pcExit` with `loopInv` on `.brk`
and preserving `iterSlot` on early exit! -/
private theorem exec_forLoop_break_iter {image : List UInt8}
    {writable : List MemRange} {havoc : RAHavoc}
    {prog : SWBreakProg} {plan : RALinkedPlan}
    {init : MemAbiInitState} {stackLimit : Nat}
    {body : SWBreakStmt} {countSlot iterSlot : Nat} {locCnt locIter : RALinkedSlotLoc}
    {pcHead pc2 pcBodyStart pcInc pcExit : Nat}
    {cHead c2 cBody cInc : List UInt8} {rHead r2 rBody rInc : List (List UInt8)}
    {relExit relBack : BitVec 32} {loopInv : List Nat} {incInsts : List LinkedX86Inst}
    (hwfPlan : wfRABreakPlan plan prog = true)
    (hlim : stackLimit + 8 < 2 ^ 64)
    (hfit : raPlanCallerStack plan ≤ stackLimit)
    (hcntNotW : swBreakSlotNotWritten countSlot body = true)
    (hiterNotW : swBreakSlotNotWritten iterSlot body = true)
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
      SWBreakStmtSafe [] init.readable writable body e w0 →
      RAStateRel plan init stackLimit pcBodyStart loopInv e w0 st0 →
      let res := evalSWBreakStmt [] body e w0
      ∃ (nb : Nat) (stB : RALinkedState),
        ExecRALinked image [] init.readable writable havoc nb st0 stB ∧
        stB.peakStack = st0.peakStack ∧
        (match res.2.2 with
         | .cont => RAStateRel plan init stackLimit pcInc loopInv res.1 res.2.1 stB
         | .brk  => RAStateRel plan init stackLimit pcExit loopInv res.1 res.2.1 stB)) :
    ∀ (k base : Nat) (e : SlotEnv) (w0 : World) (st : RALinkedState),
      base + k = (e countSlot).toNat →
      (e countSlot).toNat < 2 ^ 62 →
      e iterSlot = BitVec.ofNat 64 base →
      SWBreakForIterSafe [] init.readable writable iterSlot body base k e w0 →
      RAStateRel plan init stackLimit pcHead loopInv e w0 st →
      ∃ (n : Nat) (st' : RALinkedState),
        ExecRALinked image [] init.readable writable havoc n st st' ∧
        st'.peakStack = st.peakStack ∧
        RAStateRel plan init stackLimit pcExit loopInv
          (evalSWBreakForIter [] iterSlot body base k e w0).1
          (evalSWBreakForIter [] iterSlot body base k e w0).2 st' := by
  intro k
  induction k with
  | zero =>
    intro base e w0 st hsum hlt hiter _ hrel
    obtain ⟨cA, rA, pcA, hcmp1, hcmpRest⟩ := consumeLinkedInsts_append_b hcmp
    obtain ⟨cI, rI, pcI, hloadI, hloadC⟩ := consumeLinkedInsts_append_b hcmp1
    obtain ⟨n1, f1, hex1, hmI⟩ := exec_loadLocToRegInsts_b
      (readable := init.readable) (writable := writable) (havoc := havoc)
      hwfPlan (by decide) hiterMem hlocIter hrel hmHead hloadI
    let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (e iterSlot), flags := f1, pc := pcI }
    have hrel1 : RAStateRel plan init stackLimit pcI loopInv e w0 st1 :=
      raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel
    obtain ⟨n2, f2, hex2, hmA⟩ := exec_loadLocToRegInsts_b
      (readable := init.readable) (writable := writable) (havoc := havoc)
      hwfPlan (by decide) hcntMem hlocCnt hrel1 hmI hloadC
    let st2 : RALinkedState := { st1 with regs := updateReg st1.regs .rcx (e countSlot), flags := f2, pc := pcA }
    have hrel2 : RAStateRel plan init stackLimit pcA loopInv e w0 st2 :=
      raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel1
    simp only [consumeLinkedInsts] at hcmpRest
    cases hcCmp : consumeBytesAt (encodeLinkedInst (.base (.cmpRR .rax .rcx))) cA rA pcA with
    | err => rw [hcCmp] at hcmpRest; cases hcmpRest
    | ok ca ra pca =>
      rw [hcCmp] at hcmpRest; injection hcmpRest with h1 h2 h3; subst h1 h2 h3
      have hrax2 : st2.regs .rax = e iterSlot := by
        dsimp only [st2, st1]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
      have hrcx2 : st2.regs .rcx = e countSlot := by dsimp only [st2]; exact updateReg_eq _ _ _
      let st3 : RALinkedState := { st2 with flags := flagsOfSub (e iterSlot) (e countSlot), pc := pca }
      obtain ⟨hs3, _⟩ := exec_single_nonCall_b (readable := init.readable)
        (writable := writable) (havoc := havoc) (st := st2) (st' := st3) hmA hcCmp trivial
        hrel2.notHalted hrel2.pcEq (by simp [stepRANonCall, st3, hrax2, hrcx2])
      have hcondTrue : evalCond .uge (flagsOfSub (e iterSlot) (e countSlot)) = true := by
        unfold evalCond flagsOfSub
        have hnat : (e iterSlot).toNat = (e countSlot).toNat := by
          rw [hiter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        simp [hnat]
      have hdecJae : decodeLinkedAt image st3.pc = some (.base (.jccRel32 .uge relExit), pcBodyStart) := by
        dsimp only [st3]; rw [hpcBodyEq]
        exact decodeLinkedAt_of_hasBytesAt image pca (.base (.jccRel32 .uge relExit)) trivial hbJae
      let st4 : RALinkedState := { st3 with pc := pcExit }
      have hs4 : StepRALinked image [] init.readable writable havoc st3 st4 :=
        StepRALinked.nonCall st3 st4 (.base (.jccRel32 .uge relExit)) pcBodyStart
          hrel2.notHalted hdecJae (by simp [stepRANonCall, st3, st4, hcondTrue, hrelExit])
      exact ⟨n1 + n2 + 1 + 1, st4, ((hex1.trans hex2).trans (.single hs3)).trans (.single hs4),
        rfl, { hrel2 with pcEq := rfl }⟩
  | succ k ih =>
    intro base e w0 st hsum hlt hiter ⟨hsBody, hrestSafe⟩ hrel
    obtain ⟨cA, rA, pcA, hcmp1, hcmpRest⟩ := consumeLinkedInsts_append_b hcmp
    obtain ⟨cI, rI, pcI, hloadI, hloadC⟩ := consumeLinkedInsts_append_b hcmp1
    obtain ⟨n1, f1, hex1, hmI⟩ := exec_loadLocToRegInsts_b
      (readable := init.readable) (writable := writable) (havoc := havoc)
      hwfPlan (by decide) hiterMem hlocIter hrel hmHead hloadI
    let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (e iterSlot), flags := f1, pc := pcI }
    have hrel1 : RAStateRel plan init stackLimit pcI loopInv e w0 st1 :=
      raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel
    obtain ⟨n2, f2, hex2, hmA⟩ := exec_loadLocToRegInsts_b
      (readable := init.readable) (writable := writable) (havoc := havoc)
      hwfPlan (by decide) hcntMem hlocCnt hrel1 hmI hloadC
    let st2 : RALinkedState := { st1 with regs := updateReg st1.regs .rcx (e countSlot), flags := f2, pc := pcA }
    have hrel2 : RAStateRel plan init stackLimit pcA loopInv e w0 st2 :=
      raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel1
    simp only [consumeLinkedInsts] at hcmpRest
    cases hcCmp : consumeBytesAt (encodeLinkedInst (.base (.cmpRR .rax .rcx))) cA rA pcA with
    | err => rw [hcCmp] at hcmpRest; cases hcmpRest
    | ok ca ra pca =>
      rw [hcCmp] at hcmpRest; injection hcmpRest with h1 h2 h3; subst h1 h2 h3
      have hrax2 : st2.regs .rax = e iterSlot := by
        dsimp only [st2, st1]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
      have hrcx2 : st2.regs .rcx = e countSlot := by dsimp only [st2]; exact updateReg_eq _ _ _
      let st3 : RALinkedState := { st2 with flags := flagsOfSub (e iterSlot) (e countSlot), pc := pca }
      obtain ⟨hs3, _⟩ := exec_single_nonCall_b (readable := init.readable)
        (writable := writable) (havoc := havoc) (st := st2) (st' := st3) hmA hcCmp trivial
        hrel2.notHalted hrel2.pcEq (by simp [stepRANonCall, st3, hrax2, hrcx2])
      have hcondFalse : evalCond .uge (flagsOfSub (e iterSlot) (e countSlot)) = false := by
        unfold evalCond flagsOfSub
        have hnat : (e iterSlot).toNat < (e countSlot).toNat := by
          rw [hiter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        simp [hnat]
      have hdecJae : decodeLinkedAt image st3.pc = some (.base (.jccRel32 .uge relExit), pcBodyStart) := by
        dsimp only [st3]; rw [hpcBodyEq]
        exact decodeLinkedAt_of_hasBytesAt image pca (.base (.jccRel32 .uge relExit)) trivial hbJae
      let st4 : RALinkedState := { st3 with pc := pcBodyStart }
      have hs4 : StepRALinked image [] init.readable writable havoc st3 st4 :=
        StepRALinked.nonCall st3 st4 (.base (.jccRel32 .uge relExit)) pcBodyStart
          hrel2.notHalted hdecJae (by simp [stepRANonCall, st3, st4, hcondFalse])
      have hrel4 : RAStateRel plan init stackLimit pcBodyStart loopInv e w0 st4 :=
        { hrel2 with pcEq := rfl }
      obtain ⟨nb, stB, hexB, hpkB, hrelB⟩ := hbodyExec e w0 st4 hsBody hrel4
      cases hctrl : (evalSWBreakStmt [] body e w0).2.2 with
      | brk =>
        -- Early exit: `stB` is ALREADY at `pcExit` with `loopInv`! Skip `inc` + `jmp` + remaining iterations!
        rw [hctrl] at hrelB
        refine ⟨n1 + n2 + 1 + 1 + nb, stB,
          (((hex1.trans hex2).trans (.single hs3)).trans (.single hs4)).trans hexB,
          hpkB, ?_⟩
        simp only [evalSWBreakForIter, evalSWBreakForIterCore, hctrl]
        exact hrelB
      | cont =>
        rw [hctrl] at hrelB
        let res1 := evalSWBreakStmt [] body e w0
        have hcntPres : res1.1 countSlot = e countSlot :=
          evalSWBreakStmt_preserves_unwritten [] countSlot body e w0 hcntNotW
        have hiterPres : res1.1 iterSlot = BitVec.ofNat 64 base := by
          rw [evalSWBreakStmt_preserves_unwritten [] iterSlot body e w0 hiterNotW, hiter]
        have hsubEv : ∀ s ∈ loopInv, s ∈ addUniqueNat iterSlot (evictSameLoc plan iterSlot loopInv) := by
          intro s hs
          by_cases hsi : s = iterSlot
          · subst hsi; exact mem_addUniqueNat_b.mpr (Or.inl rfl)
          · exact mem_addUniqueNat_b.mpr (Or.inr ((mem_evictSameLoc_b hlocIter).mpr ⟨hs, hiterUnaliased s hs hsi⟩))
        have hwfU := wfRABreakPlan_unpack hwfPlan
        have hincExec :
            ∃ (ni : Nat) (stI : RALinkedState),
              ExecRALinked image [] init.readable writable havoc ni stB stI ∧
              stI.peakStack = stB.peakStack ∧
              RAStateRel plan init stackLimit (pcExit - 5) loopInv
                (updateSlot res1.1 iterSlot (BitVec.ofNat 64 base + 1#64)) res1.2.1 stI := by
          cases locIter with
          | const imm => exact absurd rfl (hnotConst imm)
          | reg rIter =>
            subst hincDef; simp only [consumeLinkedInsts] at hincCon
            cases hcInc : consumeBytesAt (encodeLinkedInst (.base (.incReg rIter))) cInc rInc pcInc with
            | err => rw [hcInc] at hincCon; cases hincCon
            | ok ca ra pca =>
              rw [hcInc] at hincCon; injection hincCon with h1 h2 h3; subst h1 h2 h3
              have hwl := hwfU.2.2.2.2.2.2.2.2.2 iterSlot (.reg rIter) hlocIter
              simp only [wfRALinkedSlotLoc, Bool.and_eq_true] at hwl
              have hneRsp : (rIter == .rsp) = false := beq_false_of_ne (allocatable_ne_scratch_arg_b hwl.1).1
              have hcur : stB.regs rIter = BitVec.ofNat 64 base := by
                have hsm := hrelB.slotsMatch iterSlot hiterMem
                rw [hlocIter] at hsm; exact hsm.trans hiterPres
              let stI : RALinkedState := { stB with regs := updateReg stB.regs rIter (BitVec.ofNat 64 base + 1#64), pc := pcExit - 5 }
              obtain ⟨hsI, _⟩ := exec_single_nonCall_b (readable := init.readable)
                (writable := writable) (havoc := havoc) (st := stB) (st' := stI) hmInc hcInc trivial
                hrelB.notHalted hrelB.pcEq (by simp [stepRANonCall, hneRsp, hcur, stI])
              have hrelEv := raStateRel_write_reg_b (pc' := pcExit - 5) (val := BitVec.ofNat 64 base + 1#64) (f' := stB.flags) hwfPlan hlocIter hrelB
              exact ⟨1, stI, .single hsI, rfl, raStateRel_subset_valid_b hsubEv hrelEv⟩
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
                  have hwl := hwfU.2.2.2.2.2.2.2.2.2 iterSlot (.spill dIter) hlocIter
                  simp only [wfRALinkedSlotLoc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwl
                  rcases hwl with ⟨⟨⟨hd8, _⟩, hdmod⟩, hdmax⟩
                  have hwfL := wfLinkedInst_loadSpillInst_b .rax dIter hd8 hdmax hdmod
                  have hcur : readMem64Le stB.mem (stB.regs .rbp - BitVec.ofNat 64 dIter) = BitVec.ofNat 64 base := by
                    have hsm := hrelB.slotsMatch iterSlot hiterMem
                    rw [hlocIter] at hsm; exact hsm.trans hiterPres
                  let stA : RALinkedState := { stB with regs := updateReg stB.regs .rax (BitVec.ofNat 64 base), pc := pcA }
                  have hstepA := stepRANonCall_loadSpillInst_b init.readable writable .rax (by decide) dIter hd8 hdmax hdmod stB pcA
                  rw [hcur] at hstepA
                  obtain ⟨hsA, hmA⟩ := exec_single_nonCall_b (readable := init.readable)
                    (writable := writable) (havoc := havoc) (st := stB) (st' := stA) hmInc hc1 hwfL
                    hrelB.notHalted hrelB.pcEq hstepA
                  let stInc : RALinkedState := { stA with regs := updateReg stA.regs .rax (BitVec.ofNat 64 base + 1#64), pc := pcB }
                  obtain ⟨hsInc, hmB⟩ := exec_single_nonCall_b (readable := init.readable)
                    (writable := writable) (havoc := havoc) (st := stA) (st' := stInc) hmA hc2 trivial
                    hrelB.notHalted rfl (by simp [stepRANonCall, stA, stInc])
                  have hrelA : RAStateRel plan init stackLimit pcA loopInv res1.1 res1.2.1 stA :=
                    raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrelB
                  have hrelInc : RAStateRel plan init stackLimit pcB loopInv res1.1 res1.2.1 stInc :=
                    raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrelA
                  have hconStore : consumeLinkedInsts [storeSpillInst dIter .rax] cB rB pcB = .ok cC rC (pcExit - 5) := by
                    simp [consumeLinkedInsts, hc3]
                  obtain ⟨nS, stI, hexS, hpkS, _, hrelS, _⟩ :=
                    exec_storeRegToLocInsts_b (readable := init.readable)
                      (writable := writable) (havoc := havoc) (val := BitVec.ofNat 64 base + 1#64)
                      hwfPlan hlim hfit ⟨rfl, by decide, by decide⟩ (by dsimp only [stInc]; exact updateReg_eq _ _ _) hlocIter rfl hrelInc hmB hconStore
                  exact ⟨2 + nS, stI, (ExecRALinked.step hsA (.single hsInc)).trans hexS, hpkS, raStateRel_subset_valid_b hsubEv hrelS⟩
        obtain ⟨ni, stI, hexI, hpkI, hrelI⟩ := hincExec
        have hdecJmp : decodeLinkedAt image stI.pc = some (.base (.jmpRel32 relBack), pcExit) := by
          rw [hrelI.pcEq]
          have hlen5 : (encodeLinkedInst (.base (.jmpRel32 relBack))).length = 5 := rfl
          have hpcAdd : pcExit - 5 + (encodeLinkedInst (.base (.jmpRel32 relBack))).length = pcExit := by
            rw [hlen5]; omega
          rw [← hpcAdd]
          exact decodeLinkedAt_of_hasBytesAt image (pcExit - 5) (.base (.jmpRel32 relBack)) trivial hbJmp
        let stBack : RALinkedState := { stI with pc := pcHead }
        have hsBack : StepRALinked image [] init.readable writable havoc stI stBack :=
          StepRALinked.nonCall stI stBack (.base (.jmpRel32 relBack)) pcExit
            hrelI.notHalted hdecJmp (by simp [stepRANonCall, stBack, hrelBack])
        have hrelBackSt : RAStateRel plan init stackLimit pcHead loopInv
            (updateSlot res1.1 iterSlot (BitVec.ofNat 64 base + 1#64)) res1.2.1 stBack :=
          { hrelI with pcEq := rfl }
        have hcnt1 : updateSlot res1.1 iterSlot (BitVec.ofNat 64 base + 1#64) countSlot = e countSlot := by
          simp [updateSlot, beq_false_of_ne hneCI, hcntPres]
        have hiter1 : updateSlot res1.1 iterSlot (BitVec.ofNat 64 base + 1#64) iterSlot = BitVec.ofNat 64 (base + 1) := by
          simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        dsimp only at hrestSafe
        rw [hctrl] at hrestSafe
        obtain ⟨nRest, stEnd, hexRest, hpkRest, hrelEnd⟩ :=
          ih (base + 1) (updateSlot res1.1 iterSlot (BitVec.ofNat 64 base + 1#64)) res1.2.1 stBack
            (by rw [hcnt1]; omega) (by rw [hcnt1]; omega) hiter1 hrestSafe hrelBackSt
        refine ⟨n1 + n2 + 1 + 1 + nb + ni + 1 + nRest, stEnd,
          ((((((hex1.trans hex2).trans (.single hs3)).trans (.single hs4)).trans hexB).trans hexI).trans (.single hsBack)).trans hexRest,
          hpkRest.trans (hpkI.trans hpkB), ?_⟩
        simp only [evalSWBreakForIter, evalSWBreakForIterCore, hctrl]
        exact hrelEnd

/-- **Statement-Level Register-Allocation Soundness with Bounded `break_if` (`validateRABreakLinkedStmt_sound`):**
Every statement validated by `validateRABreakLinkedStmt` executes under `ExecRALinked` to match
`evalSWBreakStmt`:
- `.cont` reaches `pcEnd` with `validEnd`,
- `.brk` jumps directly to the innermost enclosing loop's `pcExitExpected` with `loopInv`! -/
private theorem validateRABreakLinkedStmt_sound {image : List UInt8}
    {writable : List MemRange} {havoc : RAHavoc}
    {prog : SWBreakProg} {plan : RALinkedPlan}
    {init : MemAbiInitState} {stackLimit : Nat}
    (hwfPlan : wfRABreakPlan plan prog = true)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hfit : raPlanCallerStack plan ≤ stackLimit)
    (stmt : SWBreakStmt) :
    ∀ (breakCtx : Option (Nat × List Nat))
      (cur cEnd : List UInt8) (rest rEnd : List (List UInt8)) (pc pcEnd : Nat)
      (valid validEnd : List Nat) (env : SlotEnv) (w : World) (st : RALinkedState),
      SWBreakStmtSafe [] init.readable writable stmt env w →
      RAStateRel plan init stackLimit pc valid env w st →
      CursorMatches image cur rest pc →
      validateRABreakLinkedStmt plan breakCtx stmt cur rest pc valid =
        .ok cEnd rEnd pcEnd validEnd →
      let res := evalSWBreakStmt [] stmt env w
      ∃ (n : Nat) (st' : RALinkedState),
        ExecRALinked image [] init.readable writable havoc n st st' ∧
        st'.peakStack = st.peakStack ∧
        (match res.2.2 with
         | .cont => RAStateRel plan init stackLimit pcEnd validEnd res.1 res.2.1 st'
         | .brk =>
             match breakCtx with
             | none => False
             | some (pcExitExpected, loopInv) =>
               RAStateRel plan init stackLimit pcExitExpected loopInv res.1 res.2.1 st') ∧
        CursorMatches image cEnd rEnd pcEnd := by
  have hlim := hdisj.1
  have hwfU := wfRABreakPlan_unpack hwfPlan
  induction stmt with
  | nop =>
    intro bctx cur cEnd rest rEnd pc pcEnd valid validEnd env w st _ hrel hm hval
    simp only [validateRABreakLinkedStmt, ScanValRes.ok.injEq] at hval
    rcases hval with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨0, st, .refl st, rfl, hrel, hm⟩
  | setConst dst imm =>
    intro bctx cur cEnd rest rEnd pc pcEnd valid validEnd env w st _ hrel hm hval
    simp only [validateRABreakLinkedStmt] at hval
    cases hloc : plan.loc? dst with
    | none => rw [hloc] at hval; cases hval
    | some loc =>
      rw [hloc] at hval
      cases loc with
      | const imm' =>
        dsimp only at hval
        split at hval
        · rename_i heq
          have himm : imm = imm' := eq_of_beq heq; subst himm
          simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨0, st, .refl st, rfl, ?_, hm⟩
          exact { hrel with slotsMatch := fun s hs => (by
            rcases mem_addUniqueNat_b.mp hs with rfl | hsV
            · rw [hloc]; simp [evalSWBreakStmt, updateSlot]
            · have hsm := hrel.slotsMatch s hsV
              by_cases hsd : s = dst
              · subst hsd; rw [hloc]; simp [evalSWBreakStmt, updateSlot]
              · simpa [evalSWBreakStmt, updateSlot, beq_false_of_ne hsd] using hsm) }
        · cases hval
      | reg r =>
        dsimp only at hval
        cases hcon : consumeLinkedInsts (emitMovImmInsts r imm) cur rest pc with
        | err => rw [hcon] at hval; cases hval
        | ok c1 r1 pc1 =>
          rw [hcon] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
          have hwl := hwfU.2.2.2.2.2.2.2.2.2 dst (.reg r) hloc
          simp only [wfRALinkedSlotLoc, Bool.and_eq_true] at hwl
          obtain ⟨f1, hex1, hm1⟩ := exec_emitMovImmInsts_b (readable := init.readable)
            (writable := writable) (havoc := havoc) (allocatable_ne_scratch_arg_b hwl.1).1 hm hcon
            hrel.notHalted hrel.pcEq
          exact ⟨1, _, hex1, rfl, raStateRel_write_reg_b hwfPlan hloc hrel, hm1⟩
      | spill d =>
        dsimp only at hval
        cases hcon : consumeLinkedInsts (emitMovImmInsts .rax imm ++ [storeSpillInst d .rax]) cur rest pc with
        | err => rw [hcon] at hval; cases hval
        | ok c1 r1 pc1 =>
          rw [hcon] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
          obtain ⟨cm, rm, pcm, hmov, hsto⟩ := consumeLinkedInsts_append_b hcon
          obtain ⟨f1, hex1, hmm⟩ := exec_emitMovImmInsts_b (readable := init.readable)
            (writable := writable) (havoc := havoc) (by decide) hm hmov hrel.notHalted hrel.pcEq
          let st1 : RALinkedState := { st with regs := updateReg st.regs .rax imm, flags := f1, pc := pcm }
          have hrel1 : RAStateRel plan init stackLimit pcm valid env w st1 :=
            raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel
          obtain ⟨n2, st2, hex2, hpk2, _, hrel2, hm2⟩ :=
            exec_storeRegToLocInsts_b (readable := init.readable)
              (writable := writable) (havoc := havoc) (val := imm) hwfPlan hlim hfit
              ⟨rfl, by decide, by decide⟩ (by dsimp only [st1]; exact updateReg_eq _ _ _) hloc rfl hrel1 hmm hsto
          exact ⟨1 + n2, st2, hex1.trans hex2, hpk2, hrel2, hm2⟩
  | copy dst src =>
    intro bctx cur cEnd rest rEnd pc pcEnd valid validEnd env w st _ hrel hm hval
    simp only [validateRABreakLinkedStmt] at hval
    cases hcs : valid.contains src with
    | false => rw [hcs] at hval; simp at hval
    | true =>
      rw [hcs] at hval; simp only [↓reduceIte] at hval
      have hsMem : src ∈ valid := List.contains_iff_mem.mp hcs
      cases hlocS : plan.loc? src with
      | none => rw [hlocS] at hval; cases hval
      | some locSrc =>
        rw [hlocS] at hval
        cases hlocD : plan.loc? dst with
        | none => rw [hlocD] at hval; cases hval
        | some locDst =>
          rw [hlocD] at hval
          cases locDst with
          | const _ => cases hval
          | reg rDst =>
            dsimp only at hval
            cases hcon : consumeLinkedInsts (loadLocToRegInsts rDst locSrc) cur rest pc with
            | err => rw [hcon] at hval; cases hval
            | ok c1 r1 pc1 =>
              rw [hcon] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
              have hwl := hwfU.2.2.2.2.2.2.2.2.2 dst (.reg rDst) hlocD
              simp only [wfRALinkedSlotLoc, Bool.and_eq_true] at hwl
              obtain ⟨n1, f1, hex1, hm1⟩ := exec_loadLocToRegInsts_b
                (readable := init.readable) (writable := writable) (havoc := havoc)
                hwfPlan (allocatable_ne_scratch_arg_b hwl.1).1 hsMem hlocS hrel hm hcon
              exact ⟨n1, _, hex1, rfl, raStateRel_write_reg_b hwfPlan hlocD hrel, hm1⟩
          | spill dDst =>
            dsimp only at hval
            cases hcon : consumeLinkedInsts (loadLocToRegInsts .rax locSrc ++ [storeSpillInst dDst .rax]) cur rest pc with
            | err => rw [hcon] at hval; cases hval
            | ok c1 r1 pc1 =>
              rw [hcon] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
              obtain ⟨cm, rm, pcm, hld, hsto⟩ := consumeLinkedInsts_append_b hcon
              obtain ⟨n1, f1, hex1, hmm⟩ := exec_loadLocToRegInsts_b
                (readable := init.readable) (writable := writable) (havoc := havoc)
                hwfPlan (by decide) hsMem hlocS hrel hm hld
              let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (env src), flags := f1, pc := pcm }
              have hrel1 : RAStateRel plan init stackLimit pcm valid env w st1 :=
                raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel
              obtain ⟨n2, st2, hex2, hpk2, _, hrel2, hm2⟩ :=
                exec_storeRegToLocInsts_b (readable := init.readable)
                  (writable := writable) (havoc := havoc) (val := env src) hwfPlan hlim hfit
                  ⟨rfl, by decide, by decide⟩ (by dsimp only [st1]; exact updateReg_eq _ _ _) hlocD rfl hrel1 hmm hsto
              exact ⟨n1 + n2, st2, hex1.trans hex2, hpk2, hrel2, hm2⟩
  | binOp op dst lhs rhs =>
    intro bctx cur cEnd rest rEnd pc pcEnd valid validEnd env w st _ hrel hm hval
    simp only [validateRABreakLinkedStmt] at hval
    split at hval
    · rename_i hboth
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hboth
      cases hL : plan.loc? lhs with
      | none => rw [hL] at hval; cases hval
      | some locL =>
        rw [hL] at hval
        cases hR : plan.loc? rhs with
        | none => rw [hR] at hval; cases hval
        | some locR =>
          rw [hR] at hval
          cases hD : plan.loc? dst with
          | none => rw [hD] at hval; cases hval
          | some locD =>
            rw [hD] at hval; dsimp only at hval
            cases hstI : storeRegToLocInsts .rax locD with
            | none => rw [hstI] at hval; cases hval
            | some stInsts =>
              rw [hstI] at hval; dsimp only at hval
              cases hcon : consumeLinkedInsts (loadLocToRegInsts .rax locL ++ loadLocToRegInsts .rcx locR ++
                  binOpCoreInsts op ++ stInsts) cur rest pc with
              | err => rw [hcon] at hval; cases hval
              | ok cF rF pcF =>
                rw [hcon] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                obtain ⟨c3, r3, pc3, h123, hstCon⟩ := consumeLinkedInsts_append_b hcon
                obtain ⟨c2, r2, pc2, h12, hopCon⟩ := consumeLinkedInsts_append_b h123
                obtain ⟨c1, r1, pc1, hldL, hldR⟩ := consumeLinkedInsts_append_b h12
                obtain ⟨n1, f1, hex1, hm1⟩ := exec_loadLocToRegInsts_b
                  (readable := init.readable) (writable := writable) (havoc := havoc)
                  hwfPlan (by decide) hboth.1 hL hrel hm hldL
                let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (env lhs), flags := f1, pc := pc1 }
                have hrel1 : RAStateRel plan init stackLimit pc1 valid env w st1 :=
                  raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel
                obtain ⟨n2, f2, hex2, hm2⟩ := exec_loadLocToRegInsts_b
                  (readable := init.readable) (writable := writable) (havoc := havoc)
                  hwfPlan (by decide) hboth.2 hR hrel1 hm1 hldR
                let st2 : RALinkedState := { st1 with regs := updateReg st1.regs .rcx (env rhs), flags := f2, pc := pc2 }
                have hrel2 : RAStateRel plan init stackLimit pc2 valid env w st2 :=
                  raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel1
                obtain ⟨n3, f3, hex3, hm3⟩ := exec_binOpCoreInsts_b
                  (readable := init.readable) (writable := writable) (havoc := havoc)
                  hm2 hopCon hrel2.notHalted hrel2.pcEq
                have hrax2 : st2.regs .rax = env lhs := by
                  dsimp only [st2, st1]; rw [updateReg_ne _ _ (by decide), updateReg_eq]
                have hrcx2 : st2.regs .rcx = env rhs := by dsimp only [st2]; exact updateReg_eq _ _ _
                let st3 : RALinkedState := {
                  st2 with regs := updateReg st2.regs .rax (evalScalarBinOp op (st2.regs .rax) (st2.regs .rcx)),
                           flags := f3, pc := pc3 }
                have hrel3 : RAStateRel plan init stackLimit pc3 valid env w st3 :=
                  raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel2
                have hrax3 : st3.regs .rax = evalScalarBinOp op (env lhs) (env rhs) := by
                  dsimp only [st3]; rw [updateReg_eq, hrax2, hrcx2]
                obtain ⟨n4, st4, hex4, hpk4, _, hrel4, hm4⟩ :=
                  exec_storeRegToLocInsts_b (readable := init.readable)
                    (writable := writable) (havoc := havoc) hwfPlan hlim hfit
                    ⟨rfl, by decide, by decide⟩ hrax3 hD hstI hrel3 hm3 hstCon
                exact ⟨n1 + n2 + n3 + n4, st4, ((hex1.trans hex2).trans hex3).trans hex4, hpk4, hrel4, hm4⟩
    · cases hval
  | load rc lw dst base idx =>
    intro bctx cur cEnd rest rEnd pc pcEnd valid validEnd env w st hsafe hrel hm hval
    simp only [validateRABreakLinkedStmt] at hval
    split at hval
    · rename_i hchk
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hchk
      cases hB : plan.loc? base with
      | none => rw [hB] at hval; cases hval
      | some locB =>
        rw [hB] at hval
        cases hI : plan.loc? idx with
        | none => rw [hI] at hval; cases hval
        | some locI =>
          rw [hI] at hval
          cases hD : plan.loc? dst with
          | none => rw [hD] at hval; cases hval
          | some locD =>
            rw [hD] at hval; dsimp only at hval
            cases hstI : storeRegToLocInsts .rax locD with
            | none => rw [hstI] at hval; cases hval
            | some stInsts =>
              rw [hstI] at hval; dsimp only at hval
              cases hcon : consumeLinkedInsts (loadLocToRegInsts .rax locB ++ loadLocToRegInsts .rcx locI ++
                  [loadMemCoreInst lw] ++ stInsts) cur rest pc with
              | err => rw [hcon] at hval; cases hval
              | ok cF rF pcF =>
                rw [hcon] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                obtain ⟨c3, r3, pc3, h123, hstCon⟩ := consumeLinkedInsts_append_b hcon
                obtain ⟨c2, r2, pc2, h12, hldMem⟩ := consumeLinkedInsts_append_b h123
                obtain ⟨c1, r1, pc1, hldB, hldI⟩ := consumeLinkedInsts_append_b h12
                obtain ⟨n1, f1, hex1, hm1⟩ := exec_loadLocToRegInsts_b
                  (readable := init.readable) (writable := writable) (havoc := havoc)
                  hwfPlan (by decide) hchk.1.2 hB hrel hm hldB
                let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (env base), flags := f1, pc := pc1 }
                have hrel1 : RAStateRel plan init stackLimit pc1 valid env w st1 :=
                  raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel
                obtain ⟨n2, f2, hex2, hm2⟩ := exec_loadLocToRegInsts_b
                  (readable := init.readable) (writable := writable) (havoc := havoc)
                  hwfPlan (by decide) hchk.2 hI hrel1 hm1 hldI
                let st2 : RALinkedState := { st1 with regs := updateReg st1.regs .rcx (env idx), flags := f2, pc := pc2 }
                have hrel2 : RAStateRel plan init stackLimit pc2 valid env w st2 :=
                  raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel1
                have haddr : st2.regs .rax + st2.regs .rcx = env base + env idx := by
                  dsimp only [st2, st1]; rw [updateReg_ne _ _ (by decide), updateReg_eq, updateReg_eq]
                have hreadCongr := readLoadWidth_congr_outside_stack hdisj hrel2.heapAgree hsafe.2
                simp only [consumeLinkedInsts] at hldMem
                cases hcM : consumeBytesAt (encodeLinkedInst (loadMemCoreInst lw)) c2 r2 pc2 with
                | err => rw [hcM] at hldMem; cases hldMem
                | ok ca ra pca =>
                  rw [hcM] at hldMem; injection hldMem with he1 he2 he3; subst he1 he2 he3
                  let st3 : RALinkedState := { st2 with regs := updateReg st2.regs .rax (readLoadWidth w.mem (env base + env idx) lw), pc := pca }
                  have hwfM : wfLinkedInst (loadMemCoreInst lw) := by
                    cases lw <;> simp [loadMemCoreInst, wfLinkedInst, X86_64RegAllocSem.wfInst]
                  have hauth := hsafe.2
                  obtain ⟨hsM, hm3⟩ := exec_single_nonCall_b (readable := init.readable)
                    (writable := writable) (havoc := havoc) (st := st2) (st' := st3) hm2 hcM hwfM
                    hrel2.notHalted hrel2.pcEq (by
                      cases lw with
                      | u8 =>
                        simp only [loadMemCoreInst, stepRANonCall, SubWidth.toLoadWidth, haddr, hauth, ↓reduceIte,
                          beq_iff_eq, reduceCtorEq, st3]
                        rw [hreadCongr]
                      | u16 =>
                        simp only [loadMemCoreInst, stepRANonCall, SubWidth.toLoadWidth, haddr, hauth, ↓reduceIte,
                          beq_iff_eq, reduceCtorEq, st3]
                        rw [hreadCongr]
                      | u32 =>
                        simp only [loadMemCoreInst, stepRANonCall, SubWidth.toLoadWidth, haddr, hauth, ↓reduceIte,
                          beq_iff_eq, reduceCtorEq, st3]
                        rw [hreadCongr]
                      | u64 =>
                        simp only [LoadWidth.byteWidth] at hauth
                        simp only [readLoadWidth] at hreadCongr
                        simp only [loadMemCoreInst, stepRANonCall, haddr, hauth, ↓reduceIte,
                          beq_iff_eq, reduceCtorEq, readMem64Le_eq_readU64, readLoadWidth, st3]
                        rw [hreadCongr])
                  have hrel3 : RAStateRel plan init stackLimit pca valid env w st3 :=
                    raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel2
                  obtain ⟨n4, st4, hex4, hpk4, _, hrel4, hm4⟩ :=
                    exec_storeRegToLocInsts_b (readable := init.readable)
                      (writable := writable) (havoc := havoc) (val := readLoadWidth w.mem (env base + env idx) lw)
                      hwfPlan hlim hfit ⟨rfl, by decide, by decide⟩ (by dsimp only [st3]; exact updateReg_eq _ _ _) hD hstI hrel3 hm3 hstCon
                  exact ⟨n1 + n2 + 1 + n4, st4, ((hex1.trans hex2).trans (.single hsM)).trans hex4, hpk4, hrel4, hm4⟩
    · cases hval
  | store rc sw base idx val =>
    intro bctx cur cEnd rest rEnd pc pcEnd valid validEnd env w st hsafe hrel hm hval
    simp only [validateRABreakLinkedStmt] at hval
    split at hval
    · rename_i hchk
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hchk
      cases hB : plan.loc? base with
      | none => rw [hB] at hval; cases hval
      | some locB =>
        rw [hB] at hval
        cases hI : plan.loc? idx with
        | none => rw [hI] at hval; cases hval
        | some locI =>
          rw [hI] at hval
          cases hV : plan.loc? val with
          | none => rw [hV] at hval; cases hval
          | some locV =>
            rw [hV] at hval; dsimp only at hval
            cases hcon : consumeLinkedInsts (loadLocToRegInsts .rax locB ++ loadLocToRegInsts .rcx locI ++
                loadLocToRegInsts .rdx locV ++ [storeMemCoreInst sw]) cur rest pc with
            | err => rw [hcon] at hval; cases hval
            | ok cF rF pcF =>
              rw [hcon] at hval; simp only [ScanValRes.ok.injEq] at hval; rcases hval with ⟨rfl, rfl, rfl, rfl⟩
              obtain ⟨c3, r3, pc3, h123, hstMem⟩ := consumeLinkedInsts_append_b hcon
              obtain ⟨c2, r2, pc2, h12, hldV⟩ := consumeLinkedInsts_append_b h123
              obtain ⟨c1, r1, pc1, hldB, hldI⟩ := consumeLinkedInsts_append_b h12
              obtain ⟨n1, f1, hex1, hm1⟩ := exec_loadLocToRegInsts_b
                (readable := init.readable) (writable := writable) (havoc := havoc)
                hwfPlan (by decide) hchk.1.1.2 hB hrel hm hldB
              let st1 : RALinkedState := { st with regs := updateReg st.regs .rax (env base), flags := f1, pc := pc1 }
              have hrel1 : RAStateRel plan init stackLimit pc1 valid env w st1 :=
                raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel
              obtain ⟨n2, f2, hex2, hm2⟩ := exec_loadLocToRegInsts_b
                (readable := init.readable) (writable := writable) (havoc := havoc)
                hwfPlan (by decide) hchk.1.2 hI hrel1 hm1 hldI
              let st2 : RALinkedState := { st1 with regs := updateReg st1.regs .rcx (env idx), flags := f2, pc := pc2 }
              have hrel2 : RAStateRel plan init stackLimit pc2 valid env w st2 :=
                raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel1
              obtain ⟨n3, f3, hex3, hm3⟩ := exec_loadLocToRegInsts_b
                (readable := init.readable) (writable := writable) (havoc := havoc)
                hwfPlan (by decide) hchk.2 hV hrel2 hm2 hldV
              let st3 : RALinkedState := { st2 with regs := updateReg st2.regs .rdx (env val), flags := f3, pc := pc3 }
              have hrel3 : RAStateRel plan init stackLimit pc3 valid env w st3 :=
                raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel2
              have haddr : st3.regs .rax + st3.regs .rcx = env base + env idx := by
                dsimp only [st3, st2, st1]
                rw [updateReg_ne _ _ (by decide), updateReg_ne _ _ (by decide), updateReg_eq,
                    updateReg_ne _ _ (by decide), updateReg_eq]
              have hrdx : st3.regs .rdx = env val := by dsimp only [st3]; exact updateReg_eq _ _ _
              simp only [consumeLinkedInsts] at hstMem
              cases hcM : consumeBytesAt (encodeLinkedInst (storeMemCoreInst sw)) c3 r3 pc3 with
              | err => rw [hcM] at hstMem; cases hstMem
              | ok ca ra pca =>
                rw [hcM] at hstMem; injection hstMem with he1 he2 he3; subst he1 he2 he3
                let st4 : RALinkedState := { st3 with mem := writeStoreWidth st3.mem (env base + env idx) sw (env val), pc := pca }
                have hwfM : wfLinkedInst (storeMemCoreInst sw) := by
                  cases sw <;> simp [storeMemCoreInst, wfLinkedInst, X86_64RegAllocSem.wfInst]
                have hauth := hsafe.2
                obtain ⟨hsM, hm4⟩ := exec_single_nonCall_b (readable := init.readable)
                  (writable := writable) (havoc := havoc) (st := st3) (st' := st4) hm3 hcM hwfM
                  hrel3.notHalted hrel3.pcEq (by
                    cases sw with
                    | u8 =>
                      simp only [StoreWidth.byteWidth] at hauth
                      simp [storeMemCoreInst, stepRANonCall, SubWidth.toStoreWidth, haddr, hrdx, hauth, writeStoreWidth, st4]
                    | u16 =>
                      simp only [StoreWidth.byteWidth] at hauth
                      simp [storeMemCoreInst, stepRANonCall, SubWidth.toStoreWidth, haddr, hrdx, hauth, writeStoreWidth, st4]
                    | u32 =>
                      simp only [StoreWidth.byteWidth] at hauth
                      simp [storeMemCoreInst, stepRANonCall, SubWidth.toStoreWidth, haddr, hrdx, hauth, writeStoreWidth, st4]
                    | u64 =>
                      simp only [StoreWidth.byteWidth] at hauth
                      simp [storeMemCoreInst, stepRANonCall, haddr, hrdx, hauth, writeMem64Le_eq_writeU64, writeStoreWidth, st4])
                obtain ⟨hstkPres, hheapStep⟩ := writeStoreWidth_unified_step hdisj hrel3.heapAgree (val := env val) hsafe.2
                have hreadSlotPres : ∀ off : Nat, off ≤ raPlanCallerStack plan →
                    readMem64Le st4.mem (init.rsp0 - BitVec.ofNat 64 off) =
                    readMem64Le st3.mem (init.rsp0 - BitVec.ofNat 64 off) := fun off hoff =>
                  readMem64Le_congr (fun k hk => hstkPres _ (callerFrame_sub_stackRegion_b hlim hfit
                    (stackSlot_in_callerFrame_b init.rsp0 (by omega) hoff k hk)))
                have hcallerLe := wfRABreakPlan_callerStack_le plan prog hwfPlan
                refine ⟨n1 + n2 + n3 + 1, st4, ((hex1.trans hex2).trans hex3).trans (.single hsM), rfl, ?_, hm4⟩
                refine {
                  notHalted := hrel3.notHalted
                  pcEq := rfl
                  rspEq := hrel3.rspEq
                  stackDepthEq := hrel3.stackDepthEq
                  rbpEq := hrel3.rbpEq
                  retSlotIntact := by
                    have h0 : init.rsp0 = init.rsp0 - BitVec.ofNat 64 0 := by simp
                    rw [h0, hreadSlotPres 0 (Nat.zero_le _), ← h0]; exact hrel3.retSlotIntact
                  savedRegsIntact := by
                    intro i ri hget
                    have hiLt : i < plan.savedRegs.length := (List.getElem?_eq_some_iff.mp hget).1
                    have hoff : 8 * (i + 1) ≤ raPlanCallerStack plan := by
                      unfold raPlanCallerStack; split <;> omega
                    rw [hreadSlotPres _ hoff]; exact hrel3.savedRegsIntact i ri hget
                  savedRbpIntact := by
                    intro hfb
                    have hoff : 8 * plan.savedRegs.length + 8 ≤ raPlanCallerStack plan := by
                      unfold raPlanCallerStack; simp only [hfb, ↓reduceIte]; omega
                    rw [hreadSlotPres _ hoff]; exact hrel3.savedRbpIntact hfb
                  unsavedCalleePreserved := hrel3.unsavedCalleePreserved
                  slotsMatch := by
                    intro s hs
                    have hsm := hrel3.slotsMatch s hs
                    cases hloc : plan.loc? s with
                    | none => rw [hloc] at hsm; exact hsm
                    | some loc =>
                      rw [hloc] at hsm
                      cases loc with
                      | reg r => exact hsm
                      | const imm => exact hsm
                      | spill d =>
                        have hwl := hwfU.2.2.2.2.2.2.2.2.2 s (.spill d) hloc
                        simp only [wfRALinkedSlotLoc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwl
                        have hfbPos : plan.frameBytes > 0 := by omega
                        have hrbp : st4.regs .rbp = init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8) := by
                          have hr := hrel3.rbpEq; simp only [hfbPos, ↓reduceIte] at hr; exact hr
                        have haddrS : st4.regs .rbp - BitVec.ofNat 64 d =
                            init.rsp0 - BitVec.ofNat 64 (8 * plan.savedRegs.length + 8 + d) := by
                          rw [hrbp, bv64_sub_ofNat_sub_ofNat_b]
                        have hoff : 8 * plan.savedRegs.length + 8 + d ≤ raPlanCallerStack plan := by
                          unfold raPlanCallerStack; simp only [hfbPos, ↓reduceIte]; omega
                        dsimp only [st4] at haddrS ⊢
                        rw [haddrS, hreadSlotPres _ hoff, ← haddrS]; exact hsm
                  heapAgree := fun a hout => hheapStep a hout
                }
    · cases hval
  | loadBE _ _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hval; simp [validateRABreakLinkedStmt] at hval
  | storeBE _ _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hval; simp [validateRABreakLinkedStmt] at hval
  | call _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hval; simp [validateRABreakLinkedStmt] at hval
  | callSW _ _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hval; simp [validateRABreakLinkedStmt] at hval
  | ifNz cond t e iht ihe =>
    intro bctx cur cEnd rest rEnd pc pcEnd valid validEnd env w st hsafe hrel hm hval
    simp only [validateRABreakLinkedStmt] at hval
    cases hcC : valid.contains cond with
    | false => rw [hcC] at hval; simp at hval
    | true =>
      rw [hcC] at hval; simp only [↓reduceIte] at hval
      have hcondMem : cond ∈ valid := List.contains_iff_mem.mp hcC
      cases hlocC : plan.loc? cond with
      | none => rw [hlocC] at hval; cases hval
      | some locC =>
        rw [hlocC] at hval; dsimp only at hval
        cases htest : consumeLinkedInsts (raTestInsts locC) cur rest pc with
        | err => rw [htest] at hval; cases hval
        | ok c1 r1 pc1 =>
          rw [htest] at hval; dsimp only at hval
          cases hjeOp : consumeBytesAt [0x0f, 0x84] c1 r1 pc1 with
          | err => rw [hjeOp] at hval; cases hval
          | ok c2 r2 pc2 =>
            rw [hjeOp] at hval; dsimp only at hval
            cases hjeRel : readRel32At c2 r2 pc2 with
            | err => rw [hjeRel] at hval; cases hval
            | ok c3 r3 pcThenStart relToElse =>
              rw [hjeRel] at hval; dsimp only at hval
              cases hvalT : validateRABreakLinkedStmt plan bctx t c3 r3 pcThenStart valid with
              | err => rw [hvalT] at hval; cases hval
              | ok c4 r4 pcThenEnd validT =>
                rw [hvalT] at hval; dsimp only at hval
                cases hjmpOp : consumeBytesAt [0xe9] c4 r4 pcThenEnd with
                | err => rw [hjmpOp] at hval; cases hval
                | ok c5 r5 pc5 =>
                  rw [hjmpOp] at hval; dsimp only at hval
                  cases hjmpRel : readRel32At c5 r5 pc5 with
                  | err => rw [hjmpRel] at hval; cases hval
                  | ok c6 r6 pcElseStart relToJoin =>
                    rw [hjmpRel] at hval; dsimp only at hval
                    split at hval
                    · rename_i hjeTgt
                      simp only [beq_iff_eq] at hjeTgt
                      cases hvalE : validateRABreakLinkedStmt plan bctx e c6 r6 pcElseStart valid with
                      | err => rw [hvalE] at hval; cases hval
                      | ok c7 r7 pcJoin validE =>
                        rw [hvalE] at hval; dsimp only at hval
                        split at hval
                        · rename_i hjmpTgt
                          simp only [beq_iff_eq, ScanValRes.ok.injEq] at hjmpTgt hval
                          rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                          obtain ⟨nt, stT, hexT, hpkT, hflgT, hrelT, hm1⟩ :=
                            exec_raTestInsts_b hwfPlan hcondMem hlocC hrel hm htest
                          obtain ⟨hbJe, hm3, hpc3Eq⟩ := hasBytesAt_jcc_of_readRel32_b (cc := .eq) hm1 hjeOp hjeRel
                          have hdecJe : decodeLinkedAt image stT.pc = some (.base (.jccRel32 .eq relToElse), pcThenStart) := by
                            rw [hrelT.pcEq, hpc3Eq]
                            exact decodeLinkedAt_of_hasBytesAt image pc1 (.base (.jccRel32 .eq relToElse)) trivial hbJe
                          have hm4 := validateRABreakLinkedStmt_cursor t hm3 hvalT
                          obtain ⟨hbJmp, hm6, hpc6Eq⟩ := hasBytesAt_jmp_of_readRel32_b hm4 hjmpOp hjmpRel
                          have hm7 := validateRABreakLinkedStmt_cursor e hm6 hvalE
                          by_cases hnz : env cond != 0#64
                          · have heqFalse : evalCond .eq stT.flags = false := by
                              rw [hflgT]; simp only [evalCond, flagsOfTest]
                              cases hbeq : (env cond == 0#64) with
                              | false => rfl
                              | true => simp [bne, hbeq] at hnz
                            let stThen0 : RALinkedState := { stT with pc := pcThenStart }
                            have hsJe : StepRALinked image [] init.readable writable havoc stT stThen0 :=
                              StepRALinked.nonCall stT stThen0 (.base (.jccRel32 .eq relToElse)) pcThenStart
                                hrelT.notHalted hdecJe (by simp [stepRANonCall, stThen0, heqFalse])
                            have hsafeT : SWBreakStmtSafe [] init.readable writable t env w := by
                              simp only [SWBreakStmtSafe, hnz, ↓reduceIte] at hsafe; exact hsafe
                            obtain ⟨nT, stThenEnd, hexThen, hpkThen, hrelThen, _⟩ :=
                              iht bctx c3 c4 r3 r4 pcThenStart pcThenEnd valid validT env w stThen0
                                hsafeT { hrelT with pcEq := rfl } hm3 hvalT
                            cases hctrlT : (evalSWBreakStmt [] t env w).2.2 with
                            | brk =>
                              -- `thenBody` executed `break_if`: ALREADY at `pcExitExpected`! Skip `jmp relToJoin`!
                              rw [hctrlT] at hrelThen
                              refine ⟨nt + 1 + nT, stThenEnd, (hexT.trans (.single hsJe)).trans hexThen,
                                hpkThen.trans hpkT, ?_, hm7⟩
                              simp only [evalSWBreakStmt, hnz, ↓reduceIte, hctrlT]
                              exact hrelThen
                            | cont =>
                              rw [hctrlT] at hrelThen
                              have hdecJmp : decodeLinkedAt image stThenEnd.pc = some (.base (.jmpRel32 relToJoin), pcElseStart) := by
                                rw [hrelThen.pcEq, hpc6Eq]
                                exact decodeLinkedAt_of_hasBytesAt image pcThenEnd (.base (.jmpRel32 relToJoin)) trivial hbJmp
                              let stJoin : RALinkedState := { stThenEnd with pc := pcJoin }
                              have hsJmp : StepRALinked image [] init.readable writable havoc stThenEnd stJoin :=
                                StepRALinked.nonCall stThenEnd stJoin (.base (.jmpRel32 relToJoin)) pcElseStart
                                  hrelThen.notHalted hdecJmp (by simp [stepRANonCall, stJoin, hjmpTgt])
                              refine ⟨nt + 1 + nT + 1, stJoin, ((hexT.trans (.single hsJe)).trans hexThen).trans (.single hsJmp),
                                hpkThen.trans hpkT, ?_, hm7⟩
                              simp only [evalSWBreakStmt, hnz, ↓reduceIte, hctrlT]
                              exact raStateRel_subset_valid_b (fun s hs => (mem_listInterNat_b.mp hs).1)
                                { hrelThen with pcEq := rfl }
                          · have heqTrue : evalCond .eq stT.flags = true := by
                              rw [hflgT]; simp only [evalCond, flagsOfTest]
                              cases hbeq : (env cond == 0#64) with
                              | true => rfl
                              | false => exact absurd (by simp [bne, hbeq]) hnz
                            let stElse0 : RALinkedState := { stT with pc := pcElseStart }
                            have hsJe : StepRALinked image [] init.readable writable havoc stT stElse0 :=
                              StepRALinked.nonCall stT stElse0 (.base (.jccRel32 .eq relToElse)) pcThenStart
                                hrelT.notHalted hdecJe (by simp [stepRANonCall, stElse0, heqTrue, hjeTgt])
                            have hsafeE : SWBreakStmtSafe [] init.readable writable e env w := by
                              simp only [SWBreakStmtSafe, hnz, Bool.false_eq_true, ↓reduceIte] at hsafe; exact hsafe
                            obtain ⟨nE, stElseEnd, hexElse, hpkElse, hrelElse, _⟩ :=
                              ihe bctx c6 c7 r6 r7 pcElseStart pcJoin valid validE env w stElse0
                                hsafeE { hrelT with pcEq := rfl } hm6 hvalE
                            cases hctrlE : (evalSWBreakStmt [] e env w).2.2 with
                            | brk =>
                              rw [hctrlE] at hrelElse
                              refine ⟨nt + 1 + nE, stElseEnd, (hexT.trans (.single hsJe)).trans hexElse,
                                hpkElse.trans hpkT, ?_, hm7⟩
                              simp only [evalSWBreakStmt, hnz, Bool.false_eq_true, ↓reduceIte, hctrlE]
                              exact hrelElse
                            | cont =>
                              rw [hctrlE] at hrelElse
                              refine ⟨nt + 1 + nE, stElseEnd, (hexT.trans (.single hsJe)).trans hexElse,
                                hpkElse.trans hpkT, ?_, hm7⟩
                              simp only [evalSWBreakStmt, hnz, Bool.false_eq_true, ↓reduceIte, hctrlE]
                              exact raStateRel_subset_valid_b (fun s hs => (mem_listInterNat_b.mp hs).2) hrelElse
                        · cases hval
                    · cases hval
  | forLoop countSlot iterSlot body ihb =>
    intro bctx cur cEnd rest rEnd pc pcEnd valid validEnd env w st hsafe hrel hm hval
    simp only [validateRABreakLinkedStmt] at hval
    split at hval
    · rename_i hguard
      simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at hguard
      rcases hguard with ⟨⟨⟨hcntValid, hcntNotW⟩, hiterNotW⟩, hneCI⟩
      cases hlocC : plan.loc? countSlot with
      | none => rw [hlocC] at hval; cases hval
      | some locCnt =>
        rw [hlocC] at hval
        cases hlocI : plan.loc? iterSlot with
        | none => rw [hlocI] at hval; cases hval
        | some locIter =>
          rw [hlocI] at hval
          cases locIter with
          | const _ => cases hval
          | reg rIter =>
            dsimp only at hval
            cases hinitCon : consumeLinkedInsts [.base (.xorSelf32 rIter)] cur rest pc with
            | err => rw [hinitCon] at hval; cases hval
            | ok c1 r1 pcHead =>
              rw [hinitCon] at hval; dsimp only at hval
              split at hval
              · rename_i hinvMem
                simp only [Bool.and_eq_true, List.contains_iff_mem] at hinvMem
                let loopInv := addUniqueNat iterSlot (evictSameLoc plan iterSlot valid)
                cases hcmp : consumeLinkedInsts (loadLocToRegInsts .rax (.reg rIter) ++
                    loadLocToRegInsts .rcx locCnt ++ [.base (.cmpRR .rax .rcx)]) c1 r1 pcHead with
                | err => rw [hcmp] at hval; cases hval
                | ok c2 r2 pc2 =>
                  rw [hcmp] at hval; dsimp only at hval
                  cases hjaeOp : consumeBytesAt [0x0f, 0x83] c2 r2 pc2 with
                  | err => rw [hjaeOp] at hval; cases hval
                  | ok c3 r3 pc3 =>
                    rw [hjaeOp] at hval; dsimp only at hval
                    cases hjaeRel : readRel32At c3 r3 pc3 with
                    | err => rw [hjaeRel] at hval; cases hval
                    | ok c4 r4 pcBodyStart relExit =>
                      rw [hjaeRel] at hval; dsimp only at hval
                      cases happE : applyRel32 pcBodyStart relExit with
                      | none => rw [happE] at hval; cases hval
                      | some pcExitExpected =>
                        rw [happE] at hval; dsimp only at hval
                        cases hvalB : validateRABreakLinkedStmt plan (some (pcExitExpected, loopInv))
                            body c4 r4 pcBodyStart loopInv with
                        | err => rw [hvalB] at hval; cases hval
                        | ok c5 r5 pcInc validBodyOut =>
                          rw [hvalB] at hval; dsimp only at hval
                          split at hval
                          · rename_i hsubOut
                            cases hincCon : consumeLinkedInsts [.base (.incReg rIter)] c5 r5 pcInc with
                            | err => rw [hincCon] at hval; cases hval
                            | ok c6 r6 pc6 =>
                              rw [hincCon] at hval; dsimp only at hval
                              cases hjmpOp : consumeBytesAt [0xe9] c6 r6 pc6 with
                              | err => rw [hjmpOp] at hval; cases hval
                              | ok c7 r7 pc7 =>
                                rw [hjmpOp] at hval; dsimp only at hval
                                cases hjmpRel : readRel32At c7 r7 pc7 with
                                | err => rw [hjmpRel] at hval; cases hval
                                | ok c8 r8 pcExit relBack =>
                                  rw [hjmpRel] at hval; dsimp only at hval
                                  split at hval
                                  · rename_i htgt
                                    simp only [Bool.and_eq_true, beq_iff_eq, ScanValRes.ok.injEq] at htgt hval
                                    rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                                    rcases htgt with ⟨hpcExitEq, hrelBack⟩
                                    subst hpcExitEq
                                    have hwl := hwfU.2.2.2.2.2.2.2.2.2 iterSlot (.reg rIter) hlocI
                                    simp only [wfRALinkedSlotLoc, Bool.and_eq_true] at hwl
                                    have hneRsp : (rIter == .rsp) = false := beq_false_of_ne (allocatable_ne_scratch_arg_b hwl.1).1
                                    simp only [consumeLinkedInsts] at hinitCon
                                    cases hcXor : consumeBytesAt (encodeLinkedInst (.base (.xorSelf32 rIter))) cur rest pc with
                                    | err => rw [hcXor] at hinitCon; cases hinitCon
                                    | ok ca ra pca =>
                                      rw [hcXor] at hinitCon; injection hinitCon with e1 e2 e3; subst e1 e2 e3
                                      let st0 : RALinkedState := { st with regs := updateReg st.regs rIter 0#64, flags := flagsOfTest 0#64, pc := pca }
                                      obtain ⟨hs0, hmHead⟩ := exec_single_nonCall_b (readable := init.readable)
                                        (writable := writable) (havoc := havoc) (st' := st0) hm hcXor trivial
                                        hrel.notHalted hrel.pcEq (by simp [stepRANonCall, hneRsp, st0])
                                      have hrel0 : RAStateRel plan init stackLimit pca loopInv
                                          (updateSlot env iterSlot 0#64) w st0 :=
                                        raStateRel_write_reg_b hwfPlan hlocI hrel
                                      have hm2 := consumeLinkedInsts_cursor_b hmHead hcmp
                                      obtain ⟨hbJae, hm4, hpc4Eq⟩ := hasBytesAt_jcc_of_readRel32_b (cc := .uge) hm2 hjaeOp hjaeRel
                                      have hm5 := validateRABreakLinkedStmt_cursor body hm4 hvalB
                                      have hm6 := consumeLinkedInsts_cursor_b hm5 hincCon
                                      obtain ⟨hbJmp, hm8, hpc8Eq⟩ := hasBytesAt_jmp_of_readRel32_b hm6 hjmpOp hjmpRel
                                      have hpc6Eq : pc6 = pcExit - 5 := by omega
                                      have hiterUnal : ∀ s ∈ loopInv, s ≠ iterSlot →
                                          ∃ sLoc, plan.loc? s = some sLoc ∧ (RALinkedSlotLoc.reg rIter).samePhysicalLoc sLoc = false := by
                                        intro s hs hne
                                        rcases mem_addUniqueNat_b.mp hs with rfl | hev
                                        · exact absurd rfl hne
                                        · exact (mem_evictSameLoc_b hlocI).mp hev |>.2
                                      have hbodyExec : ∀ (e : SlotEnv) (w0 : World) (stB0 : RALinkedState),
                                          SWBreakStmtSafe [] init.readable writable body e w0 →
                                          RAStateRel plan init stackLimit pcBodyStart loopInv e w0 stB0 →
                                          let res := evalSWBreakStmt [] body e w0
                                          ∃ (nb : Nat) (stB : RALinkedState),
                                            ExecRALinked image [] init.readable writable havoc nb stB0 stB ∧
                                            stB.peakStack = stB0.peakStack ∧
                                            (match res.2.2 with
                                             | .cont => RAStateRel plan init stackLimit pcInc loopInv res.1 res.2.1 stB
                                             | .brk  => RAStateRel plan init stackLimit pcExit loopInv res.1 res.2.1 stB) := by
                                        intro e w0 stB0 hsB hrelB0
                                        obtain ⟨nb, stB, hexB, hpkB, hrelB, _⟩ :=
                                          ihb (some (pcExit, loopInv)) c4 c5 r4 r5 pcBodyStart pcInc loopInv validBodyOut e w0 stB0 hsB hrelB0 hm4 hvalB
                                        refine ⟨nb, stB, hexB, hpkB, ?_⟩
                                        cases hcb : (evalSWBreakStmt [] body e w0).2.2 with
                                        | cont =>
                                          rw [hcb] at hrelB
                                          exact raStateRel_subset_valid_b (mem_of_listSubsetNat_b hsubOut) hrelB
                                        | brk =>
                                          rw [hcb] at hrelB; exact hrelB
                                      rcases hsafe with ⟨hltCnt, hiterSafe⟩
                                      have hcnt0 : updateSlot env iterSlot 0#64 countSlot = env countSlot := by
                                        simp [updateSlot, beq_false_of_ne hneCI]
                                      obtain ⟨nLoop, stEnd, hexLoop, hpkLoop, hrelEnd⟩ :=
                                        exec_forLoop_break_iter (prog := prog) (plan := plan) (init := init)
                                          (writable := writable) (havoc := havoc)
                                          hwfPlan hlim hfit hcntNotW hiterNotW hneCI hlocC hlocI
                                          hinvMem.1 hinvMem.2 hiterUnal rfl (fun _ h => by cases h)
                                          hmHead hcmp hbJae hpc4Eq happE hm5
                                          (by rw [← hpc6Eq]; exact hincCon)
                                          (by rw [← hpc6Eq]; exact hbJmp) (by omega) hrelBack hbodyExec
                                          (env countSlot).toNat 0 (updateSlot env iterSlot 0#64) w st0
                                          (by rw [hcnt0]; omega) (by rw [hcnt0]; exact hltCnt)
                                          (by simp [updateSlot]) hiterSafe hrel0
                                      exact ⟨nLoop + 1, stEnd, ExecRALinked.step hs0 hexLoop, hpkLoop, hrelEnd, hm8⟩
                                  · cases hval
                          · cases hval
              · cases hval
          | spill dIter =>
            dsimp only at hval
            cases hinitCon : consumeLinkedInsts [.base (.xorSelf32 .rax), storeSpillInst dIter .rax] cur rest pc with
            | err => rw [hinitCon] at hval; cases hval
            | ok c1 r1 pcHead =>
              rw [hinitCon] at hval; dsimp only at hval
              split at hval
              · rename_i hinvMem
                simp only [Bool.and_eq_true, List.contains_iff_mem] at hinvMem
                let loopInv := addUniqueNat iterSlot (evictSameLoc plan iterSlot valid)
                cases hcmp : consumeLinkedInsts (loadLocToRegInsts .rax (.spill dIter) ++
                    loadLocToRegInsts .rcx locCnt ++ [.base (.cmpRR .rax .rcx)]) c1 r1 pcHead with
                | err => rw [hcmp] at hval; cases hval
                | ok c2 r2 pc2 =>
                  rw [hcmp] at hval; dsimp only at hval
                  cases hjaeOp : consumeBytesAt [0x0f, 0x83] c2 r2 pc2 with
                  | err => rw [hjaeOp] at hval; cases hval
                  | ok c3 r3 pc3 =>
                    rw [hjaeOp] at hval; dsimp only at hval
                    cases hjaeRel : readRel32At c3 r3 pc3 with
                    | err => rw [hjaeRel] at hval; cases hval
                    | ok c4 r4 pcBodyStart relExit =>
                      rw [hjaeRel] at hval; dsimp only at hval
                      cases happE : applyRel32 pcBodyStart relExit with
                      | none => rw [happE] at hval; cases hval
                      | some pcExitExpected =>
                        rw [happE] at hval; dsimp only at hval
                        cases hvalB : validateRABreakLinkedStmt plan (some (pcExitExpected, loopInv))
                            body c4 r4 pcBodyStart loopInv with
                        | err => rw [hvalB] at hval; cases hval
                        | ok c5 r5 pcInc validBodyOut =>
                          rw [hvalB] at hval; dsimp only at hval
                          split at hval
                          · rename_i hsubOut
                            cases hincCon : consumeLinkedInsts [loadSpillInst .rax dIter, .base (.incReg .rax), storeSpillInst dIter .rax] c5 r5 pcInc with
                            | err => rw [hincCon] at hval; cases hval
                            | ok c6 r6 pc6 =>
                              rw [hincCon] at hval; dsimp only at hval
                              cases hjmpOp : consumeBytesAt [0xe9] c6 r6 pc6 with
                              | err => rw [hjmpOp] at hval; cases hval
                              | ok c7 r7 pc7 =>
                                rw [hjmpOp] at hval; dsimp only at hval
                                cases hjmpRel : readRel32At c7 r7 pc7 with
                                | err => rw [hjmpRel] at hval; cases hval
                                | ok c8 r8 pcExit relBack =>
                                  rw [hjmpRel] at hval; dsimp only at hval
                                  split at hval
                                  · rename_i htgt
                                    simp only [Bool.and_eq_true, beq_iff_eq, ScanValRes.ok.injEq] at htgt hval
                                    rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                                    rcases htgt with ⟨hpcExitEq, hrelBack⟩
                                    subst hpcExitEq
                                    obtain ⟨cX, rX, pcX, hxor, hsto⟩ :=
                                      consumeLinkedInsts_append_b (xs := [.base (.xorSelf32 .rax)])
                                        (ys := [storeSpillInst dIter .rax]) hinitCon
                                    simp only [consumeLinkedInsts] at hxor
                                    cases hcXor : consumeBytesAt (encodeLinkedInst (.base (.xorSelf32 .rax))) cur rest pc with
                                    | err => rw [hcXor] at hxor; cases hxor
                                    | ok ca ra pca =>
                                      rw [hcXor] at hxor; injection hxor with e1 e2 e3; subst e1 e2 e3
                                      let stX : RALinkedState := { st with regs := updateReg st.regs .rax 0#64, flags := flagsOfTest 0#64, pc := pca }
                                      obtain ⟨hsX, hmX⟩ := exec_single_nonCall_b (readable := init.readable)
                                        (writable := writable) (havoc := havoc) (st' := stX) hm hcXor trivial
                                        hrel.notHalted hrel.pcEq (by simp [stepRANonCall, stX])
                                      have hrelX : RAStateRel plan init stackLimit pca valid env w stX :=
                                        raStateRel_update_scratch_b hwfPlan ⟨rfl, by decide, by decide⟩ hrel
                                      obtain ⟨n0, st0, hex0, hpk0, _, hrel0, hmHead⟩ :=
                                        exec_storeRegToLocInsts_b (readable := init.readable)
                                          (writable := writable) (havoc := havoc) (val := 0#64) hwfPlan hlim hfit
                                          ⟨rfl, by decide, by decide⟩ (by dsimp only [stX]; exact updateReg_eq _ _ _) hlocI rfl hrelX hmX hsto
                                      have hm2 := consumeLinkedInsts_cursor_b hmHead hcmp
                                      obtain ⟨hbJae, hm4, hpc4Eq⟩ := hasBytesAt_jcc_of_readRel32_b (cc := .uge) hm2 hjaeOp hjaeRel
                                      have hm5 := validateRABreakLinkedStmt_cursor body hm4 hvalB
                                      have hm6 := consumeLinkedInsts_cursor_b hm5 hincCon
                                      obtain ⟨hbJmp, hm8, hpc8Eq⟩ := hasBytesAt_jmp_of_readRel32_b hm6 hjmpOp hjmpRel
                                      have hpc6Eq : pc6 = pcExit - 5 := by omega
                                      have hiterUnal : ∀ s ∈ loopInv, s ≠ iterSlot →
                                          ∃ sLoc, plan.loc? s = some sLoc ∧ (RALinkedSlotLoc.spill dIter).samePhysicalLoc sLoc = false := by
                                        intro s hs hne
                                        rcases mem_addUniqueNat_b.mp hs with rfl | hev
                                        · exact absurd rfl hne
                                        · exact (mem_evictSameLoc_b hlocI).mp hev |>.2
                                      have hbodyExec : ∀ (e : SlotEnv) (w0 : World) (stB0 : RALinkedState),
                                          SWBreakStmtSafe [] init.readable writable body e w0 →
                                          RAStateRel plan init stackLimit pcBodyStart loopInv e w0 stB0 →
                                          let res := evalSWBreakStmt [] body e w0
                                          ∃ (nb : Nat) (stB : RALinkedState),
                                            ExecRALinked image [] init.readable writable havoc nb stB0 stB ∧
                                            stB.peakStack = stB0.peakStack ∧
                                            (match res.2.2 with
                                             | .cont => RAStateRel plan init stackLimit pcInc loopInv res.1 res.2.1 stB
                                             | .brk  => RAStateRel plan init stackLimit pcExit loopInv res.1 res.2.1 stB) := by
                                        intro e w0 stB0 hsB hrelB0
                                        obtain ⟨nb, stB, hexB, hpkB, hrelB, _⟩ :=
                                          ihb (some (pcExit, loopInv)) c4 c5 r4 r5 pcBodyStart pcInc loopInv validBodyOut e w0 stB0 hsB hrelB0 hm4 hvalB
                                        refine ⟨nb, stB, hexB, hpkB, ?_⟩
                                        cases hcb : (evalSWBreakStmt [] body e w0).2.2 with
                                        | cont =>
                                          rw [hcb] at hrelB
                                          exact raStateRel_subset_valid_b (mem_of_listSubsetNat_b hsubOut) hrelB
                                        | brk =>
                                          rw [hcb] at hrelB; exact hrelB
                                      rcases hsafe with ⟨hltCnt, hiterSafe⟩
                                      have hcnt0 : updateSlot env iterSlot 0#64 countSlot = env countSlot := by
                                        simp [updateSlot, beq_false_of_ne hneCI]
                                      obtain ⟨nLoop, stEnd, hexLoop, hpkLoop, hrelEnd⟩ :=
                                        exec_forLoop_break_iter (prog := prog) (plan := plan) (init := init)
                                          (writable := writable) (havoc := havoc)
                                          hwfPlan hlim hfit hcntNotW hiterNotW hneCI hlocC hlocI
                                          hinvMem.1 hinvMem.2 hiterUnal rfl (fun _ h => by cases h)
                                          hmHead hcmp hbJae hpc4Eq happE hm5
                                          (by rw [← hpc6Eq]; exact hincCon)
                                          (by rw [← hpc6Eq]; exact hbJmp) (by omega) hrelBack hbodyExec
                                          (env countSlot).toNat 0 (updateSlot env iterSlot 0#64) w st0
                                          (by rw [hcnt0]; omega) (by rw [hcnt0]; exact hltCnt)
                                          (by simp [updateSlot]) hiterSafe hrel0
                                      exact ⟨n0 + 1 + nLoop, stEnd, (ExecRALinked.step hsX hex0).trans hexLoop,
                                        hpkLoop.trans hpk0, hrelEnd, hm8⟩
                                  · cases hval
                          · cases hval
              · cases hval
    · cases hval
  | breakIf condSlot =>
    intro bctx cur cEnd rest rEnd pc pcEnd valid validEnd env w st _ hrel hm hval
    simp only [validateRABreakLinkedStmt] at hval
    cases bctx with
    | none => cases hval
    | some ctx =>
      rcases ctx with ⟨pcExitExpected, loopInv⟩
      dsimp only at hval
      split at hval
      · rename_i hchk
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hchk
        cases hlocC : plan.loc? condSlot with
        | none => rw [hlocC] at hval; cases hval
        | some locC =>
          rw [hlocC] at hval; dsimp only at hval
          cases htest : consumeLinkedInsts (raTestInsts locC) cur rest pc with
          | err => rw [htest] at hval; cases hval
          | ok c1 r1 pc1 =>
            rw [htest] at hval; dsimp only at hval
            cases hjnzOp : consumeBytesAt [0x0f, 0x85] c1 r1 pc1 with
            | err => rw [hjnzOp] at hval; cases hval
            | ok c2 r2 pc2 =>
              rw [hjnzOp] at hval; dsimp only at hval
              cases hjnzRel : readRel32At c2 r2 pc2 with
              | err => rw [hjnzRel] at hval; cases hval
              | ok c3 r3 pcAfter relBreak =>
                rw [hjnzRel] at hval; dsimp only at hval
                split at hval
                · rename_i htgt
                  simp only [beq_iff_eq, ScanValRes.ok.injEq] at htgt hval
                  rcases hval with ⟨rfl, rfl, rfl, rfl⟩
                  obtain ⟨nt, stT, hexT, hpkT, hflgT, hrelT, hm1⟩ :=
                    exec_raTestInsts_b hwfPlan hchk.1 hlocC hrel hm htest
                  obtain ⟨hbJnz, hm3, hpc3Eq⟩ := hasBytesAt_jcc_of_readRel32_b (cc := .ne) hm1 hjnzOp hjnzRel
                  have hdecJnz : decodeLinkedAt image stT.pc = some (.base (.jccRel32 .ne relBreak), pcAfter) := by
                    rw [hrelT.pcEq, hpc3Eq]
                    exact decodeLinkedAt_of_hasBytesAt image pc1 (.base (.jccRel32 .ne relBreak)) trivial hbJnz
                  by_cases hnz : env condSlot != 0#64
                  · have hneTrue : evalCond .ne stT.flags = true := by
                      rw [hflgT]; simp only [evalCond, flagsOfTest]
                      cases hbeq : (env condSlot == 0#64) with
                      | false => rfl
                      | true => simp [bne, hbeq] at hnz
                    let stBrk : RALinkedState := { stT with pc := pcExitExpected }
                    have hsJnz : StepRALinked image [] init.readable writable havoc stT stBrk :=
                      StepRALinked.nonCall stT stBrk (.base (.jccRel32 .ne relBreak)) pcAfter
                        hrelT.notHalted hdecJnz (by simp [stepRANonCall, stBrk, hneTrue, htgt])
                    refine ⟨nt + 1, stBrk, hexT.trans (.single hsJnz), hpkT, ?_, hm3⟩
                    simp only [evalSWBreakStmt, hnz, ↓reduceIte]
                    exact raStateRel_subset_valid_b (mem_of_listSubsetNat_b hchk.2) { hrelT with pcEq := rfl }
                  · have hneFalse : evalCond .ne stT.flags = false := by
                      rw [hflgT]; simp only [evalCond, flagsOfTest]
                      cases hbeq : (env condSlot == 0#64) with
                      | true => rfl
                      | false => exact absurd (by simp [bne, hbeq]) hnz
                    let stCont : RALinkedState := { stT with pc := pcAfter }
                    have hsJnz : StepRALinked image [] init.readable writable havoc stT stCont :=
                      StepRALinked.nonCall stT stCont (.base (.jccRel32 .ne relBreak)) pcAfter
                        hrelT.notHalted hdecJnz (by simp [stepRANonCall, stCont, hneFalse])
                    refine ⟨nt + 1, stCont, hexT.trans (.single hsJnz), hpkT, ?_, hm3⟩
                    simp only [evalSWBreakStmt, hnz]
                    exact { hrelT with pcEq := rfl }
                · cases hval
      · cases hval
  | pair s1 s2 ih1 ih2 =>
    intro bctx cur cEnd rest rEnd pc pcEnd valid validEnd env w st hsafe hrel hm hval
    simp only [validateRABreakLinkedStmt] at hval
    cases hval1 : validateRABreakLinkedStmt plan bctx s1 cur rest pc valid with
    | err => rw [hval1] at hval; cases hval
    | ok c1 r1 pc1 v1 =>
      rw [hval1] at hval
      rcases hsafe with ⟨hs1, hs2⟩
      obtain ⟨n1, st1, hex1, hpk1, hrel1, hm1⟩ :=
        ih1 bctx cur c1 rest r1 pc pc1 valid v1 env w st hs1 hrel hm hval1
      cases hctrl1 : (evalSWBreakStmt [] s1 env w).2.2 with
      | brk =>
        -- Short-circuit! `s1` broke out of the loop, so `s2` is NOT executed and `st1` is already at `pcExitExpected`!
        rw [hctrl1] at hrel1
        have hmEnd := validateRABreakLinkedStmt_cursor s2 hm1 hval
        refine ⟨n1, st1, hex1, hpk1, ?_, hmEnd⟩
        simp only [evalSWBreakStmt, hctrl1]
        exact hrel1
      | cont =>
        rw [hctrl1] at hrel1
        dsimp only at hs2
        rw [hctrl1] at hs2
        obtain ⟨n2, st2, hex2, hpk2, hrel2, hm2⟩ :=
          ih2 bctx c1 cEnd r1 rEnd pc1 pcEnd v1 validEnd
            (evalSWBreakStmt [] s1 env w).1 (evalSWBreakStmt [] s1 env w).2.1 st1
            hs2 hrel1 hm1 hval
        refine ⟨n1 + n2, st2, hex1.trans hex2, hpk2.trans hpk1, ?_, hm2⟩
        simp only [evalSWBreakStmt, hctrl1]
        exact hrel2

/-- **Master General Soundness Theorem (`validateRABreakLinked_sound`):**
For ANY `SWBreakProg`, `RALinkedPlan`, and concrete machine-byte image `imageChunks` passing
`validateRABreakLinked`, executing `imageChunks.flatten` from ANY valid `MemAbiInitState`
with ANY `stackMem0` and `havoc` terminates with `BreakLinkedPost`: exact return value in `rax`,
exact heap memory, frame preservation, SysV callee-saved preservation, and `peakStack ≤ raPlanCallerStack plan`! -/
theorem validateRABreakLinked_sound
    (prog : SWBreakProg) (plan : RALinkedPlan) (imageChunks : List (List UInt8))
    (hval : validateRABreakLinked prog plan imageChunks = true)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (havoc : RAHavoc)
    (hok : BreakEntryOK prog plan init writable stackLimit) :
    ∃ (n : Nat) (post : RALinkedState),
      ExecRALinked imageChunks.flatten [] init.readable writable havoc n
        (mkInitialRAState init stackLimit stackMem0) post ∧
      BreakLinkedPost prog plan init writable stackLimit post := by
  rcases hok with ⟨hfit, hdisj, hsafe⟩
  unfold validateRABreakLinked at hval
  cases hwf : wfRABreakPlan plan prog with
  | false => rw [hwf] at hval; simp at hval
  | true =>
    rw [hwf] at hval; simp only [↓reduceIte] at hval
    cases hsave : consumeLinkedInsts (prologueSaveInsts plan) [] imageChunks 0 with
    | err => rw [hsave] at hval; cases hval
    | ok c1 r1 pc1 =>
      rw [hsave] at hval; dsimp only at hval
      cases hargs : validatePrologueArgs plan 0 raArgGprs c1 r1 pc1 [] with
      | err => rw [hargs] at hval; cases hval
      | ok c2 r2 pc2 valid0 =>
        rw [hargs] at hval; dsimp only at hval
        cases hbody : validateRABreakLinkedStmt plan none prog.body c2 r2 pc2 valid0 with
        | err => rw [hbody] at hval; cases hval
        | ok c3 r3 pc3 validEnd =>
          rw [hbody] at hval; dsimp only at hval
          cases hretC : validEnd.contains prog.retSlot with
          | false => rw [hretC] at hval; simp at hval
          | true =>
            rw [hretC] at hval; simp only [↓reduceIte] at hval
            have hretValid : prog.retSlot ∈ validEnd := List.contains_iff_mem.mp hretC
            cases hretLoc : plan.loc? prog.retSlot with
            | none => rw [hretLoc] at hval; cases hval
            | some retLoc =>
              rw [hretLoc] at hval; dsimp only at hval
              cases hepi : consumeLinkedInsts (epilogueRestoreInsts plan retLoc) c3 r3 pc3 with
              | err => rw [hepi] at hval; cases hval
              | ok c4 r4 pc4 =>
                obtain ⟨nP, stP, hexP, hpkP, hrelP, hmP⟩ :=
                  exec_prologue_b (writable := writable) (havoc := havoc) (stackMem0 := stackMem0)
                    hwf hdisj hfit hsave hargs
                obtain ⟨nB, stB, hexB, hpkB, hrelB, hmB⟩ :=
                  validateRABreakLinkedStmt_sound (writable := writable) (havoc := havoc)
                    hwf hdisj hfit prog.body none c2 c3 r2 r3 pc2 pc3 valid0 validEnd
                    (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } stP
                    hsafe hrelP hmP hbody
                cases hctrl : (evalSWBreakStmt [] prog.body
                    (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).2.2 with
                | brk =>
                  rw [hctrl] at hrelB; exact False.elim hrelB
                | cont =>
                  rw [hctrl] at hrelB
                  have hframeSpec : memFramePreserved init.mem0
                      (evalSWBreakStmt [] prog.body
                        (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).2.1.mem
                      writable :=
                    evalSWBreakStmt_frame_preserved [] init.readable writable prog.body _ _ hsafe
                  have hpeakLe : stB.peakStack ≤ raPlanCallerStack plan := by
                    rw [hpkB, hpkP]; exact Nat.le_refl _
                  have hspecEq : evalSWBreakProg prog [] init.rdi init.rsi init.rdx init.rcx init.mem0 =
                      ((evalSWBreakStmt [] prog.body
                          (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).1 prog.retSlot,
                       (evalSWBreakStmt [] prog.body
                          (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 }).2.1.mem) := rfl
                  obtain ⟨nE, post, hexE, hpost, _⟩ :=
                    exec_epilogue_b (writable := writable) (havoc := havoc)
                      hwf hdisj hframeSpec hpeakLe hspecEq hretValid hretLoc hrelB hmB hepi
                  exact ⟨nP + nB + nE, post, (hexP.trans hexB).trans hexE, hpost⟩


/-! ============================================================================
    SECTION 4: Concrete 12-Byte Relative-Link BST Lookup Kernel (`bstBreakProg`)
               Compiled via `noble-lower compile-store-world-regalloc --canonical-linked-pcc`
               (703 B, 112 B Static Stack) + Non-Vacuity & 1-Bit Tamper Control
    ============================================================================ -/

def bstBreakProg : SWBreakProg where
  numSlots := 51
  frameBytes := 416
  retSlot := 19
  body :=
    .pair
      (.pair
        (.pair
          (.pair
            (.setConst 4 (0x0000000000000000#64))
            (.pair
              (.setConst 5 (0x0000000000000001#64))
              (.setConst 6 (0x0000000000000004#64))))
          (.pair
            (.pair
              (.setConst 7 (0x0000000000000008#64))
              (.setConst 8 (0x000000000000000c#64)))
            (.pair
              (.setConst 9 (0x0000000000000010#64))
              (.setConst 10 (0x0000000000000013#64)))))
        (.pair
          (.pair
            (.setConst 11 (0x0000000000000100#64))
            (.pair
              (.setConst 12 (0x0000000000000c00#64))
              (.setConst 13 (0x0000000000000c04#64))))
          (.pair
            (.pair
              (.setConst 14 (0x000000004e52454c#64))
              (.setConst 15 (0x000000000000aaab#64)))
            (.pair
              (.setConst 16 (0x00000000ffffffff#64))
              (.setConst 17 (0xffffffffffffffff#64))))))
      (.pair
        (.pair
          (.pair
            (.setConst 18 (0xffffffffffffffea#64))
            (.pair
              (.copy 19 18)
              (.load .ram .u32 20 0 4)))
          (.pair
            (.pair
              (.load .ram .u32 21 0 6)
              (.load .ram .u32 22 0 7))
            (.pair
              (.load .ram .u32 23 0 8)
              (.binOp .eq 24 20 14))))
        (.pair
          (.pair
            (.pair
              (.binOp .eq 25 23 4)
              (.binOp .ule 26 22 11))
            (.pair
              (.binOp .ule 27 21 22)
              (.binOp .ule 28 21 11)))
          (.pair
            (.pair
              (.binOp .band 29 24 25)
              (.binOp .band 30 26 27))
            (.pair
              (.binOp .band 31 29 30)
              (.ifNz 31
                (.ifNz 28
                  (.pair
                    (.pair
                      (.binOp .mul 32 21 8)
                      (.pair
                        (.binOp .add 33 9 32)
                        (.binOp .band 34 3 16)))
                    (.pair
                      (.pair
                        (.copy 35 9)
                        (.copy 36 17))
                      (.pair
                        (.forLoop 21 37
                          (.pair
                            (.pair
                              (.binOp .ult 38 13 35)
                              (.breakIf 38))
                            (.pair
                              (.load .ram .u32 39 0 35)
                              (.pair
                                (.binOp .eq 40 34 39)
                                (.ifNz 40
                                  (.pair
                                    (.pair
                                      (.binOp .sub 41 35 9)
                                      (.binOp .mul 42 41 15))
                                    (.pair
                                      (.binOp .shr 36 42 10)
                                      (.breakIf 5)))
                                  (.pair
                                    (.pair
                                      (.pair
                                        (.binOp .ult 43 34 39)
                                        (.pair
                                          (.copy 44 7)
                                          (.ifNz 43
                                            (.copy 44 6)
                                            (.nop))))
                                      (.pair
                                        (.binOp .add 45 35 44)
                                        (.pair
                                          (.load .ram .u32 46 0 45)
                                          (.binOp .eq 47 46 4))))
                                    (.pair
                                      (.pair
                                        (.breakIf 47)
                                        (.pair
                                          (.binOp .ule 48 12 46)
                                          (.breakIf 48)))
                                      (.pair
                                        (.pair
                                          (.binOp .add 49 35 46)
                                          (.binOp .ule 50 33 49))
                                        (.pair
                                          (.breakIf 50)
                                          (.copy 35 49))))))))))
                        (.copy 19 36))))
                  (.nop))
                (.nop))))))

def bstBreakPlan : RALinkedPlan where
  numSlots := 51
  argCount := 4
  savedRegs := [.rbx, .r12, .r13, .r14, .r15]
  frameBytes := 64
  slotLocs := [
    .reg .r12,
    .reg .r13,
    .reg .r15,
    .spill 64,
    .const (0x0000000000000000#64),
    .const (0x0000000000000001#64),
    .const (0x0000000000000004#64),
    .const (0x0000000000000008#64),
    .const (0x000000000000000c#64),
    .const (0x0000000000000010#64),
    .const (0x0000000000000013#64),
    .const (0x0000000000000100#64),
    .const (0x0000000000000c00#64),
    .const (0x0000000000000c04#64),
    .const (0x000000004e52454c#64),
    .const (0x000000000000aaab#64),
    .const (0x00000000ffffffff#64),
    .const (0xffffffffffffffff#64),
    .const (0xffffffffffffffea#64),
    .spill 24,
    .spill 16,
    .reg .r15,
    .reg .r13,
    .spill 32,
    .spill 40,
    .spill 16,
    .spill 32,
    .spill 48,
    .reg .r13,
    .spill 56,
    .spill 16,
    .spill 32,
    .reg .r13,
    .spill 16,
    .reg .r13,
    .reg .r8,
    .spill 8,
    .reg .r9,
    .reg .r10,
    .reg .r10,
    .reg .rbx,
    .reg .rbx,
    .reg .r14,
    .reg .rbx,
    .reg .r11,
    .reg .rbx,
    .reg .r10,
    .reg .rbx,
    .reg .rbx,
    .reg .rbx,
    .reg .r10
  ]

def bstBreakImageChunks : List (List UInt8) := [
  [0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x40, 0x49, 0x89, 0xfc, 0x49, 0x89, 0xf5, 0x49, 0x89, 0xd7, 0x48, 0x89, 0x4d, 0xc0, 0x48, 0xb8],
  [0xea, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x45, 0xe8, 0x4c, 0x89, 0xe0, 0x31, 0xc9, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xf0, 0x4c, 0x89, 0xe0, 0xb9, 0x04, 0x00, 0x00],
  [0x00, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc7, 0x4c, 0x89, 0xe0, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc5, 0x4c, 0x89, 0xe0, 0xb9, 0x0c, 0x00, 0x00, 0x00, 0x40],
  [0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xe0, 0x48, 0x8b, 0x45, 0xf0, 0xb9, 0x4c, 0x45, 0x52, 0x4e, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xd8, 0x48, 0x8b, 0x45],
  [0xe0, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xf0, 0x4c, 0x89, 0xe8, 0xb9, 0x00, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6],
  [0xc0, 0x48, 0x89, 0x45, 0xe0, 0x4c, 0x89, 0xf8, 0x4c, 0x89, 0xe9, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xd0, 0x4c, 0x89, 0xf8, 0xb9, 0x00, 0x01, 0x00, 0x00],
  [0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc5, 0x48, 0x8b, 0x45, 0xd8, 0x48, 0x8b, 0x4d, 0xf0, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xc8, 0x48, 0x8b, 0x45, 0xe0, 0x48],
  [0x8b, 0x4d, 0xd0, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xc8, 0x48, 0x8b, 0x4d, 0xf0, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xe0, 0x48, 0x8b, 0x45, 0xe0, 0x48, 0x85, 0xc0],
  [0x0f, 0x84, 0xa6, 0x01, 0x00, 0x00, 0x4d, 0x85, 0xed, 0x0f, 0x84, 0x98, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xf8, 0xb9, 0x0c, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc5, 0xb8, 0x10],
  [0x00, 0x00, 0x00, 0x4c, 0x89, 0xe9, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x45, 0xf0, 0x48, 0x8b, 0x45, 0xc0, 0x48, 0xb9, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x49, 0x89],
  [0xc5, 0x41, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x45, 0xf8, 0x45, 0x31, 0xc9, 0x4c, 0x89, 0xc8, 0x4c, 0x89, 0xf9, 0x48, 0x39],
  [0xc8, 0x0f, 0x83, 0x33, 0x01, 0x00, 0x00, 0xb8, 0x04, 0x0c, 0x00, 0x00, 0x4c, 0x89, 0xc1, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x85],
  [0x16, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xe0, 0x4c, 0x89, 0xc1, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xd1, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0],
  [0x48, 0x89, 0xc3, 0x48, 0x85, 0xdb, 0x0f, 0x84, 0x3f, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0xc3, 0x48, 0x89, 0xd8, 0xb9, 0xab, 0xaa],
  [0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xf0, 0xb9, 0x13, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x45, 0xf8, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0],
  [0x0f, 0x85, 0xb4, 0x00, 0x00, 0x00, 0xe9, 0xa7, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xd1, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0xc3, 0x41, 0xbb, 0x08],
  [0x00, 0x00, 0x00, 0x48, 0x85, 0xdb, 0x0f, 0x84, 0x0b, 0x00, 0x00, 0x00, 0x41, 0xbb, 0x04, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xd9, 0x48, 0x01, 0xc8],
  [0x48, 0x89, 0xc3, 0x4c, 0x89, 0xe0, 0x48, 0x89, 0xd9, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc2, 0x4c, 0x89, 0xd0, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89],
  [0xc3, 0x48, 0x85, 0xdb, 0x0f, 0x85, 0x50, 0x00, 0x00, 0x00, 0xb8, 0x00, 0x0c, 0x00, 0x00, 0x4c, 0x89, 0xd1, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0xc3, 0x48, 0x85],
  [0xdb, 0x0f, 0x85, 0x33, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xd1, 0x48, 0x01, 0xc8, 0x48, 0x89, 0xc3, 0x48, 0x8b, 0x45, 0xf0, 0x48, 0x89, 0xd9, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0],
  [0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc2, 0x4d, 0x85, 0xd2, 0x0f, 0x85, 0x0b, 0x00, 0x00, 0x00, 0x49, 0x89, 0xd8, 0x49, 0xff, 0xc1, 0xe9, 0xbe, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xf8, 0x48, 0x89],
  [0x45, 0xe8, 0xe9, 0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xe8, 0x48, 0x83, 0xc4, 0x40, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]
]

theorem bstBreak_image_len : bstBreakImageChunks.flatten.length = 703 := rfl

theorem bstBreak_validated :
    validateRABreakLinked bstBreakProg bstBreakPlan bstBreakImageChunks = true := rfl

theorem bstBreak_static_stack : raPlanCallerStack bstBreakPlan = 112 := rfl

/-- Readable precondition for `bstBreakProg`: any 4-byte aligned/unaligned offset `off ≤ 3084`
from `arenaBase` (covering the 16 B header + 256 × 12 B = 3,072 B node arena = 3,088 B total)
is authorized in `readable`. No assumptions on arena contents! -/
def bstBreakArenaReadable (readable : List MemRange) (arenaBase : BitVec 64) : Prop :=
  ∀ off : BitVec 64, off.toNat ≤ 3084 →
    inAnyRangeSpanB (arenaBase + off) 4 readable = true

/-- Syntactic check that `s` is pure straight-line scalar/break-free (`nop`/`setConst`/`copy`/`binOp`/`ifNz`/`pair`),
which is unconditionally memory-safe and never returns `.brk`! -/
private def swBreakPureNoBreak : SWBreakStmt → Bool
  | .nop | .setConst _ _ | .copy _ _ | .binOp _ _ _ _ => true
  | .ifNz _ t e => swBreakPureNoBreak t && swBreakPureNoBreak e
  | .pair a b => swBreakPureNoBreak a && swBreakPureNoBreak b
  | _ => false

private theorem swBreakPureNoBreak_safe (r w_r : List MemRange) :
    ∀ (s : SWBreakStmt) (env : SlotEnv) (w : World),
      swBreakPureNoBreak s = true →
      SWBreakStmtSafe [] r w_r s env w ∧ (evalSWBreakStmt [] s env w).2.2 = .cont
  | .nop, _, _, _ => ⟨trivial, rfl⟩
  | .setConst _ _, _, _, _ => ⟨trivial, rfl⟩
  | .copy _ _, _, _, _ => ⟨trivial, rfl⟩
  | .binOp _ _ _ _, _, _, _ => ⟨trivial, rfl⟩
  | .ifNz c t e, env, w, h => by
    simp only [swBreakPureNoBreak, Bool.and_eq_true] at h
    simp only [SWBreakStmtSafe, evalSWBreakStmt]
    split
    · exact swBreakPureNoBreak_safe r w_r t env w h.1
    · exact swBreakPureNoBreak_safe r w_r e env w h.2
  | .pair a b, env, w, h => by
    simp only [swBreakPureNoBreak, Bool.and_eq_true] at h
    obtain ⟨hsa, hca⟩ := swBreakPureNoBreak_safe r w_r a env w h.1
    obtain ⟨hsb, hcb⟩ := swBreakPureNoBreak_safe r w_r b (evalSWBreakStmt [] a env w).1 (evalSWBreakStmt [] a env w).2.1 h.2
    refine ⟨⟨hsa, ?_⟩, ?_⟩
    · dsimp only; rw [hca]; exact hsb
    · simp only [evalSWBreakStmt, hca]; exact hcb

private def swBreakNoMemAccess : SWBreakStmt → Bool
  | .nop | .setConst _ _ | .copy _ _ | .binOp _ _ _ _ | .breakIf _ => true
  | .ifNz _ t e => swBreakNoMemAccess t && swBreakNoMemAccess e
  | .pair a b => swBreakNoMemAccess a && swBreakNoMemAccess b
  | _ => false

private theorem swBreakNoMemAccess_safe (r w_r : List MemRange) :
    ∀ (s : SWBreakStmt) (env : SlotEnv) (w : World),
      swBreakNoMemAccess s = true → SWBreakStmtSafe [] r w_r s env w
  | .nop, _, _, _ => trivial
  | .setConst _ _, _, _, _ => trivial
  | .copy _ _, _, _, _ => trivial
  | .binOp _ _ _ _, _, _, _ => trivial
  | .breakIf _, _, _, _ => trivial
  | .ifNz c t e, env, w, h => by
    simp only [swBreakNoMemAccess, Bool.and_eq_true] at h
    simp only [SWBreakStmtSafe]
    split
    · exact swBreakNoMemAccess_safe r w_r t env w h.1
    · exact swBreakNoMemAccess_safe r w_r e env w h.2
  | .pair a b, env, w, h => by
    simp only [swBreakNoMemAccess, Bool.and_eq_true] at h
    refine ⟨swBreakNoMemAccess_safe r w_r a env w h.1, ?_⟩
    dsimp only
    cases (evalSWBreakStmt [] a env w).2.2 with
    | brk => trivial
    | cont => exact swBreakNoMemAccess_safe r w_r b _ _ h.2

private theorem swBreakSafe_ifNz {r w_r : List MemRange}
    {c : Nat} {t e : SWBreakStmt} {env : SlotEnv} {w : World}
    (ht : (env c != 0#64) = true → SWBreakStmtSafe [] r w_r t env w)
    (he : (env c != 0#64) = false → SWBreakStmtSafe [] r w_r e env w) :
    SWBreakStmtSafe [] r w_r (.ifNz c t e) env w := by
  simp only [SWBreakStmtSafe]
  cases hc : (env c != 0#64)
  · simp [he hc]
  · simp [ht hc]

private theorem swBreakSafe_pair_cont {r w_r : List MemRange}
    {s1 s2 : SWBreakStmt} {env : SlotEnv} {w : World}
    (h1 : SWBreakStmtSafe [] r w_r s1 env w)
    (h2 : ∀ env1 w1, (evalSWBreakStmt [] s1 env w).2.2 = .cont →
            env1 = (evalSWBreakStmt [] s1 env w).1 →
            w1 = (evalSWBreakStmt [] s1 env w).2.1 →
            SWBreakStmtSafe [] r w_r s2 env1 w1) :
    SWBreakStmtSafe [] r w_r (.pair s1 s2) env w := by
  refine ⟨h1, ?_⟩
  dsimp only
  cases hc : (evalSWBreakStmt [] s1 env w).2.2 with
  | brk => trivial
  | cont => exact h2 _ _ hc rfl rfl

private theorem bstBreak_loopBody_safe (readable writable : List MemRange)
    (arenaBase : BitVec 64) (hread : bstBreakArenaReadable readable arenaBase) :
    ∀ (env : SlotEnv) (w : World),
      env 0 = arenaBase →
      env 6 = 0x0000000000000004#64 →
      env 7 = 0x0000000000000008#64 →
      env 13 = 0x0000000000000c04#64 →
      SWBreakStmtSafe [] readable writable
        (.pair
          (.pair
            (.binOp .ult 38 13 35)
            (.breakIf 38))
          (.pair
            (.load .ram .u32 39 0 35)
            (.pair
              (.binOp .eq 40 34 39)
              (.ifNz 40
                (.pair
                  (.pair
                    (.binOp .sub 41 35 9)
                    (.binOp .mul 42 41 15))
                  (.pair
                    (.binOp .shr 36 42 10)
                    (.breakIf 5)))
                (.pair
                  (.pair
                    (.pair
                      (.binOp .ult 43 34 39)
                      (.pair
                        (.copy 44 7)
                        (.ifNz 43
                          (.copy 44 6)
                          (.nop))))
                    (.pair
                      (.binOp .add 45 35 44)
                      (.pair
                        (.load .ram .u32 46 0 45)
                        (.binOp .eq 47 46 4))))
                  (.pair
                    (.pair
                      (.breakIf 47)
                      (.pair
                        (.binOp .ule 48 12 46)
                        (.breakIf 48)))
                    (.pair
                      (.pair
                        (.binOp .add 49 35 46)
                        (.binOp .ule 50 33 49))
                      (.pair
                        (.breakIf 50)
                        (.copy 35 49))))))))) env w := by
  intro env w h0 h6 h7 h13
  apply swBreakSafe_pair_cont (swBreakNoMemAccess_safe readable writable _ env w rfl)
  intro env1 w1 hc1 henv1 _
  have hle3076 : (env 35).toNat ≤ 3076 := by
    simp only [evalSWBreakStmt, evalScalarBinOp, updateSlot, beq_self_eq_true, ↓reduceIte, h13] at hc1
    cases hgt : BitVec.ult (0x0000000000000c04#64) (env 35) with
    | true => simp [hgt] at hc1
    | false =>
      unfold BitVec.ult at hgt
      have hnot : ¬ ((0x0000000000000c04#64 : BitVec 64).toNat < (env 35).toNat) := of_decide_eq_false hgt
      have h3076 : (0x0000000000000c04#64 : BitVec 64).toNat = 3076 := by decide
      omega
  have he1_0 : env1 0 = arenaBase := by
    rw [henv1, evalSWBreakStmt_preserves_unwritten [] 0 _ env w rfl, h0]
  have he1_6 : env1 6 = 0x0000000000000004#64 := by
    rw [henv1, evalSWBreakStmt_preserves_unwritten [] 6 _ env w rfl, h6]
  have he1_7 : env1 7 = 0x0000000000000008#64 := by
    rw [henv1, evalSWBreakStmt_preserves_unwritten [] 7 _ env w rfl, h7]
  have he1_35 : env1 35 = env 35 := by
    rw [henv1, evalSWBreakStmt_preserves_unwritten [] 35 _ env w rfl]
  apply swBreakSafe_pair_cont
  · exact ⟨rfl, by rw [he1_0, he1_35]; exact hread (env 35) (by omega)⟩
  intro env2 w2 _ henv2 _
  have he2_0 : env2 0 = arenaBase := by
    rw [henv2, evalSWBreakStmt_preserves_unwritten [] 0 _ env1 w1 rfl, he1_0]
  have he2_6 : env2 6 = 0x0000000000000004#64 := by
    rw [henv2, evalSWBreakStmt_preserves_unwritten [] 6 _ env1 w1 rfl, he1_6]
  have he2_7 : env2 7 = 0x0000000000000008#64 := by
    rw [henv2, evalSWBreakStmt_preserves_unwritten [] 7 _ env1 w1 rfl, he1_7]
  have he2_35 : env2 35 = env 35 := by
    rw [henv2, evalSWBreakStmt_preserves_unwritten [] 35 _ env1 w1 rfl, he1_35]
  apply swBreakSafe_pair_cont (swBreakNoMemAccess_safe readable writable _ env2 w2 rfl)
  intro env3 w3 _ henv3 _
  have he3_0 : env3 0 = arenaBase := by
    rw [henv3, evalSWBreakStmt_preserves_unwritten [] 0 _ env2 w2 rfl, he2_0]
  have he3_6 : env3 6 = 0x0000000000000004#64 := by
    rw [henv3, evalSWBreakStmt_preserves_unwritten [] 6 _ env2 w2 rfl, he2_6]
  have he3_7 : env3 7 = 0x0000000000000008#64 := by
    rw [henv3, evalSWBreakStmt_preserves_unwritten [] 7 _ env2 w2 rfl, he2_7]
  have he3_35 : env3 35 = env 35 := by
    rw [henv3, evalSWBreakStmt_preserves_unwritten [] 35 _ env2 w2 rfl, he2_35]
  apply swBreakSafe_ifNz
  · intro _; exact swBreakNoMemAccess_safe readable writable _ env3 w3 rfl
  · intro _
    apply swBreakSafe_pair_cont
    · apply swBreakSafe_pair_cont (swBreakNoMemAccess_safe readable writable _ env3 w3 rfl)
      intro env4 w4 _ henv4 _
      have he4_0 : env4 0 = arenaBase := by
        rw [henv4, evalSWBreakStmt_preserves_unwritten [] 0 _ env3 w3 rfl, he3_0]
      have he4_35 : env4 35 = env 35 := by
        rw [henv4, evalSWBreakStmt_preserves_unwritten [] 35 _ env3 w3 rfl, he3_35]
      have he4_44 : env4 44 = 0x0000000000000004#64 ∨ env4 44 = 0x0000000000000008#64 := by
        rw [henv4]
        simp only [evalSWBreakStmt, evalScalarBinOp, updateSlot,
          show (43 == 44) = false by decide, show (6 == 44) = false by decide,
          show (6 == 43) = false by decide, show (7 == 43) = false by decide,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, he3_6, he3_7]
        cases BitVec.ult (env3 34) (env3 39)
        · exact Or.inr (by simp)
        · exact Or.inl (by simp)
      apply swBreakSafe_pair_cont (swBreakNoMemAccess_safe readable writable _ env4 w4 rfl)
      intro env5 w5 _ henv5 _
      have he5_0 : env5 0 = arenaBase := by
        rw [henv5, evalSWBreakStmt_preserves_unwritten [] 0 _ env4 w4 rfl, he4_0]
      have he5_45 : (env5 45).toNat ≤ 3084 := by
        have h45eq : env5 45 = env4 35 + env4 44 := by
          rw [henv5]; simp [evalSWBreakStmt, evalScalarBinOp, updateSlot]
        rw [h45eq, he4_35]
        rcases he4_44 with h4 | h8
        · rw [h4, BitVec.toNat_add]
          have h4n : (0x0000000000000004#64 : BitVec 64).toNat = 4 := by decide
          rw [h4n, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [h8, BitVec.toNat_add]
          have h8n : (0x0000000000000008#64 : BitVec 64).toNat = 8 := by decide
          rw [h8n, Nat.mod_eq_of_lt (by omega)]; omega
      apply swBreakSafe_pair_cont
      · exact ⟨rfl, by rw [he5_0]; exact hread (env5 45) he5_45⟩
      intro env6 w6 _ _ _
      exact swBreakNoMemAccess_safe readable writable _ env6 w6 rfl
    · intro env7 w7 _ _ _
      exact swBreakNoMemAccess_safe readable writable _ env7 w7 rfl

private theorem bstBreak_forIter_safe (readable writable : List MemRange)
    (arenaBase : BitVec 64)
    (body : SWBreakStmt)
    (hbodySafe : ∀ (e : SlotEnv) (w : World),
      e 0 = arenaBase → e 6 = 0x0000000000000004#64 →
      e 7 = 0x0000000000000008#64 → e 13 = 0x0000000000000c04#64 →
      SWBreakStmtSafe [] readable writable body e w)
    (hnw0 : swBreakSlotNotWritten 0 body = true)
    (hnw6 : swBreakSlotNotWritten 6 body = true)
    (hnw7 : swBreakSlotNotWritten 7 body = true)
    (hnw13 : swBreakSlotNotWritten 13 body = true) :
    ∀ (k base : Nat) (e : SlotEnv) (w : World),
      e 0 = arenaBase → e 6 = 0x0000000000000004#64 →
      e 7 = 0x0000000000000008#64 → e 13 = 0x0000000000000c04#64 →
      SWBreakForIterSafe [] readable writable 37 body base k e w := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _; trivial
  | succ k ih =>
    intro base e w h0 h6 h7 h13
    refine ⟨hbodySafe e w h0 h6 h7 h13, ?_⟩
    dsimp only
    cases hctrl : (evalSWBreakStmt [] body e w).2.2 with
    | brk => trivial
    | cont =>
      have hp : ∀ s, swBreakSlotNotWritten s body = true → s ≠ 37 →
          updateSlot (evalSWBreakStmt [] body e w).1 37 (BitVec.ofNat 64 base + 1#64) s = e s := by
        intro s hnw hne
        simp only [updateSlot, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact evalSWBreakStmt_preserves_unwritten [] s body e w hnw
      exact ih (base + 1) _ _
        ((hp 0 hnw0 (by omega)).trans h0)
        ((hp 6 hnw6 (by omega)).trans h6)
        ((hp 7 hnw7 (by omega)).trans h7)
        ((hp 13 hnw13 (by omega)).trans h13)

/-- **Universal Memory-Safety Theorem (`bstBreak_safe`):**
For ANY `MemAbiInitState` whose `arenaBase = init.rdi` has 3,088 readable bytes,
`bstBreakProg` is 100% memory-safe and loop-bound-safe regardless of arena memory contents! -/
theorem bstBreak_safe (init : MemAbiInitState) (writable : List MemRange)
    (hread : bstBreakArenaReadable init.readable init.rdi) :
    SWBreakStmtSafe [] init.readable writable bstBreakProg.body
      (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } := by
  unfold bstBreakProg
  dsimp only
  -- Stage 1: Constants block (slots 4..17), pure scalar!
  apply swBreakSafe_pair_cont (swBreakNoMemAccess_safe init.readable writable _ _ _ rfl)
  intro env1 w1 _ henv1 _
  have he1_0 : env1 0 = init.rdi := by rw [henv1]; rfl
  have he1_4 : env1 4 = 0x0000000000000000#64 := by rw [henv1]; rfl
  have he1_6 : env1 6 = 0x0000000000000004#64 := by rw [henv1]; rfl
  have he1_7 : env1 7 = 0x0000000000000008#64 := by rw [henv1]; rfl
  have he1_8 : env1 8 = 0x000000000000000c#64 := by rw [henv1]; rfl
  have he1_11 : env1 11 = 0x0000000000000100#64 := by rw [henv1]; rfl
  have he1_13 : env1 13 = 0x0000000000000c04#64 := by rw [henv1]; rfl
  -- Stage 2: Header loads (offsets 0, 4, 8, 12)
  apply swBreakSafe_pair_cont
  · apply swBreakSafe_pair_cont
    · apply swBreakSafe_pair_cont (swBreakNoMemAccess_safe init.readable writable _ _ _ rfl)
      intro env1a w1a _ henv1a _
      apply swBreakSafe_pair_cont (swBreakNoMemAccess_safe init.readable writable _ _ _ rfl)
      intro env1b w1b _ henv1b _
      have h0b : env1b 0 = init.rdi := by
        rw [henv1b, evalSWBreakStmt_preserves_unwritten [] 0 _ env1a w1a rfl,
            henv1a, evalSWBreakStmt_preserves_unwritten [] 0 _ env1 w1 rfl, he1_0]
      have h4b : env1b 4 = 0x0000000000000000#64 := by
        rw [henv1b, evalSWBreakStmt_preserves_unwritten [] 4 _ env1a w1a rfl,
            henv1a, evalSWBreakStmt_preserves_unwritten [] 4 _ env1 w1 rfl, he1_4]
      exact ⟨rfl, by rw [h0b, h4b]; exact hread 0#64 (by decide)⟩
    · intro env1c w1c _ henv1c _
      have h0c : env1c 0 = init.rdi := by rw [henv1c, evalSWBreakStmt_preserves_unwritten [] 0 _ env1 w1 rfl, he1_0]
      have h6c : env1c 6 = 0x0000000000000004#64 := by rw [henv1c, evalSWBreakStmt_preserves_unwritten [] 6 _ env1 w1 rfl, he1_6]
      have h7c : env1c 7 = 0x0000000000000008#64 := by rw [henv1c, evalSWBreakStmt_preserves_unwritten [] 7 _ env1 w1 rfl, he1_7]
      have h8c : env1c 8 = 0x000000000000000c#64 := by rw [henv1c, evalSWBreakStmt_preserves_unwritten [] 8 _ env1 w1 rfl, he1_8]
      apply swBreakSafe_pair_cont
      · apply swBreakSafe_pair_cont
        · exact ⟨rfl, by rw [h0c, h6c]; exact hread 4#64 (by decide)⟩
        intro env1d w1d _ henv1d _
        have h0d : env1d 0 = init.rdi := by rw [henv1d, evalSWBreakStmt_preserves_unwritten [] 0 _ env1c w1c rfl, h0c]
        have h7d : env1d 7 = 0x0000000000000008#64 := by rw [henv1d, evalSWBreakStmt_preserves_unwritten [] 7 _ env1c w1c rfl, h7c]
        exact ⟨rfl, by rw [h0d, h7d]; exact hread 8#64 (by decide)⟩
      · intro env1e w1e _ henv1e _
        have h0e : env1e 0 = init.rdi := by rw [henv1e, evalSWBreakStmt_preserves_unwritten [] 0 _ env1c w1c rfl, h0c]
        have h8e : env1e 8 = 0x000000000000000c#64 := by rw [henv1e, evalSWBreakStmt_preserves_unwritten [] 8 _ env1c w1c rfl, h8c]
        apply swBreakSafe_pair_cont
        · exact ⟨rfl, by rw [h0e, h8e]; exact hread 12#64 (by decide)⟩
        intro env1f w1f _ _ _
        exact swBreakNoMemAccess_safe init.readable writable _ env1f w1f rfl
  · -- Stage 3: Header comparisons + `ifNz 31` + `ifNz 28` + loop!
    intro env2 w2 _ henv2 _
    have he2_0 : env2 0 = init.rdi := by rw [henv2, evalSWBreakStmt_preserves_unwritten [] 0 _ env1 w1 rfl, he1_0]
    have he2_6 : env2 6 = 0x0000000000000004#64 := by rw [henv2, evalSWBreakStmt_preserves_unwritten [] 6 _ env1 w1 rfl, he1_6]
    have he2_7 : env2 7 = 0x0000000000000008#64 := by rw [henv2, evalSWBreakStmt_preserves_unwritten [] 7 _ env1 w1 rfl, he1_7]
    have he2_11 : env2 11 = 0x0000000000000100#64 := by rw [henv2, evalSWBreakStmt_preserves_unwritten [] 11 _ env1 w1 rfl, he1_11]
    have he2_13 : env2 13 = 0x0000000000000c04#64 := by rw [henv2, evalSWBreakStmt_preserves_unwritten [] 13 _ env1 w1 rfl, he1_13]
    apply swBreakSafe_pair_cont (swBreakNoMemAccess_safe init.readable writable _ env2 w2 rfl)
    intro env3 w3 _ henv3 _
    have he3_0 : env3 0 = init.rdi := by rw [henv3, evalSWBreakStmt_preserves_unwritten [] 0 _ env2 w2 rfl, he2_0]
    have he3_6 : env3 6 = 0x0000000000000004#64 := by rw [henv3, evalSWBreakStmt_preserves_unwritten [] 6 _ env2 w2 rfl, he2_6]
    have he3_7 : env3 7 = 0x0000000000000008#64 := by rw [henv3, evalSWBreakStmt_preserves_unwritten [] 7 _ env2 w2 rfl, he2_7]
    have he3_13 : env3 13 = 0x0000000000000c04#64 := by rw [henv3, evalSWBreakStmt_preserves_unwritten [] 13 _ env2 w2 rfl, he2_13]
    have he3_21 : env3 21 = env2 21 := by rw [henv3, evalSWBreakStmt_preserves_unwritten [] 21 _ env2 w2 rfl]
    have he3_28 : env3 28 = (if BitVec.ule (env2 21) 0x0000000000000100#64 then 1#64 else 0#64) := by
      rw [henv3]; simp [evalSWBreakStmt, evalScalarBinOp, updateSlot, he2_11]
    apply swBreakSafe_pair_cont (swBreakNoMemAccess_safe init.readable writable _ env3 w3 rfl)
    intro env4 w4 _ henv4 _
    apply swBreakSafe_pair_cont (swBreakNoMemAccess_safe init.readable writable _ env4 w4 rfl)
    intro env5 w5 _ henv5 _
    have he5_0 : env5 0 = init.rdi := by
      rw [henv5, evalSWBreakStmt_preserves_unwritten [] 0 _ env4 w4 rfl,
          henv4, evalSWBreakStmt_preserves_unwritten [] 0 _ env3 w3 rfl, he3_0]
    have he5_6 : env5 6 = 0x0000000000000004#64 := by
      rw [henv5, evalSWBreakStmt_preserves_unwritten [] 6 _ env4 w4 rfl,
          henv4, evalSWBreakStmt_preserves_unwritten [] 6 _ env3 w3 rfl, he3_6]
    have he5_7 : env5 7 = 0x0000000000000008#64 := by
      rw [henv5, evalSWBreakStmt_preserves_unwritten [] 7 _ env4 w4 rfl,
          henv4, evalSWBreakStmt_preserves_unwritten [] 7 _ env3 w3 rfl, he3_7]
    have he5_13 : env5 13 = 0x0000000000000c04#64 := by
      rw [henv5, evalSWBreakStmt_preserves_unwritten [] 13 _ env4 w4 rfl,
          henv4, evalSWBreakStmt_preserves_unwritten [] 13 _ env3 w3 rfl, he3_13]
    have he5_21 : env5 21 = env2 21 := by
      rw [henv5, evalSWBreakStmt_preserves_unwritten [] 21 _ env4 w4 rfl,
          henv4, evalSWBreakStmt_preserves_unwritten [] 21 _ env3 w3 rfl, he3_21]
    have he5_28 : env5 28 = (if BitVec.ule (env2 21) 0x0000000000000100#64 then 1#64 else 0#64) := by
      rw [henv5, evalSWBreakStmt_preserves_unwritten [] 28 _ env4 w4 rfl,
          henv4, evalSWBreakStmt_preserves_unwritten [] 28 _ env3 w3 rfl, he3_28]
    apply swBreakSafe_ifNz
    · intro _
      apply swBreakSafe_ifNz
      · intro h28
        rw [he5_28] at h28
        have hcntLt : (env2 21).toNat < 2 ^ 62 := by
          cases hule : BitVec.ule (env2 21) 0x0000000000000100#64 with
          | false => simp [hule] at h28
          | true =>
            unfold BitVec.ule at hule
            have hle : (env2 21).toNat ≤ (0x0000000000000100#64 : BitVec 64).toNat := of_decide_eq_true hule
            have h256 : (0x0000000000000100#64 : BitVec 64).toNat = 256 := by decide
            omega
        apply swBreakSafe_pair_cont (swBreakNoMemAccess_safe init.readable writable _ env5 w5 rfl)
        intro env6 w6 _ henv6 _
        apply swBreakSafe_pair_cont (swBreakNoMemAccess_safe init.readable writable _ env6 w6 rfl)
        intro env7 w7 _ henv7 _
        have he7_0 : env7 0 = init.rdi := by
          rw [henv7, evalSWBreakStmt_preserves_unwritten [] 0 _ env6 w6 rfl,
              henv6, evalSWBreakStmt_preserves_unwritten [] 0 _ env5 w5 rfl, he5_0]
        have he7_6 : env7 6 = 0x0000000000000004#64 := by
          rw [henv7, evalSWBreakStmt_preserves_unwritten [] 6 _ env6 w6 rfl,
              henv6, evalSWBreakStmt_preserves_unwritten [] 6 _ env5 w5 rfl, he5_6]
        have he7_7 : env7 7 = 0x0000000000000008#64 := by
          rw [henv7, evalSWBreakStmt_preserves_unwritten [] 7 _ env6 w6 rfl,
              henv6, evalSWBreakStmt_preserves_unwritten [] 7 _ env5 w5 rfl, he5_7]
        have he7_13 : env7 13 = 0x0000000000000c04#64 := by
          rw [henv7, evalSWBreakStmt_preserves_unwritten [] 13 _ env6 w6 rfl,
              henv6, evalSWBreakStmt_preserves_unwritten [] 13 _ env5 w5 rfl, he5_13]
        have he7_21 : env7 21 = env2 21 := by
          rw [henv7, evalSWBreakStmt_preserves_unwritten [] 21 _ env6 w6 rfl,
              henv6, evalSWBreakStmt_preserves_unwritten [] 21 _ env5 w5 rfl, he5_21]
        apply swBreakSafe_pair_cont
        · refine ⟨by rw [he7_21]; exact hcntLt, ?_⟩
          exact bstBreak_forIter_safe init.readable writable init.rdi _
            (bstBreak_loopBody_safe init.readable writable init.rdi hread)
            rfl rfl rfl rfl _ 0 _ _
            (by simp [updateSlot, he7_0])
            (by simp [updateSlot, he7_6])
            (by simp [updateSlot, he7_7])
            (by simp [updateSlot, he7_13])
        · intro env8 w8 _ _ _
          exact swBreakNoMemAccess_safe init.readable writable _ env8 w8 rfl
      · intro _; trivial
    · intro _; trivial

/-- **End-to-End Machine-Byte Refinement Theorem for 703-Byte RelPtr BST Lookup (`bstBreak_regalloc_pcc_sound`):**
For ANY `MemAbiInitState` with a 3,088-byte readable arena disjoint from a `≥ 112`-byte stack,
ANY `writable`, ANY arbitrary `stackMem0`, and ANY `havoc`, executing the EXACT 703-byte
x86-64 binary `bstBreakImageChunks.flatten` compiled by `noble-lower --canonical-linked-pcc`
terminates with `BreakLinkedPost` (exact `evalSWBreakProg` return value in `rax`, untouched memory,
callee-saved registers preserved, `peakStack ≤ 112`)! -/
theorem bstBreak_regalloc_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem) (havoc : RAHavoc)
    (hstk : 112 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hread : bstBreakArenaReadable init.readable init.rdi) :
    ∃ (n : Nat) (post : RALinkedState),
      ExecRALinked bstBreakImageChunks.flatten [] init.readable writable havoc n
        (mkInitialRAState init stackLimit stackMem0) post ∧
      BreakLinkedPost bstBreakProg bstBreakPlan init writable stackLimit post :=
  validateRABreakLinked_sound bstBreakProg bstBreakPlan bstBreakImageChunks
    bstBreak_validated init writable stackLimit stackMem0 havoc
    ⟨by rw [bstBreak_static_stack]; exact hstk, hdisj, bstBreak_safe init writable hread⟩

/-- Concrete 1-node valid 12-byte relptr BST arena in memory (header magic `0x4E52454C`,
`count = 1`, `cap = 256`, `reserved = 0`, node 0 key `42`, left `0`, right `0`). -/
def bstWitnessArenaBase : BitVec 64 := 0x0000000010000000#64

def bstWitnessMem0 : Mem :=
  let m0 : Mem := fun _ => (0 : UInt8)
  let m1 := writeU32 m0 (bstWitnessArenaBase + 0#64) 0x4E52454C#32
  let m2 := writeU32 m1 (bstWitnessArenaBase + 4#64) 1#32
  let m3 := writeU32 m2 (bstWitnessArenaBase + 8#64) 256#32
  let m4 := writeU32 m3 (bstWitnessArenaBase + 12#64) 0#32
  writeU32 m4 (bstWitnessArenaBase + 16#64) 42#32

def bstWitnessInit : MemAbiInitState where
  rdi := bstWitnessArenaBase
  rsi := 0#64
  rdx := 0#64
  rcx := 42#64
  rax0 := 0#64
  r8_0 := 0#64
  r9_0 := 0#64
  r10_0 := 0#64
  r11_0 := 0#64
  zf0 := false
  sf0 := false
  of0 := false
  cf0 := false
  rsp0 := 0x0000000020001000#64
  retAddr := 0x0000000000401234#64
  rbx0 := 0x1111111111111111#64
  rbp0 := 0x2222222222222222#64
  r12_0 := 0x3333333333333333#64
  r13_0 := 0x4444444444444444#64
  r14_0 := 0x5555555555555555#64
  r15_0 := 0x6666666666666666#64
  mem0 := bstWitnessMem0
  readable := [(bstWitnessArenaBase, 3088#64)]

/-- **Non-Vacuity Witness (`bstBreak_regalloc_pcc_nonvacuous`):**
Instantiates `bstBreak_regalloc_pcc_sound` on `bstWitnessInit` (1-node relptr BST with key `42`)
and proves `post.regs .rax = 0#64` (found at node index 0 via `break_if`!) with `post.peakStack ≤ 112`! -/
theorem bstBreak_regalloc_pcc_nonvacuous (stackMem0 : Mem) (havoc : RAHavoc) :
    ∃ (n : Nat) (post : RALinkedState),
      ExecRALinked bstBreakImageChunks.flatten [] bstWitnessInit.readable [] havoc n
        (mkInitialRAState bstWitnessInit 256 stackMem0) post ∧
      BreakLinkedPost bstBreakProg bstBreakPlan bstWitnessInit [] 256 post ∧
      post.regs .rax = 0#64 := by
  have hdisj : StackMemDisjoint bstWitnessInit.rsp0 256 bstWitnessInit.readable [] := by
    refine ⟨by decide, by decide, by decide, ?_, fun _ h => by cases h⟩
    intro r hr
    simp only [bstWitnessInit, List.mem_singleton] at hr
    subst hr
    exact ⟨by decide, by decide⟩
  have hread : bstBreakArenaReadable bstWitnessInit.readable bstWitnessInit.rdi := by
    intro off hoff
    simp only [inAnyRangeSpanB, inRangeSpanB, bstWitnessInit, Bool.or_false,
      Bool.and_eq_true, BitVec.ule, decide_eq_true_eq]
    have hsub : (bstWitnessArenaBase + off) - bstWitnessArenaBase = off := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [hsub]
    have h3088 : (3088#64 : BitVec 64).toNat = 3088 := by decide
    have h4 : (4#64 : BitVec 64).toNat = 4 := by decide
    have h3084 : (3088#64 - 4#64 : BitVec 64).toNat = 3084 := by decide
    exact ⟨by omega, by omega⟩
  obtain ⟨n, post, hex, hpost⟩ :=
    bstBreak_regalloc_pcc_sound bstWitnessInit [] 256 stackMem0 havoc (by decide) hdisj hread
  have hspec0 : (evalSWBreakProg bstBreakProg [] bstWitnessInit.rdi bstWitnessInit.rsi
      bstWitnessInit.rdx bstWitnessInit.rcx bstWitnessInit.mem0).1 = 0#64 := rfl
  exact ⟨n, post, hex, hpost, hpost.2.2.2.1.trans hspec0⟩

/-! ### Fail-Closed Negative Controls -/

/-- Tamper 1 bit in chunk 11 byte 31 (`0x85` -> `0x84`, corrupting the `jnz` opcode of the
first `break_if` into `je`): `validateRABreakLinked` MUST reject it! -/
def bstBreakTamperedChunks : List (List UInt8) :=
  bstBreakImageChunks.mapIdx fun i chunk =>
    if i == 11 then
      chunk.mapIdx fun j b => if j == 31 then b ^^^ 0x01 else b
    else chunk

theorem neg_bstBreak_1bit_code_tamper_rejected :
    validateRABreakLinked bstBreakProg bstBreakPlan bstBreakTamperedChunks = false := rfl

/-- Fail-closed negative control: a `.breakIf` outside any enclosing `.forLoop` MUST be
rejected by `validateRABreakLinkedStmt` (`breakCtx = none`)! -/
theorem neg_breakIf_outside_loop_rejected :
    validateRABreakLinkedStmt bstBreakPlan none (.breakIf 0) [] bstBreakImageChunks 0 [0] = .err := rfl

end NobleBoundedBreakSem
