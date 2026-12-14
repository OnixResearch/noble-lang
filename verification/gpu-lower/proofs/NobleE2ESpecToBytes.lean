import NobleMemFillComplete
import NobleRegMyersComplete
import NobleSupMyersComplete
import NobleRegionBridge
import NobleModelMigrations
import X86_64InclusiveAccounting
import NobleLeakageContract
import NobleNssaVcGen

/-!
# Unbroken Connected End-to-End Spec-to-Shipped-Bytes Proof Chain (`NobleE2ESpecToBytes`)

Pure Lean 4.35 formal proof (`0 sorryAx`, `0` native `bv_decide`/`native_decide` axioms —
strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`, strict 8 MiB `nanoda_bin` +
`con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`).
Introduces ZERO new `structure` or `inductive` types (0 duplicate type names across all
core Lean files).

Connects three unbroken end-to-end formal chains from frozen mathematical specifications
all the way down to exact admitted x86-64 machine bytes:

1. **`e2e_mem_fill_spec_to_admitted_x86_bytes` (+ `e2e_mem_fill_nonvacuous` + `e2e_mem_fill_byte_tamper_refuted`):**
   Connects frozen `NoblePilot.MemFill.memFillSpec` ↔ `@inv`/`@post` annotated NSSA VC
   generation (`NobleNssaVcGen.memFillAnnProg`, `mem_fill_vcs_hold`) ↔ `NoblePilot.MemFill.source`
   (= `memFillSWProg`) ↔ `NobleNativeRefine.validateBound` (`FinalMem`, strict `ImageBound`,
   exact computable native-instruction bound `30 * (len + 3) + 6`) ↔
   `NobleRegionBridge.bridge_transfer` ↔ **`X86_64FlagSafety.RegAllocLinked.ExecRALinkedStrictFlags`**
   (exact 47-byte regalloc image) AND **`X86_64FlagSafety.CallLinkAndStoreWorld.ExecStoreWorldStrictFlags`**
   (validated `StoreWorld` machine bytes), over arbitrary `stackMem0 : Mem`.

2. **`e2e_myers_dual_build_spec_to_admitted_bytes` (+ `e2e_myers_nonvacuous` + `e2e_myers_byte_tamper_refuted`):**
   Connects ONE frozen mathematical unit-cost Levenshtein spec (`NobleByteLev.D` /
   `NobleByteLev.Optimal` in `NobleByteEdit.lean`) → ONE shared Myers NSSA source
   (`NobleByteLev.Myers.Sup.same_source`), ONE shared source proof (`Reg.source_spec`), and
   ONE shared source bound (`Reg.myersSourceBound`) → BOTH independently validated native
   x86-64 builds (`Regalloc Myers 2,195 B` and `Superopt Myers 1,917 B`) with strict
   `ImageBound`, exact computable native-instruction bounds, ABI restoration, read-only
   preservation, and cross-build exact return-value equality.

3. **`e2e_linked_caller_inclusive_ct_spec_to_bytes` (+ `e2e_linked_nonvacuous`):**
   Connects:
   - Linked `CallLink` / `StoreWorldLinked` caller + byte-checked bridged `NobleRegionMachine`
     callee (`NobleModelMigrations.clPlacedCallee` / `clLinkedImage`) across
     `ExecCallLinkStrictFlags`, `ExecCallLink`, `ExecLinkedBinary`, `ExecLinkedBinaryResource`
     (exact inclusive native-instruction total `7 + 4 = 11`), `ExecStoreWorldLinkedStrictFlags`,
     `ExecStoreWorldLinked`, and fail-closed byte-tamper rejection
     (`neg_cl_bridged_callee_byte_tamper_rejected`); AND
   - 2-level nested `outerCksum -> midCksum -> rfc1071_cksum_u8` caller across
     `X86_64InclusiveAccounting.ExecRALinkedInclusive` (exact inclusive native-instruction
     bound `11 + 1 + (11 + 1 + rfc1071LinearFuel len)` + strict undercount refutation) AND
     `NobleLeakageContract.composed_leakage_sound` constant-time non-interference
     (`n1 = n2 = 12 ∧ tr1 = tr2 ∧ obs.observeTrace tr1 = obs.observeTrace tr2`) under a full
     named `ObserverModel` with fail-closed `callSiteCompatible = true`.
-/

set_option autoImplicit false

namespace NobleE2ESpecToBytes

open NobleMemSem (Mem MemRange memFramePreserved inAnyRangeSpanB inRange inRangeB inRangeSpanB
  readU64)
open X86_64MemSem (MemAbiInitState MemAbiPostState)
open X86_64RegAllocSem (Gpr RegFile X86Flags readMem64Le writeMem64Le applyRel32)
open X86_64CallLinkSem (CallLinkState CallerSavedHavoc LinkEntry LinkedCallee
  StackMemDisjoint ExecCallLink ExecLinkedBinary ExecLinkedBinaryResource
  initCallLinkState mkLinkEnv mkLinkEnv_getElem hasBytesAt
  prologueBytes epilogueBytes loadSlotBytes storeSlotBytes binOpCoreBytes u64le i32le
  SlotEnv updateSlot initSlotEnv evalScalarBinOp)
open X86_64StoreWorldSem (StoreWorldProg StoreWorldStmt World SWProgSafe SWStmtSafe
  SWForIterSafe SWEntryPreSat evalStoreWorldProg evalStoreWorldStmt evalSWForIter
  validateStoreWorldProg validateStoreWorldProg_sound storeCoreBytes
  ExecStoreWorld ExecStoreWorldLinked StepStoreWorldNonCall StepStoreWorldLinked
  swStaticStackBound swStepBound writeStoreWidth)
open X86_64RegAllocLinkedSem (LinkedX86Inst RALinkedState RALinkedCallee RAHavoc
  ExecRALinked LinkedPost mkInitialRAState encodeLinkedInst decodeLinkedAt
  decodeLinkedAt_of_hasBytesAt unifiedToHeapMem)
open X86_64FlagSafety.RegAllocLinked (StrictRALinkedState ExecRALinkedStrictFlags)
open X86_64FlagSafety.CallLinkAndStoreWorld (StrictCallLinkState ExecCallLinkStrictFlags
  ExecStoreWorldStrictFlags ExecStoreWorldLinkedStrictFlags
  StepStoreWorldNonCallStrictFlags StepStoreWorldLinkedStrictFlags
  validateStoreWorldProg_strict_flags_equiv)
open NobleNative (Layout Call Cpu Buf Region valid entry execRegionInsns runMachine
  ImageBound imageBytes fragBound insnBound layoutConstants callerVisibleMem locate w)
open NobleNative.Refine (SMem validateBound memOf memOf_callMem CallMem sourceMeasure)
open NobleRegionBridge (BridgeProgramClass regionsReadable regionsWritable mkBridgeEntryState
  locate_to_inAnyRangeSpanB_writable)
open NobleModelMigrations (clCalleeBytes clCalleeBytesTampered clLinkedImage clPlacedCallee
  clCalleeContract clCallerBytes clWitnessInit clWitnessWritable
  CalleeTableCorresp bridge_calllink_inst execClBridgedCallee peakStackClBridgedCallee
  neg_cl_bridged_callee_byte_tamper_rejected)
open X86_64InclusiveAccounting (InclusiveCallee ExecutedCallSite ExecRALinkedInclusive
  wrapperNonCallInsns outerCksumProg outerCksumPlan outerCksumPre outerCksumCallees
  outerCksumImageChunks midCksumRACallee midCksum_satisfies_interface
  nested_caller_inclusive_bound neg_nested_caller_outer_steps_undercounts)
open NobleWholeProtocolCryptoByteProof (CtTaint CtTaintAgree CtInv CtSite CtSpillPrivate
  CtCallSpillPrivate StepRALinkedCtLogged ExecRALinkedCtLogged checkCtCfg decodeLinkedProgAt
  encodeLinkedProg)
open NobleLeakageContract (SecrecyLabel ObserverModel DeclassificationPolicy
  CalleeLeakageContract CallerArgSecrecy ComposedLeakageEnv CalleeLeakageContractHolds
  fullCtObserverName mkFullCtObserver callSiteCompatible callerArgSecrecyFromTaint
  composed_leakage_sound)
open NobleNssaVcGen (AllVCs vcGen memFillAnnProg memFillPre memFillPost mem_fill_vcs_hold
  mem_fill_vcgen_spec_verified roOutCall_parts roOutCall_locate_ro roOutCall_locate_out
  store_u8_byte_at store_u8_byte_other add_w_ne_of_ne)

/-! ============================================================================
    SECTION 1: Unbroken End-to-End `mem_fill` Spec -> NSSA `vcGen` ->
               Translation Validation -> `ExecRALinkedStrictFlags` &
               `ExecStoreWorldStrictFlags`
    ============================================================================ -/

/-- Exact `X86_64StoreWorldSem.StoreWorldProg` realization of `NoblePilot.MemFill.source`
(`numSlots = 7`, `frameBytes = 64`, `retSlot = 2`). -/
def memFillSWProg : StoreWorldProg where
  numSlots   := 7
  frameBytes := 64
  retSlot    := 2
  body       :=
    .pair (.setConst 4 0xff#64)
      (.pair (.binOp .band 5 3 4)
        (.forLoop 2 6 (.store .ram .u8 1 6 5)))

/-- Embedding `memFillSWProg.body` into `SWBreakStmt` is definitionally `NoblePilot.MemFill.source.body`. -/
theorem memFillSWProg_body_eq_source :
    NobleBoundedBreakSem.ofStoreWorldStmt memFillSWProg.body = NoblePilot.MemFill.source.body := rfl

/-- Exact semantic agreement between `memFillSWProg` (`StoreWorld`) and `NoblePilot.MemFill.source`
(`SWBreak` / `memFillAnnProg.erase`). -/
theorem memFillSWProg_eval_eq_source (a0 a1 a2 a3 : BitVec 64) (mem0 : Mem) :
    evalStoreWorldProg memFillSWProg [] a0 a1 a2 a3 mem0 =
    NobleBoundedBreakSem.evalSWBreakProg NoblePilot.MemFill.source [] a0 a1 a2 a3 mem0 := by
  unfold evalStoreWorldProg NobleBoundedBreakSem.evalSWBreakProg
  rw [← memFillSWProg_body_eq_source]
  rw [NobleBoundedBreakSem.evalSWBreakStmt_ofStoreWorldStmt [] memFillSWProg.body
    (initSlotEnv a0 a1 a2 a3) { mem := mem0 }]
  rfl

/-- Exact chunked x86-64 machine bytes for the `StoreWorld` build of `mem_fill`
(every chunk ≤ 50 bytes, strict 8 MiB `nanoda_bin` safe). -/
def memFillSWChunks : List (List UInt8) :=
  [ prologueBytes 64,
    [0x48, 0xb8] ++ u64le 0xff#64 ++ storeSlotBytes .rax 4,
    loadSlotBytes .rax 3 ++ loadSlotBytes .rcx 4 ++ binOpCoreBytes .band ++ storeSlotBytes .rax 5,
    [0x31, 0xc0] ++ storeSlotBytes .rax 6 ++ loadSlotBytes .rax 6 ++ loadSlotBytes .rcx 2 ++
      [0x48, 0x39, 0xc8, 0x0f, 0x83] ++ i32le (27 + 24 : Nat),
    loadSlotBytes .rdi 1 ++ loadSlotBytes .rcx 6 ++ loadSlotBytes .rax 5 ++ storeCoreBytes .u8,
    loadSlotBytes .rax 6 ++ [0x48, 0xff, 0xc0] ++ storeSlotBytes .rax 6 ++ [0xe9] ++
      i32le (-((27 + 49 : Nat) : Int)),
    epilogueBytes 2 64 ]

/-- Reflective kernel validation of the `StoreWorld` `mem_fill` machine bytes. -/
theorem memFillSW_validated :
    validateStoreWorldProg memFillSWProg [] memFillSWChunks = true := by
  decide +kernel

/-- Exact static stack bound for `memFillSWProg` (`8` B saved `rbx` + `64` B frame = `72` B). -/
theorem memFillSW_static_stack :
    swStaticStackBound memFillSWProg [] = 72 := rfl

private theorem memFillSW_iter_safe
    {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid NoblePilot.MemFill.layout (NoblePilot.MemFill.memFillCall regs stk ro out0) = true)
    (hlen : (regs .rdx).toNat ≤ out0.size) :
    let a := NoblePilot.MemFill.memFillCall regs stk ro out0
    let body := StoreWorldStmt.store .ram .u8 1 6 5
    let stepEval := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1) := evalStoreWorldStmt [] body e w0
      (updateSlot e1 6 (i + 1#64), w1)
    let stepSafe := fun (_ : BitVec 64) (e : SlotEnv) (w0 : World) =>
      SWStmtSafe [] (regionsReadable a.regions) (regionsWritable a.regions) body e w0
    ∀ (k base : Nat) (e : SlotEnv) (mw : World),
      base + k ≤ (regs .rdx).toNat →
      e 1 = regs .rsi →
      e 6 = w base →
      SWForIterSafe stepEval stepSafe base k e mw := by
  intro a body stepEval stepSafe k
  induction k with
  | zero => intro _ _ _ _ _ _; trivial
  | succ k ih =>
    intro base e mw hbk he1 he6
    have hfit := NobleRegionBridge.valid_region_bounds hv
    have hloc := roOutCall_locate_out hv (i := base) (by omega)
    have hauth : inAnyRangeSpanB (regs .rsi + w base) 1 (regionsWritable a.regions) = true :=
      locate_to_inAnyRangeSpanB_writable a.regions 0 (regs .rsi + w base) 1 (ro.size + base)
        hfit (by decide) hloc
    refine ⟨?_, ?_⟩
    · simp only [stepSafe, body, SWStmtSafe, X86_64StoreWorldSem.StoreWidth.byteWidth, he1, he6]
      exact ⟨trivial, hauth⟩
    · apply ih (base + 1) _ _ (by omega)
      · simp [updateSlot, he1]
      · simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, w]
        have hlt : base < 2 ^ 64 := by
          have := (regs .rdx).isLt; omega
        rw [Nat.mod_eq_of_lt hlt]

private theorem memFillSW_defInit :
    X86_64StoreWorldSem.checkSWProgDefInit memFillSWProg = true := by
  decide

private theorem memFillSW_safe_of_valid
    {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf} {mem0 : Mem}
    (hv : valid NoblePilot.MemFill.layout (NoblePilot.MemFill.memFillCall regs stk ro out0) = true)
    (hlen : (regs .rdx).toNat ≤ out0.size)
    (hlen62 : (regs .rdx).toNat < 2 ^ 62) :
    let a := NoblePilot.MemFill.memFillCall regs stk ro out0
    SWProgSafe memFillSWProg [] (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) mem0
      (regionsReadable a.regions) (regionsWritable a.regions) := by
  intro a
  refine ⟨memFillSW_defInit, ?_⟩
  simp only [memFillSWProg, SWStmtSafe, evalStoreWorldStmt]
  refine ⟨trivial, trivial, ?_, ?_⟩
  · simp [initSlotEnv, updateSlot, hlen62]
  · simp only [initSlotEnv, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    simpa only [SWStmtSafe, evalStoreWorldStmt, initSlotEnv, updateSlot,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] using
      memFillSW_iter_safe hv hlen (regs .rdx).toNat 0
        (updateSlot
          (updateSlot (updateSlot (initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx)) 4 0xff#64)
            5 (evalScalarBinOp .band (regs .rcx) 0xff#64))
          6 0#64)
        { mem := mem0 } (by omega)
        (by simp [initSlotEnv, updateSlot])
        (by simp [updateSlot, w])

private theorem memFillSW_iter_spec
    {regs : RegFile} {outBase : BitVec 64} {outSize : Nat}
    (hfit : outBase.toNat + outSize ≤ 2 ^ 64)
    (hlen : (regs .rdx).toNat ≤ outSize) :
    let body := StoreWorldStmt.store .ram .u8 1 6 5
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1) := evalStoreWorldStmt [] body e w0
      (updateSlot e1 6 (i + 1#64), w1)
    let fillWord : BitVec 64 := regs .rcx &&& 0xff#64
    let fillByte : UInt8 := fillWord.toNat.toUInt8
    ∀ (k base : Nat) (e : SlotEnv) (mw : World),
      base + k ≤ (regs .rdx).toNat →
      e 1 = outBase →
      e 2 = regs .rdx →
      e 5 = fillWord →
      e 6 = w base →
      let res := evalSWForIter stepFn base k e mw
      res.1 2 = regs .rdx ∧
      (∀ i, base ≤ i → i < base + k → res.2.mem (outBase + w i) = fillByte) ∧
      (∀ p, (∀ i, base ≤ i → i < base + k → p ≠ outBase + w i) → res.2.mem p = mw.mem p) := by
  intro body stepFn fillWord fillByte k
  induction k with
  | zero =>
    intro base e mw _ _ he2 _ _
    exact ⟨he2, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    intro base e mw hbk he1 he2 he5 he6
    let mw1 : World := { mem := writeStoreWidth mw.mem (outBase + w base) .u8 fillWord }
    let e1 : SlotEnv := updateSlot e 6 (BitVec.ofNat 64 base + 1#64)
    have hstepEq : stepFn (BitVec.ofNat 64 base) e mw = (e1, mw1) := by
      simp [stepFn, body, evalStoreWorldStmt, he1, he5, he6, e1, mw1]
    have he1_6 : e1 6 = w (base + 1) := by
      simp only [e1, updateSlot, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, w]
      have hlt : base < 2 ^ 64 := by have := (regs .rdx).isLt; omega
      rw [Nat.mod_eq_of_lt hlt]
    have hih := ih (base + 1) e1 mw1 (by omega)
      (by simp [e1, updateSlot, he1])
      (by simp [e1, updateSlot, he2])
      (by simp [e1, updateSlot, he5])
      he1_6
    have hunfold : evalSWForIter stepFn base (k + 1) e mw = evalSWForIter stepFn (base + 1) k e1 mw1 := by
      simp only [evalSWForIter, hstepEq]
    dsimp only
    rw [hunfold]
    refine ⟨hih.1, ?_, ?_⟩
    · intro i hlo hhi
      by_cases hib : i = base
      · subst hib
        rw [hih.2.2 (outBase + w i) (fun j hjlo hjhi =>
          add_w_ne_of_ne hfit (by omega) (by omega) (by omega))]
        exact store_u8_byte_at mw.mem (outBase + w i) fillWord
      · exact hih.2.1 i (by omega) (by omega)
    · intro p hp
      rw [hih.2.2 p (fun j hjlo hjhi => hp j (by omega) (by omega))]
      exact store_u8_byte_other mw.mem (outBase + w base) fillWord p
        (hp base (Nat.le_refl base) (by omega))

private theorem memFillSW_eval_spec
    {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf} {mem0 : Mem}
    (hv : valid NoblePilot.MemFill.layout (NoblePilot.MemFill.memFillCall regs stk ro out0) = true)
    (hlen : (regs .rdx).toNat ≤ out0.size) :
    let a := NoblePilot.MemFill.memFillCall regs stk ro out0
    let len := (regs .rdx).toNat
    let fillByte : UInt8 := (regs .rcx &&& 0xff#64).toNat.toUInt8
    let spec := evalStoreWorldProg memFillSWProg [] (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) mem0
    spec.1 = regs .rdx ∧
    (∀ i, i < len → spec.2 (regs .rsi + w i) = fillByte) ∧
    (∀ i, len ≤ i → i < out0.size → spec.2 (regs .rsi + w i) = mem0 (regs .rsi + w i)) ∧
    (∀ i, i < ro.size → spec.2 (regs .rdi + w i) = mem0 (regs .rdi + w i)) ∧
    memFramePreserved mem0 spec.2 (regionsWritable a.regions) := by
  intro a len fillByte spec
  obtain ⟨hroFit, houtFit, hroOutDisj⟩ := roOutCall_parts hv
  have hiter := memFillSW_iter_spec houtFit hlen len 0
    (updateSlot (updateSlot (updateSlot (initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx)) 4 0xff#64)
      5 (evalScalarBinOp .band (regs .rcx) 0xff#64)) 6 0#64)
    { mem := mem0 } (by omega)
    (by simp [initSlotEnv, updateSlot])
    (by simp [initSlotEnv, updateSlot])
    (by simp [updateSlot, evalScalarBinOp])
    (by simp [updateSlot, w])
  have hspecEq : spec =
      ((evalSWForIter (fun i e w0 =>
          let (e1, w1) := evalStoreWorldStmt [] (.store .ram .u8 1 6 5) e w0
          (updateSlot e1 6 (i + 1#64), w1))
        0 len
        (updateSlot (updateSlot (updateSlot (initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx)) 4 0xff#64)
          5 (evalScalarBinOp .band (regs .rcx) 0xff#64)) 6 0#64)
        { mem := mem0 }).1 2,
       (evalSWForIter (fun i e w0 =>
          let (e1, w1) := evalStoreWorldStmt [] (.store .ram .u8 1 6 5) e w0
          (updateSlot e1 6 (i + 1#64), w1))
        0 len
        (updateSlot (updateSlot (updateSlot (initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx)) 4 0xff#64)
          5 (evalScalarBinOp .band (regs .rcx) 0xff#64)) 6 0#64)
        { mem := mem0 }).2.mem) := by
    simp [spec, evalStoreWorldProg, memFillSWProg, evalStoreWorldStmt, initSlotEnv, updateSlot, len]
  rw [hspecEq]
  refine ⟨hiter.1, fun i hi => hiter.2.1 i (Nat.zero_le i) (by omega), ?_, ?_, ?_⟩
  · intro i hge hi
    exact hiter.2.2 (regs .rsi + w i) (fun j _ hj =>
      add_w_ne_of_ne houtFit hi (by omega) (by omega))
  · intro i hi
    apply hiter.2.2 (regs .rdi + w i)
    intro j _ hj heq
    have hnat := congrArg BitVec.toNat heq
    rw [NobleNative.Refine.toNat_add_w (by omega), NobleNative.Refine.toNat_add_w (by omega)] at hnat
    omega
  · intro p hnotW
    apply hiter.2.2 p
    intro j _ hj heq
    apply hnotW (NobleRegionBridge.regionToMemRange ⟨regs .rsi, out0.size, true⟩)
    · simp [a, NoblePilot.MemFill.memFillCall, regionsWritable]
    · have hfit := NobleRegionBridge.valid_region_bounds hv
      have hloc := roOutCall_locate_out hv (i := j) (by omega)
      have hspan := locate_to_inAnyRangeSpanB_writable a.regions 0 (regs .rsi + w j) 1 (ro.size + j)
        hfit (by decide) hloc
      rw [heq]
      simp only [a, NoblePilot.MemFill.memFillCall, regionsWritable, List.filter_cons, List.filter_nil,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, inAnyRangeSpanB,
        Bool.or_false] at hspan
      simp only [inRangeSpanB, inRange, inRangeB, Bool.and_eq_true, BitVec.ule, BitVec.ult,
        decide_eq_true_eq] at hspan ⊢
      have hszLt : out0.size < 2 ^ 64 :=
        (hfit ⟨regs .rsi, out0.size, true⟩ (by simp [NoblePilot.MemFill.memFillCall])).2
      have h2 : (BitVec.ofNat 64 out0.size).toNat = out0.size := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hszLt]
      have h1 : (BitVec.ofNat 64 out0.size - 1#64).toNat = out0.size - 1 := by
        rw [BitVec.toNat_sub, h2]
        have : 1 ≤ out0.size := by omega
        simp; omega
      simp only [NobleRegionBridge.regionToMemRange] at hspan ⊢
      rw [h1] at hspan
      rw [h2]
      omega

/-- Build the `MemAbiInitState` corresponding to a `NobleRegionMachine.Call` with initial
caller-visible memory `mem0`. -/
def memFillCallToAbiInit (a : Call) (mem0 : Mem) : MemAbiInitState where
  rdi      := a.regs .rdi
  rsi      := a.regs .rsi
  rdx      := a.regs .rdx
  rcx      := a.regs .rcx
  rax0     := a.regs .rax
  rbx0     := a.regs .rbx
  rbp0     := a.regs .rbp
  r8_0     := a.regs .r8
  r9_0     := a.regs .r9
  r10_0    := a.regs .r10
  r11_0    := a.regs .r11
  r12_0    := a.regs .r12
  r13_0    := a.regs .r13
  r14_0    := a.regs .r14
  r15_0    := a.regs .r15
  zf0      := none
  sf0      := none
  of0      := none
  cf0      := none
  rsp0     := a.sp
  retAddr  := readMem64Le a.stackMem0 a.sp
  mem0     := mem0
  readable := regionsReadable a.regions

private theorem callMem_callerVisible_eq {a : Call} {mem0 : Mem}
    (hcm : CallMem a mem0) (p : BitVec 64) (b : UInt8)
    (hcv : callerVisibleMem a a.heap0 p = some b) :
    mem0 p = b := by
  unfold callerVisibleMem at hcv
  cases hloc : locate a.regions 0 p.toNat 1 with
  | none => simp [hloc] at hcv
  | some ow =>
    rcases ow with ⟨o, wr⟩
    simp only [hloc] at hcv
    cases hg : a.heap0[o]? with
    | none => simp [hg] at hcv
    | some opt =>
      cases opt with
      | none => simp [hg] at hcv
      | some b0 =>
        simp only [hg, Option.join_some, Option.some.injEq] at hcv
        subst hcv
        have hmb := hcm p.toNat o wr b0 hloc hg
        have hwp : w p.toNat = p := by
          apply BitVec.eq_of_toNat_eq
          exact NobleNative.w_toNat p.toNat p.isLt
        rw [hwp] at hmb
        exact hmb

/-- **End-to-End Theorem 1 (`e2e_mem_fill_spec_to_admitted_x86_bytes`):**
Unbroken connected Spec-to-Shipped-Bytes chain for `mem_fill`:
- Frozen behavioral specification `NoblePilot.MemFill.memFillSpec`,
- `@inv`/`@post` annotated NSSA VC generation (`NobleNssaVcGen.mem_fill_vcs_hold`,
  `memFillAnnProg.erase = NoblePilot.MemFill.source`, `memFillSWProg` semantic equality),
- Translation validation (`NoblePilot.MemFill.validated`, strict 47-byte `ImageBound`,
  `FinalMem`, computable native-instruction bound `insns ≤ 30 * (len + 3) + 6`),
- Semantic bridge (`NobleRegionBridge.bridge_transfer`) into
  **`X86_64FlagSafety.RegAllocLinked.ExecRALinkedStrictFlags`** AND
  **`X86_64RegAllocLinkedSem.ExecRALinked`** over the exact 47 loader-visible bytes, AND
- Validated `StoreWorld` build (`memFillSW_validated`) into
  **`X86_64FlagSafety.CallLinkAndStoreWorld.ExecStoreWorldStrictFlags`** AND
  **`X86_64StoreWorldSem.ExecStoreWorld`** over `memFillSWChunks.flatten`,
all for arbitrary `stk : Mem`, `mem0 : Mem`, `havocRA : RAHavoc`, and
`havocSW : Nat → CallerSavedHavoc`! -/
theorem e2e_mem_fill_spec_to_admitted_x86_bytes
    {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    {mem0 : Mem} {havocRA : RAHavoc} {havocSW : Nat → CallerSavedHavoc}
    {stackLimitSW : Nat}
    (hv : valid NoblePilot.MemFill.layout (NoblePilot.MemFill.memFillCall regs stk ro out0) = true)
    (hlen : (regs .rdx).toNat ≤ out0.size)
    (hlen62 : (regs .rdx).toNat < 2 ^ 62)
    (hcm : CallMem (NoblePilot.MemFill.memFillCall regs stk ro out0) mem0)
    (hlimSW : 72 ≤ stackLimitSW) :
    let L := NoblePilot.MemFill.layout
    let a := NoblePilot.MemFill.memFillCall regs stk ro out0
    let regBytes := imageBytes L.image
    let swBytes := memFillSWChunks.flatten
    let readable := regionsReadable a.regions
    let writable := regionsWritable a.regions
    let len := (regs .rdx).toNat
    let fillByte : UInt8 := (regs .rcx &&& 0xff#64).toNat.toUInt8
    let Smax := NoblePilot.MemFill.memFillSourceBound len
    let stRA0 := mkBridgeEntryState L a mem0
    let abiInit := memFillCallToAbiInit a mem0
    let stSW0 := initCallLinkState abiInit writable stackLimitSW stk
    -- 1. Source VCGen & dual-IR identity
    (memFillAnnProg regs ro.size).erase = NoblePilot.MemFill.source ∧
    AllVCs (vcGen a (memFillAnnProg regs ro.size) (memFillPre regs (memOf a)) (memFillPost regs ro.size)) ∧
    evalStoreWorldProg memFillSWProg [] (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) mem0 =
      NobleBoundedBreakSem.evalSWBreakProg NoblePilot.MemFill.source []
        (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) mem0 ∧
    -- 2. Strict image binding & exact 47-byte regalloc image + validated StoreWorld image
    regBytes.length = 47 ∧
    ImageBound L regBytes = true ∧
    validateBound L regBytes NoblePilot.MemFill.hints NoblePilot.MemFill.source 100000 = true ∧
    validateStoreWorldProg memFillSWProg [] memFillSWChunks = true ∧
    -- 3. Admitted Model A: `X86_64RegAllocLinkedSem` (`ExecRALinkedStrictFlags` + `ExecRALinked`)
    (∃ insnsRA stRAFin,
      ExecRALinkedStrictFlags regBytes [] readable writable havocRA insnsRA stRA0 stRAFin ∧
      ExecRALinked regBytes [] readable writable havocRA insnsRA stRA0.base stRAFin.base ∧
      insnsRA ≤ insnBound L Smax ∧
      stRAFin.base.halted = true ∧
      stRAFin.base.retPc = readMem64Le stk (regs .rsp) ∧
      stRAFin.base.regs .rax = regs .rdx ∧
      stRAFin.base.regs .rsp = regs .rsp + 8#64 ∧
      stRAFin.base.regs .rbx = regs .rbx ∧
      stRAFin.base.regs .rbp = regs .rbp ∧
      stRAFin.base.regs .r12 = regs .r12 ∧
      stRAFin.base.regs .r13 = regs .r13 ∧
      stRAFin.base.regs .r14 = regs .r14 ∧
      stRAFin.base.regs .r15 = regs .r15 ∧
      stRAFin.base.peakStack ≤ L.frame ∧
      (∀ i, i < len →
        unifiedToHeapMem a.sp L.frame mem0 stRAFin.base.mem (regs .rsi + w i) = fillByte) ∧
      (∀ i b, len ≤ i → i < out0.size →
        callerVisibleMem a a.heap0 (regs .rsi + w i) = some b →
        unifiedToHeapMem a.sp L.frame mem0 stRAFin.base.mem (regs .rsi + w i) = b) ∧
      (∀ i b, i < ro.size →
        callerVisibleMem a a.heap0 (regs .rdi + w i) = some b →
        unifiedToHeapMem a.sp L.frame mem0 stRAFin.base.mem (regs .rdi + w i) = b) ∧
      memFramePreserved mem0 (unifiedToHeapMem a.sp L.frame mem0 stRAFin.base.mem) writable) ∧
    -- 4. Admitted Model B: `X86_64StoreWorldSem` (`ExecStoreWorldStrictFlags` + `ExecStoreWorld`)
    (∃ stepsSW stSWFin flOptSW,
      ExecStoreWorldStrictFlags swBytes (mkLinkEnv []) havocSW stepsSW ⟨stSW0, none⟩ ⟨stSWFin, flOptSW⟩ ∧
      ExecStoreWorld swBytes (mkLinkEnv []) havocSW stepsSW stSW0 stSWFin ∧
      stepsSW ≤ swStepBound memFillSWProg [] abiInit ∧
      stSWFin.halted = true ∧
      stSWFin.retPc = readMem64Le stk (regs .rsp) ∧
      stSWFin.rax = regs .rdx ∧
      stSWFin.rsp = regs .rsp + 8#64 ∧
      stSWFin.rbx = regs .rbx ∧
      stSWFin.rbp = regs .rbp ∧
      stSWFin.r12 = regs .r12 ∧
      stSWFin.r13 = regs .r13 ∧
      stSWFin.r14 = regs .r14 ∧
      stSWFin.r15 = regs .r15 ∧
      stSWFin.maxStackUsed ≤ 72 ∧
      (∀ i, i < len → stSWFin.mem (regs .rsi + w i) = fillByte) ∧
      (∀ i b, len ≤ i → i < out0.size →
        callerVisibleMem a a.heap0 (regs .rsi + w i) = some b →
        stSWFin.mem (regs .rsi + w i) = b) ∧
      (∀ i b, i < ro.size →
        callerVisibleMem a a.heap0 (regs .rdi + w i) = some b →
        stSWFin.mem (regs .rdi + w i) = b) ∧
      memFramePreserved mem0 stSWFin.mem writable) := by
  intro L a regBytes swBytes readable writable len fillByte Smax stRA0 abiInit stSW0
  have hvcs := mem_fill_vcs_hold hv hlen (memOf a)
  have hvcSpec := mem_fill_vcgen_spec_verified (havoc := havocRA) hv hlen hcm
  have halign : abiInit.rsp0.toNat % 16 = 8 := by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    exact hv.1.2
  have hswSafe := memFillSW_safe_of_valid (mem0 := mem0) hv hlen hlen62
  obtain ⟨stepsSW, stSWFin, hexSW, hstepsBnd, hhaltSW, hraxSW, hmemSW,
    hrbxSW, hrbpSW, hr12SW, hr13SW, hr14SW, hr15SW, hrspSW, hretSW, hmaxSW⟩ :=
    validateStoreWorldProg_sound memFillSWProg [] memFillSWChunks memFillSW_validated
      abiInit writable stackLimitSW stk havocSW halign hlimSW hswSafe
  obtain ⟨flOptSW, hexSWStrict⟩ :=
    (validateStoreWorldProg_strict_flags_equiv memFillSWProg [] memFillSWChunks
      memFillSW_validated (mkLinkEnv []) havocSW stepsSW stSW0 stSWFin rfl).mp hexSW
  obtain ⟨hswRet, hswFill, hswTail, hswRo, hswFrame⟩ :=
    memFillSW_eval_spec (mem0 := mem0) hv hlen
  refine ⟨rfl, hvcs, memFillSWProg_eval_eq_source _ _ _ _ _, by decide,
    hvcSpec.1, NoblePilot.MemFill.validated, memFillSW_validated, hvcSpec.2, ?_⟩
  refine ⟨stepsSW, stSWFin, flOptSW, hexSWStrict, hexSW, hstepsBnd, hhaltSW,
    hretSW, hraxSW.trans hswRet, hrspSW, hrbxSW, hrbpSW, hr12SW, hr13SW, hr14SW, hr15SW,
    hmaxSW, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hmemSW (regs .rsi + w i)]
    exact hswFill i hi
  · intro i b hge hi hcv
    rw [hmemSW (regs .rsi + w i)]
    dsimp only [abiInit, memFillCallToAbiInit, a, NoblePilot.MemFill.memFillCall]
    rw [hswTail i hge hi]
    exact callMem_callerVisible_eq hcm (regs .rsi + w i) b hcv
  · intro i b hi hcv
    rw [hmemSW (regs .rdi + w i)]
    dsimp only [abiInit, memFillCallToAbiInit, a, NoblePilot.MemFill.memFillCall]
    rw [hswRo i hi]
    exact callMem_callerVisible_eq hcm (regs .rdi + w i) b hcv
  · intro p hp
    rw [hmemSW p]
    exact hswFrame p hp

private theorem valid_stackMem0_irrel_e2e (L : Layout) (regs : RegFile) (s1 s2 : Mem)
    (rs : List Region) (h0 : Buf) :
    valid L ⟨regs, s1, rs, h0⟩ = valid L ⟨regs, s2, rs, h0⟩ := rfl

private theorem memFillProbe_valid (stk : Mem) :
    valid NoblePilot.MemFill.layout
      (NoblePilot.MemFill.memFillCall (NoblePilot.MemFill.probeRegs 4#64) stk
        NoblePilot.MemFill.probeRo NoblePilot.MemFill.probeOut) = true := by
  unfold NoblePilot.MemFill.memFillCall
  rw [valid_stackMem0_irrel_e2e _ _ _ (fun _ => 0x55)]
  decide +kernel

/-- **Constructive Non-Vacuity Witness (`e2e_mem_fill_nonvacuous`):**
For arbitrary initial stack memory `stk : Mem`, universal `havocRA : RAHavoc`, and universal
`havocSW : Nat → CallerSavedHavoc`, proves `probeRegs 4#64`, `probeRo`, `probeOut`, and
`memOf` satisfy EVERY entry hypothesis of `e2e_mem_fill_spec_to_admitted_x86_bytes` and
produce halting verified runs in BOTH `ExecRALinkedStrictFlags` (47 B) and
`ExecStoreWorldStrictFlags` filling `[0x3000, 0x3004)` with `0x42` and returning `rax = 4#64`! -/
theorem e2e_mem_fill_nonvacuous
    (stk : Mem) (havocRA : RAHavoc) (havocSW : Nat → CallerSavedHavoc) :
    let regs := NoblePilot.MemFill.probeRegs 4#64
    let a := NoblePilot.MemFill.memFillCall regs stk
      NoblePilot.MemFill.probeRo NoblePilot.MemFill.probeOut
    let mem0 := memOf a
    let L := NoblePilot.MemFill.layout
    let regBytes := imageBytes L.image
    let swBytes := memFillSWChunks.flatten
    let stRA0 := mkBridgeEntryState L a mem0
    let stSW0 := initCallLinkState (memFillCallToAbiInit a mem0) (regionsWritable a.regions) 72 stk
    valid L a = true ∧
    CallMem a mem0 ∧
    (∃ insnsRA stRAFin,
      ExecRALinkedStrictFlags regBytes [] (regionsReadable a.regions) (regionsWritable a.regions)
        havocRA insnsRA stRA0 stRAFin ∧
      insnsRA ≤ 216 ∧
      stRAFin.base.halted = true ∧
      stRAFin.base.regs .rax = 4#64 ∧
      stRAFin.base.retPc = readMem64Le stk 0x8008#64 ∧
      (∀ i, i < 4 → unifiedToHeapMem a.sp L.frame mem0 stRAFin.base.mem (0x3000#64 + w i) = 0x42)) ∧
    (∃ stepsSW stSWFin flOptSW,
      ExecStoreWorldStrictFlags swBytes (mkLinkEnv []) havocSW stepsSW ⟨stSW0, none⟩ ⟨stSWFin, flOptSW⟩ ∧
      stSWFin.halted = true ∧
      stSWFin.rax = 4#64 ∧
      stSWFin.retPc = readMem64Le stk 0x8008#64 ∧
      (∀ i, i < 4 → stSWFin.mem (0x3000#64 + w i) = 0x42)) := by
  intro regs a mem0 L regBytes swBytes stRA0 stSW0
  have hv : valid L a = true := memFillProbe_valid stk
  have hcm : CallMem a mem0 := memOf_callMem hv
  have hlen : (regs .rdx).toNat ≤ NoblePilot.MemFill.probeOut.size := by decide
  have hlen62 : (regs .rdx).toNat < 2 ^ 62 := by decide
  obtain ⟨_, _, _, _, _, _, _, hRA, hSW⟩ :=
    e2e_mem_fill_spec_to_admitted_x86_bytes (havocRA := havocRA) (havocSW := havocSW)
      (stackLimitSW := 72) hv hlen hlen62 hcm (Nat.le_refl 72)
  obtain ⟨insnsRA, stRAFin, htrRA, _, hinsnsRA, hhaltRA, hretRA, hraxRA, _, _, _, _, _, _, _, _,
    hfillRA, _, _, _⟩ := hRA
  obtain ⟨stepsSW, stSWFin, flOptSW, htrSW, _, _, hhaltSW, hretSW, hraxSW, _, _, _, _, _, _, _, _,
    hfillSW, _, _, _⟩ := hSW
  have hboundEq : insnBound L (NoblePilot.MemFill.memFillSourceBound (regs .rdx).toNat) = 216 := by
    decide
  refine ⟨hv, hcm,
    ⟨insnsRA, stRAFin, htrRA, by rwa [← hboundEq], hhaltRA, hraxRA, hretRA,
      fun i hi => by simpa [regs, NoblePilot.MemFill.probeRegs] using hfillRA i hi⟩,
    ⟨stepsSW, stSWFin, flOptSW, htrSW, hhaltSW, hraxSW, hretSW,
      fun i hi => by simpa [regs, NoblePilot.MemFill.probeRegs] using hfillSW i hi⟩⟩

/-- 1-bit tampered copy of the 47-byte `mem_fill` regalloc image (flips bit 0 of byte 0). -/
def memFillRegBytesTampered : List UInt8 :=
  match imageBytes NoblePilot.MemFill.layout.image with
  | b :: rest => (b ^^^ 1) :: rest
  | [] => [1]

/-- 1-bit tampered copy of `memFillSWChunks` (flips bit 0 of the first byte of chunk 0). -/
def memFillSWChunksTampered : List (List UInt8) :=
  match memFillSWChunks with
  | (b :: bs) :: rest => ((b ^^^ 1) :: bs) :: rest
  | other => other

/-- **1-Bit Byte-Tamper & Semantic-Mutant Refutation (`e2e_mem_fill_byte_tamper_refuted`):**
1. Flipping 1 bit of the 47-byte regalloc image preserves length (`47`) yet causes BOTH
   `ImageBound = false` and `validateBound = false`.
2. Even a well-formed 47-byte semantic mutant (`NoblePilot.MemFill.mutantImage`) that passes
   `ImageBound = true` and returns the exact right scalar `rax = 4` fails `validateBound = false`
   and violates `memFillSpec`.
3. Flipping 1 bit of the `StoreWorld` chunked bytes (`memFillSWChunksTampered`) causes
   `validateStoreWorldProg = false`. -/
theorem e2e_mem_fill_byte_tamper_refuted :
    memFillRegBytesTampered ≠ imageBytes NoblePilot.MemFill.layout.image ∧
    memFillRegBytesTampered.length = (imageBytes NoblePilot.MemFill.layout.image).length ∧
    ImageBound NoblePilot.MemFill.layout memFillRegBytesTampered = false ∧
    validateBound NoblePilot.MemFill.layout memFillRegBytesTampered
      NoblePilot.MemFill.hints NoblePilot.MemFill.source 100000 = false ∧
    validateBound NoblePilot.MemFill.mutantLayout (imageBytes NoblePilot.MemFill.mutantImage)
      NoblePilot.MemFill.hints NoblePilot.MemFill.source 100000 = false ∧
    (∃ u, runMachine NoblePilot.MemFill.mutantLayout NoblePilot.MemFill.probeCall 64
        (entry NoblePilot.MemFill.probeCall) = some u ∧
      u.r .rax = 4#64 ∧
      ¬ NoblePilot.MemFill.memFillSpec NoblePilot.MemFill.probeCall
          (NoblePilot.MemFill.probeCall.regs .rdi) (NoblePilot.MemFill.probeCall.regs .rsi)
          2 4 4 0x42 u.heap) ∧
    memFillSWChunksTampered ≠ memFillSWChunks ∧
    validateStoreWorldProg memFillSWProg [] memFillSWChunksTampered = false := by
  obtain ⟨u, hrun, _, hrax, _, _, hnotSpec⟩ := NoblePilot.MemFill.neg_mutant_right_rax_wrong_memory
  exact ⟨by decide, by decide, by decide, by decide +kernel,
    NoblePilot.MemFill.neg_mutant_rejected_by_validator,
    ⟨u, hrun, hrax, hnotSpec⟩,
    by decide, by decide +kernel⟩

/-! ============================================================================
    SECTION 2: Unbroken End-to-End Dual-Build Myers (`Regalloc 2,195 B` &
               `Superopt 1,917 B`) From ONE Frozen `NobleByteEdit` Spec
    ============================================================================ -/

private theorem imageBytes_length_eq_sum :
    ∀ (fs : List X86_64ScalarSuperoptSem.Fragment),
      (imageBytes fs).length = (fs.map fun f => f.bytes.length).sum
  | [] => rfl
  | f :: fs => by
    simp only [imageBytes, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    rw [← imageBytes, imageBytes_length_eq_sum fs]

/-- Exact loader-visible byte sizes of BOTH validated Myers native builds (`2,195 B` regalloc
and `1,917 B` superopt). -/
theorem myers_dual_build_image_lengths :
    (imageBytes NobleByteLev.Myers.Reg.layout.image).length = 2195 ∧
    (imageBytes NobleByteLev.Myers.Sup.layout.image).length = 1917 := by
  rw [imageBytes_length_eq_sum, imageBytes_length_eq_sum]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- **End-to-End Theorem 2 (`e2e_myers_dual_build_spec_to_admitted_bytes`):**
Connects ONE frozen unit-cost byte Levenshtein specification (`NobleByteLev.D` /
`NobleByteLev.Optimal` in `NobleByteEdit.lean`) → ONE shared Myers NSSA source
(`NobleByteLev.Myers.Sup.same_source`), ONE shared source proof, and ONE shared source
measure bound (`Reg.myersSourceBound a.m a.n`) → BOTH independently validated native x86-64
builds (`Regalloc Myers 2,195 B`, 176 B frame; and `Superopt Myers 1,917 B`, 160 B frame) with:
- strict `ImageBound` on both exact loader-visible byte images,
- exact computable native-instruction upper bounds (`insnBound ... Smax`) on both builds,
- full System V ABI restoration (`restored = true`) on arbitrary `a.stackMem0 : Mem`,
- read-only caller region preservation (header + input) on both builds, and
- exact cross-build return-value equality (`tReg.r .rax = tSup.r .rax`) matching `D a.x a.y`
  and `Optimal a.x a.y`! -/
theorem e2e_myers_dual_build_spec_to_admitted_bytes
    {a : NobleByteLev.Native.Call}
    (hv : NobleByteLev.Native.valid NobleByteLev.Myers.Reg.frameContract a = true) :
    let rc := NobleByteLev.Native.toCall (NobleByteLev.Myers.Reg.contract.space a.m) a
    let Smax := NobleByteLev.Myers.Reg.myersSourceBound a.m a.n
    let regL := NobleByteLev.Myers.Reg.layout
    let supL := NobleByteLev.Myers.Sup.layout
    -- 1. Shared frozen spec + shared NSSA source + shared source bound
    NobleByteLev.Optimal a.x a.y (NobleByteLev.D a.x a.y) ∧
    NobleByteLev.Myers.Sup.source = NobleByteLev.Myers.Reg.source ∧
    sourceMeasure NobleByteLev.Myers.Reg.source
      (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf rc) ≤ Smax ∧
    -- 2. Exact byte sizes & strict `ImageBound` for BOTH builds
    (imageBytes regL.image).length = 2195 ∧
    (imageBytes supL.image).length = 1917 ∧
    ImageBound regL (imageBytes regL.image) = true ∧
    ImageBound supL (imageBytes supL.image) = true ∧
    -- 3. BOTH validated native builds return exact `D a.x a.y` within computable bounds
    ∃ tReg insnsReg tSup insnsSup,
      (∀ f, fragBound regL Smax ≤ f →
        execRegionInsns regL rc f (entry rc) = some (tReg, insnsReg)) ∧
      (∀ f, fragBound regL Smax ≤ f →
        runMachine regL rc f (entry rc) = some tReg) ∧
      insnsReg ≤ insnBound regL Smax ∧
      NobleByteLev.Myers.Reg.restored a tReg = true ∧
      (tReg.r .rax).toNat = NobleByteLev.D a.x a.y ∧
      NobleByteLev.Optimal a.x a.y (tReg.r .rax).toNat ∧
      (∀ p o, locate rc.regions 0 p.toNat 1 = some (o, false) →
        callerVisibleMem rc tReg.heap p = callerVisibleMem rc rc.heap0 p) ∧
      (∀ f, fragBound supL Smax ≤ f →
        execRegionInsns supL rc f (entry rc) = some (tSup, insnsSup)) ∧
      (∀ f, fragBound supL Smax ≤ f →
        runMachine supL rc f (entry rc) = some tSup) ∧
      insnsSup ≤ insnBound supL Smax ∧
      NobleByteLev.Myers.Reg.restored a tSup = true ∧
      (tSup.r .rax).toNat = NobleByteLev.D a.x a.y ∧
      NobleByteLev.Optimal a.x a.y (tSup.r .rax).toNat ∧
      (∀ p o, locate rc.regions 0 p.toNat 1 = some (o, false) →
        callerVisibleMem rc tSup.heap p = callerVisibleMem rc rc.heap0 p) ∧
      tReg.r .rax = tSup.r .rax := by
  intro rc Smax regL supL
  have hv0 : NobleByteLev.Native.valid NobleByteLev.Myers.Reg.contract a = true :=
    NobleByteLev.Native.valid_frame_mono (L := NobleByteLev.Myers.Reg.frameContract) rfl (Nat.zero_le _) hv
  have hvSup : NobleByteLev.Native.valid NobleByteLev.Myers.Sup.frameContract a = true :=
    NobleByteLev.Native.valid_frame_mono (L := NobleByteLev.Myers.Reg.frameContract) rfl (by decide) hv
  have hS := NobleByteLev.Myers.Reg.source_measure_bound hv0 (memOf rc)
  obtain ⟨hibReg, tReg, insnsReg, hexReg, hrunReg, hinsnsReg, hrestReg, hraxReg, hoptReg, hroReg⟩ :=
    NobleByteLev.Myers.Reg.valid_run hv
  obtain ⟨hibSup, tSup, insnsSup, hexSup, hrunSup, hinsnsSup, hrestSup, hraxSup, hoptSup, hroSup⟩ :=
    NobleByteLev.Myers.Sup.valid_run hvSup
  have hraxEq : tReg.r .rax = tSup.r .rax := by
    apply BitVec.eq_of_toNat_eq
    rw [hraxReg, hraxSup]
  exact ⟨NobleByteLev.D_optimal a.x a.y, NobleByteLev.Myers.Sup.same_source, hS,
    myers_dual_build_image_lengths.1, myers_dual_build_image_lengths.2,
    hibReg, hibSup, tReg, insnsReg, tSup, insnsSup,
    hexReg, hrunReg, hinsnsReg, hrestReg, hraxReg, hoptReg, hroReg,
    hexSup, hrunSup, hinsnsSup, hrestSup, hraxSup, hoptSup, hroSup, hraxEq⟩

/-- Concrete valid `byte-levenshtein/v1` call witnessing `e2e_myers_dual_build_spec_to_admitted_bytes`
on `"abc"` (`[97, 98, 99]`) vs `"adc"` (`[97, 100, 99]`) with arbitrary `stackMem0 : Mem`! -/
def myersWitnessRegs : RegFile := fun r => match r with
  | .rdi => 0x10000#64
  | .rsi => 0x20000#64
  | .rdx => 3#64
  | .rcx => 3#64
  | .rsp => 0x8008#64
  | _ => 0x100#64

def myersWitnessInput : Array UInt8 := #[97, 98, 99, 97, 100, 99]

def myersWitnessCall (stackMem0 : Mem) : NobleByteLev.Native.Call :=
  ⟨myersWitnessRegs, stackMem0, myersWitnessInput, 0, 3, 3, 3⟩

private theorem myers_valid_stackMem0_irrel (L : NobleByteLev.Native.Layout)
    (regs : RegFile) (s1 s2 : Mem) (inp : Array UInt8) (xo yo m n : Nat) :
    NobleByteLev.Native.valid L ⟨regs, s1, inp, xo, yo, m, n⟩ =
    NobleByteLev.Native.valid L ⟨regs, s2, inp, xo, yo, m, n⟩ := rfl

private theorem myersWitness_valid (stackMem0 : Mem) :
    NobleByteLev.Native.valid NobleByteLev.Myers.Reg.frameContract (myersWitnessCall stackMem0) = true := by
  unfold myersWitnessCall
  rw [myers_valid_stackMem0_irrel _ _ _ (fun _ => 0x55)]
  decide +kernel

private theorem myersWitness_dist (stackMem0 : Mem) :
    NobleByteLev.D (myersWitnessCall stackMem0).x (myersWitnessCall stackMem0).y = 1 := by
  simp only [myersWitnessCall, myersWitnessInput, NobleByteLev.Native.Call.x,
    NobleByteLev.Native.Call.y]
  decide

/-- **Constructive Non-Vacuity Witness (`e2e_myers_nonvacuous`):**
For arbitrary initial stack memory `stackMem0 : Mem`, proves `myersWitnessCall stackMem0`
satisfies `valid Reg.frameContract` (and hence also `valid Sup.frameContract`) and executes
BOTH validated native builds (`2,195 B` regalloc and `1,917 B` superopt) to exact edit
distance `1` (`Optimal "abc" "adc" 1`) with restored ABI frame and intact return slot! -/
theorem e2e_myers_nonvacuous (stackMem0 : Mem) :
    let a := myersWitnessCall stackMem0
    let rc := NobleByteLev.Native.toCall (NobleByteLev.Myers.Reg.contract.space a.m) a
    let Smax := NobleByteLev.Myers.Reg.myersSourceBound a.m a.n
    NobleByteLev.Native.valid NobleByteLev.Myers.Reg.frameContract a = true ∧
    ∃ tReg insnsReg tSup insnsSup,
      execRegionInsns NobleByteLev.Myers.Reg.layout rc (fragBound NobleByteLev.Myers.Reg.layout Smax)
        (entry rc) = some (tReg, insnsReg) ∧
      execRegionInsns NobleByteLev.Myers.Sup.layout rc (fragBound NobleByteLev.Myers.Sup.layout Smax)
        (entry rc) = some (tSup, insnsSup) ∧
      insnsReg ≤ insnBound NobleByteLev.Myers.Reg.layout Smax ∧
      insnsSup ≤ insnBound NobleByteLev.Myers.Sup.layout Smax ∧
      NobleByteLev.Myers.Reg.restored a tReg = true ∧
      NobleByteLev.Myers.Reg.restored a tSup = true ∧
      tReg.r .rax = 1#64 ∧
      tSup.r .rax = 1#64 ∧
      NobleByteLev.Optimal a.x a.y 1 := by
  intro a rc Smax
  have hv := myersWitness_valid stackMem0
  have hd := myersWitness_dist stackMem0
  obtain ⟨hopt, _, _, _, _, _, _, tReg, insnsReg, tSup, insnsSup,
    hexReg, _, hinsnsReg, hrestReg, hraxReg, _, _,
    hexSup, _, hinsnsSup, hrestSup, hraxSup, _, _, _⟩ :=
    e2e_myers_dual_build_spec_to_admitted_bytes hv
  have hreg1 : tReg.r .rax = 1#64 := BitVec.eq_of_toNat_eq (hraxReg.trans hd)
  have hsup1 : tSup.r .rax = 1#64 := BitVec.eq_of_toNat_eq (hraxSup.trans hd)
  exact ⟨hv, tReg, insnsReg, tSup, insnsSup,
    hexReg _ (Nat.le_refl _), hexSup _ (Nat.le_refl _),
    hinsnsReg, hinsnsSup, hrestReg, hrestSup, hreg1, hsup1, hd ▸ hopt⟩

private theorem tamperHead_props (b : UInt8) (rest : List UInt8) :
    let orig := b :: rest
    let tamp := (b ^^^ 1) :: rest
    tamp ≠ orig ∧ tamp.length = orig.length := by
  refine ⟨?_, rfl⟩
  intro heq
  have hb : b ^^^ 1 = b := List.cons.inj heq |>.1
  have hbit := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 0) hb
  simp [UInt8.toBitVec_xor] at hbit

private theorem imageBound_false_of_ne (L : Layout) {loaderBytes : List UInt8}
    (hne : loaderBytes ≠ imageBytes L.image) :
    ImageBound L loaderBytes = false := by
  have hbeq : (imageBytes L.image == loaderBytes) = false :=
    beq_eq_false_iff_ne.mpr (Ne.symm hne)
  simp [ImageBound, NobleNative.compileImageStrict, hbeq]

/-- 1-bit tampered copies of the 2,195 B Regalloc and 1,917 B Superopt Myers images. -/
def myersRegBytesTampered : List UInt8 :=
  match imageBytes NobleByteLev.Myers.Reg.layout.image with
  | b :: rest => (b ^^^ 1) :: rest
  | [] => [1]

def myersSupBytesTampered : List UInt8 :=
  match imageBytes NobleByteLev.Myers.Sup.layout.image with
  | b :: rest => (b ^^^ 1) :: rest
  | [] => [1]

/-- **1-Bit Byte-Tamper Refutation on BOTH Myers Native Builds (`e2e_myers_byte_tamper_refuted`):**
Flipping 1 bit in byte 0 of either the 2,195 B Regalloc image or the 1,917 B Superopt image
preserves byte length yet immediately refutes `ImageBound` (`= false`). -/
theorem e2e_myers_byte_tamper_refuted :
    myersRegBytesTampered ≠ imageBytes NobleByteLev.Myers.Reg.layout.image ∧
    myersRegBytesTampered.length = 2195 ∧
    ImageBound NobleByteLev.Myers.Reg.layout myersRegBytesTampered = false ∧
    myersSupBytesTampered ≠ imageBytes NobleByteLev.Myers.Sup.layout.image ∧
    myersSupBytesTampered.length = 1917 ∧
    ImageBound NobleByteLev.Myers.Sup.layout myersSupBytesTampered = false := by
  have hregHead : ∃ b rest, imageBytes NobleByteLev.Myers.Reg.layout.image = b :: rest ∧ b = 0x53 :=
    ⟨0x53, _, rfl, rfl⟩
  have hsupHead : ∃ b rest, imageBytes NobleByteLev.Myers.Sup.layout.image = b :: rest ∧ b = 0x53 :=
    ⟨0x53, _, rfl, rfl⟩
  rcases hregHead with ⟨_, restR, hR, rfl⟩
  rcases hsupHead with ⟨_, restS, hS, rfl⟩
  have hRprops := tamperHead_props 0x53 restR
  have hSprops := tamperHead_props 0x53 restS
  have hRtamp : myersRegBytesTampered = (0x53 ^^^ 1) :: restR := by
    unfold myersRegBytesTampered; rw [hR]
  have hStamp : myersSupBytesTampered = (0x53 ^^^ 1) :: restS := by
    unfold myersSupBytesTampered; rw [hS]
  have hRlen : myersRegBytesTampered.length = 2195 := by
    rw [hRtamp, hRprops.2, ← hR]; exact myers_dual_build_image_lengths.1
  have hSlen : myersSupBytesTampered.length = 1917 := by
    rw [hStamp, hSprops.2, ← hS]; exact myers_dual_build_image_lengths.2
  have hRne : myersRegBytesTampered ≠ imageBytes NobleByteLev.Myers.Reg.layout.image := by
    rw [hRtamp, hR]; exact hRprops.1
  have hSne : myersSupBytesTampered ≠ imageBytes NobleByteLev.Myers.Sup.layout.image := by
    rw [hStamp, hS]; exact hSprops.1
  exact ⟨hRne, hRlen, imageBound_false_of_ne _ hRne, hSne, hSlen, imageBound_false_of_ne _ hSne⟩

/-! ============================================================================
    SECTION 3: Unbroken Linked Caller + Byte-Checked Bridged Callee +
               2-Level Nested `rfc1071_cksum_u8` Inclusive Accounting +
               Constant-Time Composed Leakage Non-Interference
    ============================================================================ -/

/-- Lift `clLinkedImage = clCallerBytes ++ clCalleeBytes` into BOTH `ExecStoreWorldLinkedStrictFlags`
and `ExecStoreWorldLinked` (sharing the exact same `stFin` state as `bridge_calllink_inst`). -/
theorem clLinked_exec_storeworld_linked
    (init : MemAbiInitState) (writable : List MemRange)
    (stackMem0 : Mem) (havoc : Nat → CallerSavedHavoc) (stackLimit : Nat)
    (halign : init.rsp0.toNat % 16 = 8)
    (hlim : 32 ≤ stackLimit)
    (hpre : clCalleeContract.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let st0 : StrictCallLinkState := ⟨initCallLinkState init writable stackLimit stackMem0, none⟩
    ∃ stFin,
      ExecStoreWorldLinkedStrictFlags clLinkedImage [clPlacedCallee] havoc 7 st0 stFin ∧
      ExecStoreWorldLinked clLinkedImage [clPlacedCallee] havoc 7 st0.base stFin.base ∧
      stFin.base.halted = true ∧
      stFin.base.rax = readU64 init.mem0 (init.rdi + init.rcx) + init.rcx + 2#64 ∧
      stFin.base.rsp = init.rsp0 + 8#64 ∧
      stFin.base.retPc = init.retAddr ∧
      stFin.base.maxStackUsed ≤ 32 ∧
      (∀ p, stFin.base.mem p = init.mem0 p) := by
  intro st0
  have hd0 : X86_64StoreWorldSem.decodeStoreWorldAt clLinkedImage 0 = some (.base .pushRbx, 1) := by decide
  have hd1 : X86_64StoreWorldSem.decodeStoreWorldAt clLinkedImage 1 = some (.base (.subRspImm32 16), 7) := by decide
  have hd8 : X86_64StoreWorldSem.decodeStoreWorldAt clLinkedImage 8 = some (.base (.callRel32 12#32), 5) := by decide
  have hd13 : X86_64StoreWorldSem.decodeStoreWorldAt clLinkedImage 13 = some (.base .incRax, 3) := by decide
  have hd16 : X86_64StoreWorldSem.decodeStoreWorldAt clLinkedImage 16 = some (.base (.addRspImm32 16), 7) := by decide
  have hd23 : X86_64StoreWorldSem.decodeStoreWorldAt clLinkedImage 23 = some (.base .popRbx, 1) := by decide
  have hd24 : X86_64StoreWorldSem.decodeStoreWorldAt clLinkedImage 24 = some (.base .ret, 1) := by decide
  have hbytes : hasBytesAt clLinkedImage 25 clCalleeBytes :=
    (NobleModelMigrations.clPlacedCallee_bridge_certified.2.2.1.2 clPlacedCallee (List.mem_cons_self ..)).2.1
  let b0 : CallLinkState := st0.base
  let s1 : CallLinkState :=
    { b0 with
      rsp := init.rsp0 - 8#64, stackDepth := 8, maxStackUsed := 8,
      savedRbx := [init.rbx0], pc := 1 }
  have hsw1 : StepStoreWorldNonCall clLinkedImage st0.base s1 :=
    .pushRbx rfl hd0 (by simp [st0]; omega)
  let s2 : CallLinkState :=
    { s1 with
      rsp := init.rsp0 - 8#64 - 16#64, stackDepth := 24, stackAlloc := 16,
      maxStackUsed := 24, pc := 8 }
  have hsw2 : StepStoreWorldNonCall clLinkedImage s1 s2 :=
    .subRspImm32 rfl hd1 (by simp [s1, b0, st0]; omega)
  have halign2 : s2.rsp.toNat % 16 = 0 := by
    have h24 : init.rsp0 - 8#64 - 16#64 = init.rsp0 - 24#64 := by rw [BitVec.sub_sub]; rfl
    change (init.rsp0 - 8#64 - 16#64).toNat % 16 = 0
    rw [h24, BitVec.toNat_sub]; simp; omega
  have hcallLim : s2.stackDepth + 8 + clCalleeContract.calleeStackBytes ≤ s2.stackLimit := by
    simp [s2, s1, b0, st0, clCalleeContract]; omega
  let hv0 := havoc 0
  let calleeRet := readU64 init.mem0 (init.rdi + init.rcx) + init.rcx + 1#64
  let s3 : CallLinkState :=
    { s2 with
      rax := calleeRet, mem := init.mem0,
      rcx := hv0.rcx, rdx := hv0.rdx, rsi := hv0.rsi, rdi := hv0.rdi,
      r8 := hv0.r8, r9 := hv0.r9, r10 := hv0.r10, r11 := hv0.r11,
      flags := hv0.flags, maxStackUsed := 32, pc := 13, callCount := 1 }
  have hcallTgt : (s2.pc + 5 : Int) + (12#32 : BitVec 32).toInt = (25 : Int) := by
    dsimp only [s2]; decide
  -- Use `clPlacedCallee.sound` (which exercises byte-checked `execClBridgedCallee clCalleeBytes`)
  let cInit : MemAbiInitState :=
    { rdi := s2.rdi, rsi := s2.rsi, rdx := s2.rdx, rcx := s2.rcx,
      rax0 := s2.rax, r8_0 := s2.r8, r9_0 := s2.r9, r10_0 := s2.r10, r11_0 := s2.r11,
      rbx0 := s2.rbx, rbp0 := s2.rbp, r12_0 := s2.r12, r13_0 := s2.r13,
      r14_0 := s2.r14, r15_0 := s2.r15, rsp0 := s2.rsp - 8#64,
      zf0 := none, sf0 := none, of0 := none, cf0 := none,
      mem0 := s2.mem, readable := s2.readable, retAddr := BitVec.ofNat 64 (s2.pc + 5) }
  have hcSound := clPlacedCallee.sound cInit writable
    (by
      change (s2.rsp - 8#64).toNat % 16 = 8
      have hsub : (s2.rsp - 8#64).toNat = (2 ^ 64 - 8 + s2.rsp.toNat) % 2 ^ 64 := BitVec.toNat_sub s2.rsp 8#64
      have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
      rw [hsub]; omega)
    hpre
  obtain ⟨cFuel, cPost, hcExec, hcRax, hcMem, hcRbx, hcRbp, hcR12, hcR13, hcR14, hcR15, hcRsp, hcRetPc⟩ := hcSound
  have hcRspEq : cPost.rsp = s2.rsp := by
    rw [hcRsp]; change s2.rsp - 8#64 + 8#64 = s2.rsp; exact BitVec.sub_add_cancel _ _
  have hmemEqC : cPost.mem = init.mem0 := funext hcMem
  have hs3Eq :
      (let hv := havoc s2.callCount
       { s2 with
         rax := cPost.rax, mem := cPost.mem,
         rbx := cPost.rbx, rbp := cPost.rbp,
         r12 := cPost.r12, r13 := cPost.r13, r14 := cPost.r14, r15 := cPost.r15,
         rcx := hv.rcx, rdx := hv.rdx, rsi := hv.rsi, rdi := hv.rdi,
         r8 := hv.r8, r9 := hv.r9, r10 := hv.r10, r11 := hv.r11,
         flags := hv.flags,
         maxStackUsed := Nat.max s2.maxStackUsed (s2.stackDepth + 8 + clPlacedCallee.contract.calleeStackBytes),
         pc := s2.pc + 5, callCount := s2.callCount + 1 }) = s3 := by
    simp only [s3, s2, s1, hv0, calleeRet, hcRax, hmemEqC, hcRbx, hcRbp, hcR12, hcR13, hcR14, hcR15,
      clPlacedCallee, clCalleeContract, cInit]
    rfl
  have hsw3S : StepStoreWorldLinkedStrictFlags clLinkedImage [clPlacedCallee] havoc ⟨s2, none⟩ ⟨s3, none⟩ := by
    rw [← hs3Eq]
    exact .concreteCall (st := ⟨s2, none⟩) (cPost := cPost) (fuel := cFuel)
      rfl hd8 hcallTgt (List.mem_cons_self ..) rfl hbytes halign2 hcallLim hpre
      ⟨hcExec, hcRspEq, hcRetPc⟩
  let s4 : CallLinkState := { s3 with rax := calleeRet + 1#64, pc := 16 }
  have hsw4 : StepStoreWorldNonCall clLinkedImage s3 s4 := .incRax rfl hd13
  let s5 : CallLinkState := { s4 with rsp := init.rsp0 - 8#64, stackDepth := 8, stackAlloc := 0, pc := 23 }
  have hsw5 : StepStoreWorldNonCall clLinkedImage s4 s5 := by
    have h24 : init.rsp0 - 8#64 - 16#64 = init.rsp0 - 24#64 := by rw [BitVec.sub_sub]; rfl
    have hspCancel : init.rsp0 - 24#64 + 16#64 = init.rsp0 - 8#64 := by rw [← h24, BitVec.sub_add_cancel]
    have hstep := StepStoreWorldNonCall.addRspImm32 (code := clLinkedImage) (st := s4) (imm := 16)
      rfl hd16 (Nat.le_refl 16) (by dsimp only [s4, s3, s2]; decide)
    simpa [s5, s4, s3, s2, s1, hspCancel] using hstep
  let s6 : CallLinkState :=
    { s5 with rbx := init.rbx0, rsp := init.rsp0, stackDepth := 0, savedRbx := [], pc := 24 }
  have hsw6 : StepStoreWorldNonCall clLinkedImage s5 s6 := by
    have hspCancel : s5.rsp + 8#64 = init.rsp0 := BitVec.sub_add_cancel _ _
    have hstep := StepStoreWorldNonCall.popRbx (code := clLinkedImage) (st := s5) (v := init.rbx0) (rest := [])
      rfl hd23 rfl rfl (Nat.le_refl 8)
    simpa [s6, s5, hspCancel] using hstep
  let s7 : CallLinkState := { s6 with rsp := init.rsp0 + 8#64, halted := true }
  have hsw7 : StepStoreWorldNonCall clLinkedImage s6 s7 := .ret rfl hd24 rfl rfl rfl
  have htrStrict : ExecStoreWorldLinkedStrictFlags clLinkedImage [clPlacedCallee] havoc 7 st0 ⟨s7, none⟩ :=
    .step (.callerInstr (.step hd0 (fun h => by cases h) hsw1 rfl))
      (.step (.callerInstr (.step hd1 (fun h => by cases h) hsw2 rfl))
        (.step hsw3S
          (.step (.callerInstr (.step hd13 (fun h => by cases h) hsw4 rfl))
            (.step (.callerInstr (.step hd16 (fun h => by cases h) hsw5 rfl))
              (.step (.callerInstr (.step hd23 (fun h => by cases h) hsw6 rfl))
                (.step (.callerInstr (.step hd24 (fun h => by cases h) hsw7 rfl)) (.zero _)))))))
  have hflInv : ∀ lc ∈ [clPlacedCallee], X86_64FlagSafety.CallLinkAndStoreWorld.LinkedCalleeEntryFlagsInvariant lc := by
    intro lc hlc
    simp only [List.mem_singleton] at hlc; subst hlc
    exact (NobleModelMigrations.clPlacedCallee_bridge_certified.2.2.1.2 clPlacedCallee (List.mem_cons_self ..)).2.2
  have htrBase : ExecStoreWorldLinked clLinkedImage [clPlacedCallee] havoc 7 st0.base s7 :=
    X86_64FlagSafety.CallLinkAndStoreWorld.execStoreWorldLinkedStrictFlags_to_exec hflInv htrStrict
  have hraxSum : calleeRet + 1#64 = readU64 init.mem0 (init.rdi + init.rcx) + init.rcx + 2#64 := by
    simp only [calleeRet, BitVec.add_assoc]; rfl
  exact ⟨⟨s7, none⟩, htrStrict, htrBase, rfl, hraxSum, rfl, rfl, Nat.le_refl 32, fun _ => rfl⟩

/-! ### Constant-Time `CtSite` & `ComposedLeakageEnv` for the 2-Level Nested `outerCksum` Caller -/

/-- Exact 12-instruction linked x86-64 program of `outerCksum` (`32 B`, `pc = 0..31`, calling
`midCksum` at offset `128`). -/
def outerCksumInsts : List LinkedX86Inst :=
  [ .base (.pushReg .rbx),
    .base (.movRR .r8 .rdi),
    .base (.movRR .r9 .rsi),
    .base (.movRR .r10 .rdx),
    .base (.movRR .rdi .r8),
    .base (.movRR .rsi .r9),
    .base (.movRR .rdx .r10),
    .callRel32 (BitVec.ofNat 32 (128 - 24)),
    .base (.movRR .r11 .rax),
    .base (.movRR .rax .r11),
    .base (.popReg .rbx),
    .base .ret ]

/-- Entry CT taint for `outerCksum`: `rdi` (pointer, bit 7 = `0x80`), `rsi` (length, bit 6 = `0x40`),
and `rsp` (stack pointer, bit 4 = `0x10`) are `Public` (`0x00d0`), while secret payload bytes
in memory and `rdx` (seed) are `Secret`, with zero spill slots (`spills = 0`). -/
def outerCksumEntryTaint : CtTaint := ⟨0x00d0, 0x0000, false⟩

/-- Complete 12-entry CT CFG taint invariant for `outerCksumInsts`. -/
def outerCksumCtInv : CtInv :=
  [ (0,  ⟨0x00d0, 0x0000, false⟩),
    (1,  ⟨0x00d0, 0x0000, false⟩),
    (4,  ⟨0x01d0, 0x0000, false⟩),
    (7,  ⟨0x03d0, 0x0000, false⟩),
    (10, ⟨0x03d0, 0x0000, false⟩),
    (13, ⟨0x03d0, 0x0000, false⟩),
    (16, ⟨0x03d0, 0x0000, false⟩),
    (19, ⟨0x03d0, 0x0000, false⟩),
    (24, ⟨0x0010, 0x0000, false⟩),
    (27, ⟨0x0010, 0x0000, false⟩),
    (30, ⟨0x0010, 0x0000, false⟩),
    (31, ⟨0x0010, 0x0000, false⟩) ]

/-- Callee leakage contract for `midCksum -> rfc1071_cksum_u8`:
under `fullCtObserverName`, `rdi` (arg 0) and `rsi` (arg 1) are `Public`, while `rdx` (arg 2),
return value, and output memory are `Secret` (zero declassification). -/
def outerCksumCalleeLeakContract : CalleeLeakageContract where
  observerModelName := fullCtObserverName
  arity             := 3
  paramSecrecy      := fun i => if i == 0 || i == 1 then .Public else .Secret
  retSecrecy        := .Secret
  outMemSecrecy     := .Secret
  permittedDeclass  := DeclassificationPolicy.none

/-- Concrete full `ObserverModel` for `outerCksum -> midCksum -> rfc1071_cksum_u8` recording
instruction fetch + every byte-load address `[rdi + i]` (`0 ≤ i < rsi`), depending ONLY on
public `(rdi, rsi)` and completely independent of secret memory contents and secret `rdx`! -/
def outerCksumFullObserver : ObserverModel :=
  mkFullCtObserver fun _ cInit =>
    .fetchPc 128 :: (List.range cInit.rsi.toNat).map fun i =>
      .memLoad (cInit.rdi + BitVec.ofNat 64 i) 1

/-- `outerCksumFullObserver` satisfies `CalleeLeakageContractHolds` for `midCksumRACallee 128`. -/
theorem outerCksumFullObserver_holds :
    CalleeLeakageContractHolds outerCksumFullObserver (midCksumRACallee 128) outerCksumCalleeLeakContract := by
  refine ⟨rfl, fun c1 c2 hpub => ?_⟩
  have hrdi : c1.rdi = c2.rdi := hpub.2.2.1 0 (by decide) rfl
  have hrsi : c1.rsi = c2.rsi := hpub.2.2.1 1 (by decide) rfl
  simp only [outerCksumFullObserver, mkFullCtObserver, hrdi, hrsi]

/-- Concrete placed `CtSite` for `outerCksumImageChunks.flatten` calling `midCksumRACallee 128`. -/
noncomputable def outerCksumCtSite (readable writable : List MemRange) (obs : ObserverModel) : CtSite where
  image      := outerCksumImageChunks.flatten
  base       := 0
  prog       := outerCksumInsts
  inv        := outerCksumCtInv
  entry      := outerCksumEntryTaint
  verdictPcs := []
  allowCalls := true
  children   := outerCksumCallees.map InclusiveCallee.callee
  rr         := readable
  wr         := writable
  childTrace := obs.calleeTrace

private theorem outerCksum_checkCtCfg :
    checkCtCfg outerCksumInsts outerCksumCtInv outerCksumEntryTaint [] true = true := by
  decide

private theorem outerCksum_decode_prefix (pc : Nat) (inst : LinkedX86Inst)
    (hwf : X86_64RegAllocLinkedSem.wfLinkedInst inst)
    (hlen : pc + (encodeLinkedInst inst).length ≤ 32)
    (hb : hasBytesAt (encodeLinkedProg outerCksumInsts) pc (encodeLinkedInst inst)) :
    decodeLinkedAt outerCksumImageChunks.flatten pc =
      some (inst, pc + (encodeLinkedInst inst).length) := by
  have htake : (outerCksumImageChunks.flatten).take 32 = encodeLinkedProg outerCksumInsts := rfl
  have hplen : (encodeLinkedProg outerCksumInsts).length = 32 := by decide
  have hba : hasBytesAt outerCksumImageChunks.flatten pc (encodeLinkedInst inst) := by
    unfold hasBytesAt at hb ⊢
    have hsplit : outerCksumImageChunks.flatten =
        encodeLinkedProg outerCksumInsts ++ outerCksumImageChunks.flatten.drop 32 := by
      rw [← htake]; exact (List.take_append_drop 32 _).symm
    conv => lhs; rw [hsplit]
    rw [List.drop_append_of_le_length (by omega), hb, List.append_assoc]
    congr 1
    conv => rhs; rw [hsplit]
    rw [List.drop_append_of_le_length (by omega)]
  exact decodeLinkedAt_of_hasBytesAt outerCksumImageChunks.flatten pc inst hwf hba

private theorem outerCksum_decodeProgAt :
    decodeLinkedProgAt outerCksumImageChunks.flatten 0 outerCksumInsts := by
  refine ⟨outerCksum_decode_prefix 0 _ trivial (by decide) rfl,
    outerCksum_decode_prefix 1 _ trivial (by decide) rfl,
    outerCksum_decode_prefix 4 _ trivial (by decide) rfl,
    outerCksum_decode_prefix 7 _ trivial (by decide) rfl,
    outerCksum_decode_prefix 10 _ trivial (by decide) rfl,
    outerCksum_decode_prefix 13 _ trivial (by decide) rfl,
    outerCksum_decode_prefix 16 _ trivial (by decide) rfl,
    outerCksum_decode_prefix 19 _ trivial (by decide) rfl,
    outerCksum_decode_prefix 24 _ trivial (by decide) rfl,
    outerCksum_decode_prefix 27 _ trivial (by decide) rfl,
    outerCksum_decode_prefix 30 _ trivial (by decide) rfl,
    outerCksum_decode_prefix 31 _ trivial (by decide) rfl,
    trivial⟩

/-- `outerCksumCtSite` passes `CtSite.Checked` (`checkCtCfg = true` + exact `decodeLinkedProgAt`). -/
theorem outerCksumCtSite_checked (readable writable : List MemRange) (obs : ObserverModel) :
    (outerCksumCtSite readable writable obs).Checked :=
  ⟨outerCksum_checkCtCfg, by simpa [outerCksumCtSite] using outerCksum_decodeProgAt⟩

private theorem lookupCtInv_mem :
    ∀ (xs : CtInv) (pc : Nat) (t : CtTaint),
      NobleWholeProtocolCryptoByteProof.lookupCtInv xs pc = some t → (pc, t) ∈ xs
  | [], _, _, h => by cases h
  | (p, u) :: rest, pc, t, h => by
    unfold NobleWholeProtocolCryptoByteProof.lookupCtInv at h
    split at h
    · rename_i he; cases h; simp only [beq_iff_eq] at he; subst he; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookupCtInv_mem rest pc t h)

private theorem outerCksumCtInv_cases {pc : Nat} {t : CtTaint}
    (hat : NobleWholeProtocolCryptoByteProof.lookupCtInv
      (NobleWholeProtocolCryptoByteProof.shiftInv 0 outerCksumCtInv) pc = some t) :
    (pc = 0 ∧ t = ⟨0x00d0, 0x0000, false⟩) ∨
    (pc = 1 ∧ t = ⟨0x00d0, 0x0000, false⟩) ∨
    (pc = 4 ∧ t = ⟨0x01d0, 0x0000, false⟩) ∨
    (pc = 7 ∧ t = ⟨0x03d0, 0x0000, false⟩) ∨
    (pc = 10 ∧ t = ⟨0x03d0, 0x0000, false⟩) ∨
    (pc = 13 ∧ t = ⟨0x03d0, 0x0000, false⟩) ∨
    (pc = 16 ∧ t = ⟨0x03d0, 0x0000, false⟩) ∨
    (pc = 19 ∧ t = ⟨0x03d0, 0x0000, false⟩) ∨
    (pc = 24 ∧ t = ⟨0x0010, 0x0000, false⟩) ∨
    (pc = 27 ∧ t = ⟨0x0010, 0x0000, false⟩) ∨
    (pc = 30 ∧ t = ⟨0x0010, 0x0000, false⟩) ∨
    (pc = 31 ∧ t = ⟨0x0010, 0x0000, false⟩) := by
  have hmem := lookupCtInv_mem _ _ _ hat
  simpa [outerCksumCtInv, NobleWholeProtocolCryptoByteProof.shiftInv] using hmem

private theorem outerCksumCtInv_spills_zero {pc : Nat} {t : CtTaint}
    (hat : NobleWholeProtocolCryptoByteProof.lookupCtInv
      (NobleWholeProtocolCryptoByteProof.shiftInv 0 outerCksumCtInv) pc = some t) :
    t.spills = 0 := by
  rcases outerCksumCtInv_cases hat with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- Because `outerCksum` has zero spill slots (`spills = 0` at every PC) and zero verdict branches
(`verdictPcs = []`), `CtSite.Safe` holds universally for EVERY `bit`, `havoc`, and state `s`! -/
theorem outerCksumCtSite_safe (readable writable : List MemRange) (obs : ObserverModel)
    (bit : Bool) (h : RAHavoc) (s : RALinkedState) :
    (outerCksumCtSite readable writable obs).Safe bit h s := by
  intro _ x _ _ _ t hat
  have hsp0 : t.spills = 0 := outerCksumCtInv_spills_zero hat
  have hspFalse : ∀ i, i < 16 → t.spillPub i = false := by
    intro i hi
    simp [NobleWholeProtocolCryptoByteProof.CtTaint.spillPub, hi, hsp0]
  refine ⟨(fun i hi hpub => by rw [hspFalse i hi] at hpub; cases hpub),
    (fun _ _ _ _ hperm => by simp [CtSite.permit, outerCksumCtSite] at hperm),
    (fun _ _ _ _ _ _ i hi hpub => by rw [hspFalse i hi] at hpub; cases hpub)⟩

/-- Construct `ComposedLeakageEnv` for `outerCksumCtSite` under any full `ObserverModel` `obs`
satisfying `CalleeLeakageContractHolds obs (midCksumRACallee 128) outerCksumCalleeLeakContract`. -/
noncomputable def outerCksumLeakageEnv (readable writable : List MemRange) (obs : ObserverModel)
    (hFullPc : obs.observeFetchPc = true)
    (hFullBr : obs.observeBranch = true)
    (hFullMem : obs.observeMemAddr = true)
    (hFullCall : obs.observeCalleeTrace = true)
    (hCalleeCt : CalleeLeakageContractHolds obs (midCksumRACallee 128) outerCksumCalleeLeakContract) :
    ComposedLeakageEnv (outerCksumCtSite readable writable obs) obs where
  obs_full_pc   := hFullPc
  obs_full_br   := hFullBr
  obs_full_mem  := hFullMem
  obs_full_call := hFullCall
  obs_matches   := rfl
  unique_callees := by
    intro l r hl hr _
    simp only [outerCksumCtSite, outerCksumCallees, List.map_cons, List.map_nil,
      List.mem_singleton] at hl hr
    rw [hl, hr]
  abi_sound := by
    intro l hl
    simp only [outerCksumCtSite, outerCksumCallees, List.map_cons, List.map_nil,
      List.mem_singleton] at hl
    subst hl
    exact midCksum_satisfies_interface 128
  calleeContract := fun _ => outerCksumCalleeLeakContract
  callerDeclass  := DeclassificationPolicy.none
  callee_sound := by
    intro l hl
    simp only [outerCksumCtSite, outerCksumCallees, List.map_cons, List.map_nil,
      List.mem_singleton] at hl
    subst hl
    exact hCalleeCt
  call_sites_compatible := by
    intro pc rel next t lc _ hdec _ hat
    have hpc19 : pc = 19 ∧ t = ⟨0x03d0, 0x0000, false⟩ := by
      have h0 : decodeLinkedAt outerCksumImageChunks.flatten 0 = some (.base (.pushReg .rbx), 1) :=
        outerCksum_decode_prefix 0 _ trivial (by decide) rfl
      have h1 : decodeLinkedAt outerCksumImageChunks.flatten 1 = some (.base (.movRR .r8 .rdi), 4) :=
        outerCksum_decode_prefix 1 _ trivial (by decide) rfl
      have h4 : decodeLinkedAt outerCksumImageChunks.flatten 4 = some (.base (.movRR .r9 .rsi), 7) :=
        outerCksum_decode_prefix 4 _ trivial (by decide) rfl
      have h7 : decodeLinkedAt outerCksumImageChunks.flatten 7 = some (.base (.movRR .r10 .rdx), 10) :=
        outerCksum_decode_prefix 7 _ trivial (by decide) rfl
      have h10 : decodeLinkedAt outerCksumImageChunks.flatten 10 = some (.base (.movRR .rdi .r8), 13) :=
        outerCksum_decode_prefix 10 _ trivial (by decide) rfl
      have h13 : decodeLinkedAt outerCksumImageChunks.flatten 13 = some (.base (.movRR .rsi .r9), 16) :=
        outerCksum_decode_prefix 13 _ trivial (by decide) rfl
      have h16 : decodeLinkedAt outerCksumImageChunks.flatten 16 = some (.base (.movRR .rdx .r10), 19) :=
        outerCksum_decode_prefix 16 _ trivial (by decide) rfl
      have h24 : decodeLinkedAt outerCksumImageChunks.flatten 24 = some (.base (.movRR .r11 .rax), 27) :=
        outerCksum_decode_prefix 24 _ trivial (by decide) rfl
      have h27 : decodeLinkedAt outerCksumImageChunks.flatten 27 = some (.base (.movRR .rax .r11), 30) :=
        outerCksum_decode_prefix 27 _ trivial (by decide) rfl
      have h30 : decodeLinkedAt outerCksumImageChunks.flatten 30 = some (.base (.popReg .rbx), 31) :=
        outerCksum_decode_prefix 30 _ trivial (by decide) rfl
      have h31 : decodeLinkedAt outerCksumImageChunks.flatten 31 = some (.base .ret, 32) :=
        outerCksum_decode_prefix 31 _ trivial (by decide) rfl
      dsimp only [CtSite.atPc, outerCksumCtSite] at hat hdec
      rcases outerCksumCtInv_cases hat with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h0] at hdec; cases hdec
      · rw [h1] at hdec; cases hdec
      · rw [h4] at hdec; cases hdec
      · rw [h7] at hdec; cases hdec
      · rw [h10] at hdec; cases hdec
      · rw [h13] at hdec; cases hdec
      · rw [h16] at hdec; cases hdec
      · exact ⟨rfl, rfl⟩
      · rw [h24] at hdec; cases hdec
      · rw [h27] at hdec; cases hdec
      · rw [h30] at hdec; cases hdec
      · rw [h31] at hdec; cases hdec
    rw [hpc19.2, hCalleeCt.1]
    decide
  call_sites_declass_agree := by
    intro _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨fun _ _ h => by simp [DeclassificationPolicy.none, DeclassificationPolicy.isArgDeclassified] at h,
      trivial⟩

/-- Lift ANY `ExecRALinked` execution directly into an instruction-derived `ExecRALinkedCtLogged`
trace under any `calleeCtTrace` observer! -/
theorem execRALinked_to_ctLogged
    {image : List UInt8} {callees : List RALinkedCallee}
    {readable writable : List MemRange} {havoc : RAHavoc}
    (calleeCtTrace : RALinkedCallee → MemAbiInitState → List NobleCtLeakageByteSem.CtLeakEvent)
    {n : Nat} {s0 s1 : RALinkedState}
    (h : ExecRALinked image callees readable writable havoc n s0 s1) :
    ∃ tr, ExecRALinkedCtLogged image callees readable writable havoc calleeCtTrace n s0 s1 tr := by
  induction h with
  | refl st => exact ⟨[], .refl st⟩
  | step h1 _ ih =>
    obtain ⟨rest, hrest⟩ := ih
    cases h1 with
    | nonCall _ inst nextPc hrun hdec hstep =>
      exact ⟨_, .step (.nonCall _ _ inst nextPc hrun hdec hstep) hrest⟩
    | callRel32 rel32 nextPc targetOff lc fuel childPeak cPost
        hrun hdec halign htgt hmemLc hoff hbytes hchildDisj hchildPre hcallExec =>
      exact ⟨_, .step (.callRel32 _ rel32 nextPc targetOff lc fuel childPeak cPost
        hrun hdec halign htgt hmemLc hoff hbytes hchildDisj hchildPre hcallExec) hrest⟩

private theorem mkInitialRAState_ctTaintAgree
    {init1 init2 : MemAbiInitState} {stackLimit : Nat} {stk1 stk2 : Mem}
    (hrdi : init1.rdi = init2.rdi)
    (hrsi : init1.rsi = init2.rsi)
    (hrsp : init1.rsp0 = init2.rsp0) :
    CtTaintAgree outerCksumEntryTaint
      (mkInitialRAState init1 stackLimit stk1)
      (mkInitialRAState init2 stackLimit stk2) := by
  refine ⟨fun r hr => ?_, fun i hi hsp => by simp [outerCksumEntryTaint,
      NobleWholeProtocolCryptoByteProof.CtTaint.spillPub, hi] at hsp,
    fun hfl => by simp [outerCksumEntryTaint] at hfl⟩
  cases r with
  | rdi => exact hrdi
  | rsi => exact hrsi
  | rsp => exact hrsp
  | rax | rcx | rdx | rbx | rbp | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15 =>
    exfalso; revert hr; decide

/-- **End-to-End Theorem 3 (`e2e_linked_caller_inclusive_ct_spec_to_bytes`):**
Connects ALL THREE linked-system formal guarantees in one unbroken theorem:
1. Linked `CallLink` / `StoreWorldLinked` caller + byte-checked bridged `NobleRegionMachine`
   callee (`clPlacedCallee`, `clLinkedImage`) across `ExecCallLinkStrictFlags`, `ExecCallLink`,
   `ExecLinkedBinary`, `ExecLinkedBinaryResource` (exact inclusive count `7 + 4 = 11`),
   `ExecStoreWorldLinkedStrictFlags`, `ExecStoreWorldLinked`, AND fail-closed 1-bit byte-tamper
   rejection (`neg_cl_bridged_callee_byte_tamper_rejected`);
2. 2-level nested `outerCksum -> midCksum -> rfc1071_cksum_u8` caller on TWO public-equivalent
   valid inputs (`ckInit1, ckInit2`, agreeing on `rdi, rsi, rsp0`, with arbitrarily differing
   secret payload bytes in `mem0`, secret `rdx`, arbitrary `stk1, stk2 : Mem`, and arbitrary
   independent `havoc1, havoc2 : RAHavoc`) proving `X86_64InclusiveAccounting.ExecRALinkedInclusive`
   with `outerSteps = 12`, `outerNonCallInsns = 11`, exact inclusive upper bound
   `totalNativeInsns ≤ 11 + 1 + (11 + 1 + rfc1071LinearFuel ckInit1.rsi.toNat)`,
   strict undercount refutation (`12 < totalNativeInsns`), and `LinkedPost`; AND
3. **`NobleLeakageContract.composed_leakage_sound`** constant-time non-interference on the exact
   same `outerCksum` binary under ANY full `ObserverModel` `obs` whose `midCksum` callee satisfies
   `outerCksumCalleeLeakContract`: BOTH halting runs lift to `ExecRALinkedCtLogged` with
   IDENTICAL step counts (`12 = 12`) AND IDENTICAL complete microarchitectural leakage
   observations (`tr1 = tr2 ∧ obs.observeTrace tr1 = obs.observeTrace tr2`)! -/
theorem e2e_linked_caller_inclusive_ct_spec_to_bytes
    -- Part A: Linked `CallLink` / `StoreWorldLinked` caller + byte-checked bridged callee
    (clInit : MemAbiInitState) (clWritable : List MemRange)
    (clStk : Mem) (clHavoc : Nat → CallerSavedHavoc) (clStackLimit : Nat)
    (hClAlign : clInit.rsp0.toNat % 16 = 8)
    (hClLim : 32 ≤ clStackLimit)
    (hClPre : clCalleeContract.precond clInit.rdi clInit.rsi clInit.rdx clInit.rcx
      clInit.mem0 clInit.readable clWritable)
    -- Part B + C: 2-level nested `outerCksum -> midCksum -> rfc1071_cksum_u8` + CT non-interference
    (ckInit1 ckInit2 : MemAbiInitState) (ckWritable : List MemRange)
    (ckStackLimit : Nat) (ckStk1 ckStk2 : Mem) (ckHavoc1 ckHavoc2 : RAHavoc)
    (hCkReadableEq : ckInit1.readable = ckInit2.readable)
    (hCkRdiEq : ckInit1.rdi = ckInit2.rdi)
    (hCkRsiEq : ckInit1.rsi = ckInit2.rsi)
    (hCkRspEq : ckInit1.rsp0 = ckInit2.rsp0)
    (hCkAlign1 : ckInit1.rsp0.toNat % 16 = 8)
    (hCkStack : 32 ≤ ckStackLimit)
    (hCkDisj1 : StackMemDisjoint ckInit1.rsp0 ckStackLimit ckInit1.readable ckWritable)
    (hCkDisj2 : StackMemDisjoint ckInit2.rsp0 ckStackLimit ckInit2.readable ckWritable)
    (hCkPre1 : SWEntryPreSat outerCksumPre ckInit1 ckWritable)
    (hCkPre2 : SWEntryPreSat outerCksumPre ckInit2 ckWritable)
    (obs : ObserverModel)
    (hObsPc : obs.observeFetchPc = true)
    (hObsBr : obs.observeBranch = true)
    (hObsMem : obs.observeMemAddr = true)
    (hObsCall : obs.observeCalleeTrace = true)
    (hObsCallee : CalleeLeakageContractHolds obs (midCksumRACallee 128) outerCksumCalleeLeakContract) :
    let clLinkEnv := mkLinkEnv [clPlacedCallee.toLinkEntry]
    let clSt0 : StrictCallLinkState := ⟨initCallLinkState clInit clWritable clStackLimit clStk, none⟩
    let ckSite := outerCksumCtSite ckInit1.readable ckWritable obs
    let ckSt1 := mkInitialRAState ckInit1 ckStackLimit ckStk1
    let ckSt2 := mkInitialRAState ckInit2 ckStackLimit ckStk2
    -- 1. Linked `CallLink` + `StoreWorldLinked` caller + byte-checked bridged callee + tamper control
    CalleeTableCorresp clLinkedImage clLinkEnv [clPlacedCallee] ∧
    (execClBridgedCallee clCalleeBytesTampered clWritable 4 clInit = none ∧
     peakStackClBridgedCallee clCalleeBytesTampered clWritable 4 clInit = none) ∧
    (∃ clFin,
      ExecCallLinkStrictFlags clLinkedImage clLinkEnv clHavoc 7 clSt0 clFin ∧
      ExecCallLink clLinkedImage clLinkEnv clHavoc 7 clSt0.base clFin.base ∧
      ExecLinkedBinary clLinkedImage [clPlacedCallee] clHavoc 7 clSt0.base clFin.base ∧
      ExecLinkedBinaryResource clLinkedImage [clPlacedCallee] clHavoc 7 11 clSt0.base clFin.base ∧
      clFin.base.halted = true ∧
      clFin.base.rax = readU64 clInit.mem0 (clInit.rdi + clInit.rcx) + clInit.rcx + 2#64 ∧
      clFin.base.rsp = clInit.rsp0 + 8#64 ∧
      clFin.base.retPc = clInit.retAddr) ∧
    (∃ clSwFin,
      ExecStoreWorldLinkedStrictFlags clLinkedImage [clPlacedCallee] clHavoc 7 clSt0 clSwFin ∧
      ExecStoreWorldLinked clLinkedImage [clPlacedCallee] clHavoc 7 clSt0.base clSwFin.base ∧
      clSwFin.base.halted = true ∧
      clSwFin.base.rax = readU64 clInit.mem0 (clInit.rdi + clInit.rcx) + clInit.rcx + 2#64) ∧
    -- 2. 2-level nested `outerCksum -> midCksum -> rfc1071_cksum_u8` inclusive accounting + CT non-interference
    ckSite.Checked ∧
    ∃ (tot1 tot2 : Nat) (cs1 cs2 : List ExecutedCallSite) (post1 post2 : RALinkedState)
      (tr1 tr2 : List NobleCtLeakageByteSem.CtLeakEvent),
      ExecRALinkedInclusive outerCksumImageChunks.flatten outerCksumCallees
        ckInit1.readable ckWritable ckHavoc1 12 tot1 wrapperNonCallInsns cs1 ckSt1 post1 ∧
      ExecRALinkedInclusive outerCksumImageChunks.flatten outerCksumCallees
        ckInit2.readable ckWritable ckHavoc2 12 tot2 wrapperNonCallInsns cs2 ckSt2 post2 ∧
      tot1 ≤ wrapperNonCallInsns + 1 + (wrapperNonCallInsns + 1 + X86_64CksumSem.rfc1071LinearFuel ckInit1.rsi.toNat) ∧
      tot2 ≤ wrapperNonCallInsns + 1 + (wrapperNonCallInsns + 1 + X86_64CksumSem.rfc1071LinearFuel ckInit2.rsi.toNat) ∧
      12 < tot1 ∧
      12 < tot2 ∧
      LinkedPost outerCksumProg outerCksumPlan (outerCksumCallees.map InclusiveCallee.callee)
        ckInit1 ckWritable ckStackLimit post1 ∧
      LinkedPost outerCksumProg outerCksumPlan (outerCksumCallees.map InclusiveCallee.callee)
        ckInit2 ckWritable ckStackLimit post2 ∧
      ckSite.Run ckHavoc1 12 ckSt1 post1 tr1 ∧
      ckSite.Run ckHavoc2 12 ckSt2 post2 tr2 ∧
      tr1 = tr2 ∧
      obs.observeTrace tr1 = obs.observeTrace tr2 := by
  intro clLinkEnv clSt0 ckSite ckSt1 ckSt2
  -- Part 1: CallLink + StoreWorldLinked + tamper control
  obtain ⟨_, hct, clFin, hclS, hclB, hclLB, hclLBR, hclHalt, hclRax, _, _, _, _, _, _, hclRsp, hclRet, _, _⟩ :=
    bridge_calllink_inst clInit clWritable clStk clHavoc clStackLimit hClAlign hClLim hClPre
  obtain ⟨clSwFin, hswS, hswB, hswHalt, hswRax, _, _, _, _⟩ :=
    clLinked_exec_storeworld_linked clInit clWritable clStk clHavoc clStackLimit hClAlign hClLim hClPre
  obtain ⟨_, _, htampExec, htampPeak⟩ :=
    neg_cl_bridged_callee_byte_tamper_rejected clWritable 4 clInit
  -- Part 2: 2-level nested `outerCksum -> midCksum -> rfc1071_cksum_u8` inclusive accounting
  have hCkAlign2 : ckInit2.rsp0.toNat % 16 = 8 := hCkRspEq ▸ hCkAlign1
  obtain ⟨o1, tot1, nc1, cs1, post1, hinc1, ho1, hnc1, htot1, hpost1⟩ :=
    nested_caller_inclusive_bound ckInit1 ckWritable ckStackLimit ckStk1 ckHavoc1
      hCkAlign1 hCkStack hCkDisj1 hCkPre1
  obtain ⟨o2, tot2, nc2, cs2, post2, hinc2, ho2, hnc2, htot2, hpost2⟩ :=
    nested_caller_inclusive_bound ckInit2 ckWritable ckStackLimit ckStk2 ckHavoc2
      hCkAlign2 hCkStack hCkDisj2 hCkPre2
  subst ho1 ho2 hnc1 hnc2
  -- Prove `12 < tot1` and `12 < tot2` directly from `execRALinkedInclusive_exact_decomposition`
  have hlt1 : 12 < tot1 := by
    obtain ⟨ho, _, _, hret⟩ := X86_64InclusiveAccounting.execRALinkedInclusive_exact_decomposition hinc1
    cases cs1 with
    | nil => simp [wrapperNonCallInsns] at ho
    | cons c rest =>
      apply X86_64InclusiveAccounting.neg_outer_steps_undercounts_nested_call hinc1
      refine ⟨c, List.mem_cons_self .., ?_⟩
      have hr := hret c (List.mem_cons_self ..)
      unfold X86_64InclusiveAccounting.retInstructionCost at hr; omega
  have hlt2 : 12 < tot2 := by
    obtain ⟨ho, _, _, hret⟩ := X86_64InclusiveAccounting.execRALinkedInclusive_exact_decomposition hinc2
    cases cs2 with
    | nil => simp [wrapperNonCallInsns] at ho
    | cons c rest =>
      apply X86_64InclusiveAccounting.neg_outer_steps_undercounts_nested_call hinc2
      refine ⟨c, List.mem_cons_self .., ?_⟩
      have hr := hret c (List.mem_cons_self ..)
      unfold X86_64InclusiveAccounting.retInstructionCost at hr; omega
  -- Part 3: Lift both runs to `ExecRALinkedCtLogged` & apply `NobleLeakageContract.composed_leakage_sound`
  have hexRA1 := X86_64InclusiveAccounting.execRALinkedInclusive_erase hinc1
  have hexRA2 := X86_64InclusiveAccounting.execRALinkedInclusive_erase hinc2
  rw [← hCkReadableEq] at hexRA2
  obtain ⟨tr1, htr1⟩ := execRALinked_to_ctLogged obs.calleeTrace hexRA1
  obtain ⟨tr2, htr2⟩ := execRALinked_to_ctLogged obs.calleeTrace hexRA2
  have hChecked := outerCksumCtSite_checked ckInit1.readable ckWritable obs
  have hEnv := outerCksumLeakageEnv ckInit1.readable ckWritable obs
    hObsPc hObsBr hObsMem hObsCall hObsCallee
  have hSafe1 : ckSite.Safe false ckHavoc1 ckSt1 :=
    outerCksumCtSite_safe ckInit1.readable ckWritable obs false ckHavoc1 ckSt1
  have hSafe2 : ckSite.Safe false ckHavoc2 ckSt2 :=
    outerCksumCtSite_safe ckInit1.readable ckWritable obs false ckHavoc2 ckSt2
  have hAgree := mkInitialRAState_ctTaintAgree (stackLimit := ckStackLimit)
    (stk1 := ckStk1) (stk2 := ckStk2) hCkRdiEq hCkRsiEq hCkRspEq
  obtain ⟨_, htrEq, hobsEq⟩ :=
    composed_leakage_sound hChecked hEnv hSafe1 hSafe2 rfl rfl rfl rfl hAgree
      htr1 htr2 hpost1.1 hpost2.1
  exact ⟨hct, ⟨htampExec, htampPeak⟩,
    ⟨clFin, hclS, hclB, hclLB, hclLBR, hclHalt, hclRax, hclRsp, hclRet⟩,
    ⟨clSwFin, hswS, hswB, hswHalt, hswRax⟩,
    hChecked, tot1, tot2, cs1, cs2, post1, post2, tr1, tr2,
    hinc1, hinc2, htot1, htot2, hlt1, hlt2, hpost1, hpost2, htr1, htr2, htrEq, hobsEq⟩

/-- Two concrete public-equivalent `MemAbiInitState` witnesses for `outerCksum`:
identical public `(rdi = 0x2000, rsi = 4, rsp0 = 0x8008, readable = [(0x2000, 16)])`,
strictly differing secret payload bytes (`0xAA` vs `0x55`) and secret seed `rdx` (`0` vs `0x1234`)! -/
def cksumWitnessInit1 : MemAbiInitState := {
  rdi := 0x2000#64, rsi := 4#64, rdx := 0#64, rcx := 0#64,
  rax0 := 0#64, rbx0 := 0x1111#64, rbp0 := 0x2222#64,
  r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
  r12_0 := 0x3333#64, r13_0 := 0x4444#64, r14_0 := 0x5555#64, r15_0 := 0x6666#64,
  zf0 := none, sf0 := none, of0 := none, cf0 := none,
  rsp0 := 0x8008#64, retAddr := 0xdeadbeef#64,
  mem0 := fun _ => 0xAA,
  readable := [(0x2000#64, 16#64)]
}

def cksumWitnessInit2 : MemAbiInitState :=
  { cksumWitnessInit1 with rdx := 0x1234#64, mem0 := fun _ => 0x55 }

private theorem cksumWitness_disj :
    StackMemDisjoint cksumWitnessInit1.rsp0 32 cksumWitnessInit1.readable [] := by
  refine ⟨by decide, by decide, by decide, ?_, fun _ h => by cases h⟩
  intro r hr
  simp only [cksumWitnessInit1, List.mem_singleton] at hr
  subst hr
  exact ⟨by decide, by decide⟩

private theorem cksumWitness_pre1 :
    SWEntryPreSat outerCksumPre cksumWitnessInit1 [] := by
  refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), ?_, (fun _ h => by cases h), ?_⟩
  · intro s hs
    simp only [outerCksumPre, List.mem_singleton] at hs; subst hs
    refine ⟨by decide, by decide, ?_⟩
    refine ⟨by unfold cksumWitnessInit1 X86_64CallLinkSem.argAt4 NobleMemSem.noWrapB; decide,
      Or.inr (by unfold cksumWitnessInit1 X86_64CallLinkSem.argAt4 inAnyRangeSpanB inRangeSpanB; decide)⟩
  · intro b hb
    simp only [outerCksumPre, List.mem_singleton] at hb; subst hb
    exact ⟨by decide, by decide⟩

private theorem cksumWitness_pre2 :
    SWEntryPreSat outerCksumPre cksumWitnessInit2 [] := by
  refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), ?_, (fun _ h => by cases h), ?_⟩
  · intro s hs
    simp only [outerCksumPre, List.mem_singleton] at hs; subst hs
    refine ⟨by decide, by decide, ?_⟩
    refine ⟨by unfold cksumWitnessInit2 cksumWitnessInit1 X86_64CallLinkSem.argAt4 NobleMemSem.noWrapB; decide,
      Or.inr (by unfold cksumWitnessInit2 cksumWitnessInit1 X86_64CallLinkSem.argAt4 inAnyRangeSpanB inRangeSpanB; decide)⟩
  · intro b hb
    simp only [outerCksumPre, List.mem_singleton] at hb; subst hb
    exact ⟨by decide, by decide⟩

/-- **Constructive Non-Vacuity Witness (`e2e_linked_nonvacuous`):**
For arbitrary initial stack memories `(clStk ckStk1 ckStk2 : Mem)` and arbitrary independent
havoc schedules `(clHavoc, ckHavoc1, ckHavoc2)`, constructively instantiates
`e2e_linked_caller_inclusive_ct_spec_to_bytes` on `clWitnessInit` + secret-differing
`(cksumWitnessInit1, cksumWitnessInit2)` under `outerCksumFullObserver`! -/
theorem e2e_linked_nonvacuous
    (clStk ckStk1 ckStk2 : Mem) (clHavoc : Nat → CallerSavedHavoc) (ckHavoc1 ckHavoc2 : RAHavoc) :
    let clLinkEnv := mkLinkEnv [clPlacedCallee.toLinkEntry]
    let clSt0 : StrictCallLinkState := ⟨initCallLinkState clWitnessInit clWitnessWritable 32 clStk, none⟩
    let ckSite := outerCksumCtSite cksumWitnessInit1.readable [] outerCksumFullObserver
    let ckSt1 := mkInitialRAState cksumWitnessInit1 32 ckStk1
    let ckSt2 := mkInitialRAState cksumWitnessInit2 32 ckStk2
    cksumWitnessInit1.mem0 0x2000#64 ≠ cksumWitnessInit2.mem0 0x2000#64 ∧
    cksumWitnessInit1.rdx ≠ cksumWitnessInit2.rdx ∧
    CalleeTableCorresp clLinkedImage clLinkEnv [clPlacedCallee] ∧
    (∃ clFin : StrictCallLinkState,
      ExecLinkedBinaryResource clLinkedImage [clPlacedCallee] clHavoc 7 11 clSt0.base clFin.base ∧
      clFin.base.halted = true ∧ clFin.base.rax = 0x1a#64) ∧
    (∃ clSwFin,
      ExecStoreWorldLinkedStrictFlags clLinkedImage [clPlacedCallee] clHavoc 7 clSt0 clSwFin ∧
      clSwFin.base.halted = true ∧ clSwFin.base.rax = 0x1a#64) ∧
    ckSite.Checked ∧
    ∃ (tot1 tot2 : Nat) (cs1 cs2 : List ExecutedCallSite) (post1 post2 : RALinkedState)
      (tr1 tr2 : List NobleCtLeakageByteSem.CtLeakEvent),
      ExecRALinkedInclusive outerCksumImageChunks.flatten outerCksumCallees
        cksumWitnessInit1.readable [] ckHavoc1 12 tot1 wrapperNonCallInsns cs1 ckSt1 post1 ∧
      ExecRALinkedInclusive outerCksumImageChunks.flatten outerCksumCallees
        cksumWitnessInit2.readable [] ckHavoc2 12 tot2 wrapperNonCallInsns cs2 ckSt2 post2 ∧
      12 < tot1 ∧ 12 < tot2 ∧
      ckSite.Run ckHavoc1 12 ckSt1 post1 tr1 ∧
      ckSite.Run ckHavoc2 12 ckSt2 post2 tr2 ∧
      tr1 = tr2 ∧
      outerCksumFullObserver.observeTrace tr1 = outerCksumFullObserver.observeTrace tr2 := by
  intro clLinkEnv clSt0 ckSite ckSt1 ckSt2
  have hclAlign : clWitnessInit.rsp0.toNat % 16 = 8 := by decide
  have hclPre : clCalleeContract.precond clWitnessInit.rdi clWitnessInit.rsi clWitnessInit.rdx
      clWitnessInit.rcx clWitnessInit.mem0 clWitnessInit.readable clWitnessWritable := by
    refine ⟨?_, ?_⟩
    · unfold clWitnessInit inAnyRangeSpanB inRangeSpanB; decide
    · unfold clWitnessInit; decide
  obtain ⟨hct, _, ⟨clFin, _, _, _, hclLBR, hclHalt, hclRax, _, _⟩,
    ⟨clSwFin, hswS, _, hswHalt, hswRax⟩, hChecked,
    tot1, tot2, cs1, cs2, post1, post2, tr1, tr2,
    hinc1, hinc2, _, _, hlt1, hlt2, _, _, htr1, htr2, htrEq, hobsEq⟩ :=
    e2e_linked_caller_inclusive_ct_spec_to_bytes
      clWitnessInit clWitnessWritable clStk clHavoc 32 hclAlign (Nat.le_refl 32) hclPre
      cksumWitnessInit1 cksumWitnessInit2 [] 32 ckStk1 ckStk2 ckHavoc1 ckHavoc2
      rfl rfl rfl rfl (by decide) (Nat.le_refl 32)
      cksumWitness_disj cksumWitness_disj cksumWitness_pre1 cksumWitness_pre2
      outerCksumFullObserver rfl rfl rfl rfl outerCksumFullObserver_holds
  have hraxVal : readU64 clWitnessInit.mem0 (clWitnessInit.rdi + clWitnessInit.rcx) + clWitnessInit.rcx + 2#64 = 0x1a#64 := by
    unfold clWitnessInit readU64; decide
  have hmemDiff : cksumWitnessInit1.mem0 0x2000#64 ≠ cksumWitnessInit2.mem0 0x2000#64 := by
    unfold cksumWitnessInit1 cksumWitnessInit2; decide
  have hrdxDiff : cksumWitnessInit1.rdx ≠ cksumWitnessInit2.rdx := by
    unfold cksumWitnessInit1 cksumWitnessInit2; decide
  exact ⟨hmemDiff, hrdxDiff, hct,
    ⟨clFin, hclLBR, hclHalt, hclRax.trans hraxVal⟩,
    ⟨clSwFin, hswS, hswHalt, hswRax.trans hraxVal⟩,
    hChecked, tot1, tot2, cs1, cs2, post1, post2, tr1, tr2,
    hinc1, hinc2, hlt1, hlt2, htr1, htr2, htrEq, hobsEq⟩

end NobleE2ESpecToBytes
