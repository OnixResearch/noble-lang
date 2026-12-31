import X86_64MemSem

/-!
# NobleCanonicalX86Sem — Unified Canonical x86-64 System V ABI Semantics & Bridge

Unifies Noble's previously fragmented x86-64 execution semantics into ONE canonical,
lightweight, reusable module built strictly over `X86_64MemSem`:

1. **Hoisted Unified-Stack Semantics (`execUnifiedInstr`, `execUnifiedLoop`,
   `execUnifiedLoopWithPeak`, `execUnifiedMemAbi`, `execUnifiedMemAbiWithPeak`):**
   - Replaces the locally duplicated `execUnifiedMemAbi` definitions from
     `FleetX86_64ByteProof.lean` and `NobleAdler32ScalarSwarByteProof.lean`.
   - Requires an explicit, universally quantified `(stackMem0 : Mem)` parameter (ZERO
     `emptyMem` defaults, preserving Never-Regress Invariant 17).
   - Tracks dynamic peak stack usage (`peakStack ≤ 4096`) across both `push`/`pop` and
     `sub $N, %rsp` / `add $N, %rsp`.
2. **Direct Simulation into `X86_64MemSem.execMemInstr` (`canonical_abi_agrees_with_execMemInstr`):**
   - Proves that for every decoded image without `push`/`pop`, `execUnifiedMemAbi` agrees
     identically with `(X86_64MemSem.execX86MemAbiWithStack ...).map Prod.fst` for ALL
     `writable`, `fuel`, `init`, and arbitrary `(stackMem0 : Mem)`.
3. **Universal Leaf Stack & Frame Invariants (`canonical_abi_leaf_stack_invariant`,
   `canonical_abi_preserves_callee_saved_and_frame`):**
   - Proves universally over ALL x86-64 byte images that any clean return satisfies
     `post.rsp = init.rsp0 + 8#64`, `post.retPc = init.retAddr`, `peakStack ≤ 4096`, and
     `memFramePreserved init.mem0 post.mem writable`.
   - Proves universally that any decoded image passing `progPreservesCalleeSaved` preserves
     all 6 System V callee-saved registers (`rbx`, `rbp`, `r12`, `r13`, `r14`, `r15`) bit-for-bit
     alongside caller-memory frame preservation and balanced stack/return address.
4. **Canonical Call-Contract View (`CanonicalRegion`, `CanonicalCallContract`):**
   - Bridges the `NobleRegionMachine` region-based call contract view directly into
     `X86_64MemSem`'s `readable`/`writable` `MemRange` model and proves read-only region
     preservation (`canonical_call_contract_readonly_preserved`).
5. **Canonical SQLite Flag & Condition Bridge (`SqlCondView`, `SqlFlagsView`):**
   - Unifies the `stepX86Sql` 64-bit `UInt64` flag/condition model directly with
     `X86_64MemSem.{subFlags, addFlags, logicFlags, evalCond}` across all `2^128` pairs.
6. **Fail-Closed Negative Controls & Positive Witness:**
   - `neg_canonical_abi_clobber_refuted`: concrete `add rbx, 1; ret` image is rejected by
     `progPreservesCalleeSaved` and provably clobbers `rbx` for every `init` and `stackMem0`.
   - `neg_canonical_abi_rsp_drift_refuted`: concrete `sub rsp, 16; ret` image decodes cleanly
     yet fails closed (`= none`) for every `writable`, `fuel`, `init`, and `stackMem0`.
   - `pos_canonical_abi_leaf_add_verified`: concrete `lea rax, [rdi + rsi]; ret` image agrees
     with `X86_64MemSem.execX86MemAbiWithStack`, computes `rdi + rsi`, and preserves all
     callee-saved registers, frame memory, and `rsp = rsp0 + 8`.

Pure Lean 4.35 (`0 sorry`, `0 admit`, `0 axiom`, `0 partial`, `0 native_decide`, `0 bv_decide`,
`#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`).
-/

set_option autoImplicit false

namespace NobleCanonicalX86Sem

open NobleMemSem (Mem memFramePreserved MemRange writeU64 readU64 inAnyRangeSpanB
  memFramePreserved_refl memFramePreserved_trans)
open X86_64MemSem (
  Reg Reg8 OpSize AluOp ShiftSize ShiftOp ShiftCount CondCode MemAddr
  X86MemInstr DecodedMemInstr Flags MemAbiInitState MemAbiPostState MemState
  getReg64 setReg64 setReg32 setReg16 setReg8
  readMem8Checked readMem16Checked readMem32Checked readMem64Checked
  writeMem8Checked writeMem16Checked writeMem32Checked writeMem64Checked
  evalCond addFlags subFlags logicFlags execMemInstr
  decodeProgram findInstr initMemStateFromAbiWithStack
  execMemLoop execMemLoopWithPeakAux_fst_eq_execMemLoop
  execX86MemAbiWithStack execMemInstr_frame_preserved)

/-! ============================================================================
    SECTION 1: Hoisted Unified-Stack Canonical x86-64 Semantics
    ============================================================================ -/

/-- Execute one `X86_64MemSem.X86MemInstr` using a unified contiguous local stack frame
    `[rsp0 - stackAlloc, rsp0)` for both `push`/`pop` and `sub $N, %rsp` / `add $N, %rsp`.
    Every non-`push`/`pop` instruction delegates directly to `X86_64MemSem.execMemInstr`. -/
@[simp] def execUnifiedInstr (st : MemState) (ins : X86MemInstr) : Option MemState :=
  match ins with
  | .push src =>
      if !st.rspDirty && st.stack.isEmpty && Nat.ble (st.stackAlloc + 8) 4096 then
        let newRsp := st.rsp - 8#64
        some { st with
          rsp        := newRsp
          stackMem   := writeU64 st.stackMem newRsp (getReg64 st src)
          stackAlloc := st.stackAlloc + 8 }
      else none
  | .pop dst =>
      if !st.rspDirty && st.stack.isEmpty && Nat.ble 8 st.stackAlloc then
        let v := readU64 st.stackMem st.rsp
        let st1 := { st with rsp := st.rsp + 8#64, stackAlloc := st.stackAlloc - 8 }
        some (setReg64 st1 dst v)
      else none
  | other => execMemInstr st other

/-- Fuel-bounded execution loop over `X86_64MemSem.decodeProgram` using `execUnifiedInstr`. -/
def execUnifiedLoop :
    Nat → List DecodedMemInstr → Nat → BitVec 64 → MemState → Option MemAbiPostState
  | 0, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, st =>
      match findInstr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret =>
              if !st.rspDirty && st.stack.isEmpty && st.stackAlloc == 0 && !st.fault then
                some { rax := st.rax, rbx := st.rbx, rbp := st.rbp,
                       r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                       rsp := st.rsp + 8#64, retPc := retAddr, flags := st.flags, mem := st.mem }
              else none
          | .jmp tgt =>
              execUnifiedLoop fuel prog tgt retAddr st
          | .jcc cc tgt =>
              match evalCond cc st.flags with
              | some true  => execUnifiedLoop fuel prog tgt retAddr st
              | some false => execUnifiedLoop fuel prog di.nextPc retAddr st
              | none       => none
          | ins =>
              match execUnifiedInstr st ins with
              | none     => none
              | some st' => execUnifiedLoop fuel prog di.nextPc retAddr st'

/-- Peak-stack-tracking unified execution loop recording `Nat.max` of `st.stackAlloc` at every step. -/
def execUnifiedLoopWithPeak :
    Nat → List DecodedMemInstr → Nat → BitVec 64 → MemState → Nat → Option (MemAbiPostState × Nat)
  | 0, _, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, st, curPeak =>
      match findInstr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret =>
              if !st.rspDirty && st.stack.isEmpty && st.stackAlloc == 0 && !st.fault then
                some ({ rax := st.rax, rbx := st.rbx, rbp := st.rbp,
                        r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                        rsp := st.rsp + 8#64, retPc := retAddr, flags := st.flags, mem := st.mem },
                      curPeak)
              else none
          | .jmp tgt =>
              execUnifiedLoopWithPeak fuel prog tgt retAddr st curPeak
          | .jcc cc tgt =>
              match evalCond cc st.flags with
              | some true  => execUnifiedLoopWithPeak fuel prog tgt retAddr st curPeak
              | some false => execUnifiedLoopWithPeak fuel prog di.nextPc retAddr st curPeak
              | none       => none
          | ins =>
              match execUnifiedInstr st ins with
              | none     => none
              | some st' =>
                  execUnifiedLoopWithPeak fuel prog di.nextPc retAddr st'
                    (Nat.max curPeak st'.stackAlloc)

/-- Canonical System V AMD64 machine-byte entry point over `X86_64MemSem.decodeProgram`.
    Requires explicit `(stackMem0 : Mem)` — zero `emptyMem` defaults. -/
def execUnifiedMemAbi (bs : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) (stackMem0 : Mem) : Option MemAbiPostState :=
  match decodeProgram bs with
  | none      => none
  | some prog =>
      execUnifiedLoop fuel prog 0 init.retAddr (initMemStateFromAbiWithStack writable stackMem0 init)

/-- Peak-stack-tracking canonical System V AMD64 entry point with required `(stackMem0 : Mem)`. -/
def execUnifiedMemAbiWithPeak (bs : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) (stackMem0 : Mem) : Option (MemAbiPostState × Nat) :=
  match decodeProgram bs with
  | none      => none
  | some prog =>
      execUnifiedLoopWithPeak fuel prog 0 init.retAddr
        (initMemStateFromAbiWithStack writable stackMem0 init) 0

/-- Exact functional projection: `execUnifiedLoopWithPeak` produces the exact same post-state
    (or `none`) as `execUnifiedLoop`. -/
theorem execUnifiedLoopWithPeak_fst_eq_loop (prog : List DecodedMemInstr) (retAddr : BitVec 64) :
    ∀ (fuel pc : Nat) (st : MemState) (curPeak : Nat),
      (execUnifiedLoopWithPeak fuel prog pc retAddr st curPeak).map Prod.fst =
      execUnifiedLoop fuel prog pc retAddr st := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ f ih =>
      intro pc st curPeak
      unfold execUnifiedLoopWithPeak execUnifiedLoop
      cases findInstr prog pc with
      | none => rfl
      | some di =>
          dsimp only
          split
          · split <;> rfl
          · exact ih _ st curPeak
          · cases evalCond _ st.flags with
            | none => rfl
            | some b =>
                cases b
                · exact ih di.nextPc st curPeak
                · exact ih _ st curPeak
          · cases execUnifiedInstr st _ with
            | none => rfl
            | some st' => exact ih di.nextPc st' (Nat.max curPeak st'.stackAlloc)

theorem execUnifiedMemAbiWithPeak_fst_eq (bs : List UInt8) (writable : List MemRange)
    (fuel : Nat) (init : MemAbiInitState) (stackMem0 : Mem) :
    (execUnifiedMemAbiWithPeak bs writable fuel init stackMem0).map Prod.fst =
    execUnifiedMemAbi bs writable fuel init stackMem0 := by
  unfold execUnifiedMemAbiWithPeak execUnifiedMemAbi
  cases decodeProgram bs with
  | none => rfl
  | some prog =>
      exact execUnifiedLoopWithPeak_fst_eq_loop prog init.retAddr fuel 0
        (initMemStateFromAbiWithStack writable stackMem0 init) 0

/-- Fuel monotonicity for `execUnifiedLoop`. -/
private theorem execUnifiedLoop_fuel_mono (prog : List DecodedMemInstr) (retAddr : BitVec 64) :
    ∀ (f1 f2 : Nat), f1 ≤ f2 → ∀ (pc : Nat) (st : MemState) (post : MemAbiPostState),
      execUnifiedLoop f1 prog pc retAddr st = some post →
      execUnifiedLoop f2 prog pc retAddr st = some post := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ h; cases h
  | succ f1 ih =>
      intro f2 hle pc st post h
      cases f2 with
      | zero => omega
      | succ f2 =>
          have hle' : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
          unfold execUnifiedLoop at h ⊢
          cases hfind : findInstr prog pc with
          | none => rw [hfind] at h; cases h
          | some di =>
              rw [hfind] at h
              dsimp only at h ⊢
              split at h
              · exact h
              · exact ih f2 hle' _ st post h
              · cases hcc : evalCond _ st.flags with
                | none => rw [hcc] at h; cases h
                | some b =>
                    rw [hcc] at h
                    cases b
                    · exact ih f2 hle' di.nextPc st post h
                    · exact ih f2 hle' _ st post h
              · cases hstep : execUnifiedInstr st _ with
                | none => rw [hstep] at h; cases h
                | some st' =>
                    rw [hstep] at h
                    exact ih f2 hle' di.nextPc st' post h

/-- Fuel monotonicity for `execUnifiedMemAbi`. -/
theorem execUnifiedMemAbi_fuel_mono (bs : List UInt8) (writable : List MemRange)
    (f1 f2 : Nat) (hle : f1 ≤ f2) (init : MemAbiInitState) (stackMem0 : Mem)
    (post : MemAbiPostState)
    (h : execUnifiedMemAbi bs writable f1 init stackMem0 = some post) :
    execUnifiedMemAbi bs writable f2 init stackMem0 = some post := by
  unfold execUnifiedMemAbi at h ⊢
  cases hdec : decodeProgram bs with
  | none => rw [hdec] at h; cases h
  | some prog =>
      rw [hdec] at h
      exact execUnifiedLoop_fuel_mono prog init.retAddr f1 f2 hle 0 _ post h

/-! ============================================================================
    SECTION 2: Universal Caller-Memory Frame Preservation
    ============================================================================ -/

private theorem execUnifiedInstr_mem_frame (st st' : MemState) (ins : X86MemInstr)
    (h : execUnifiedInstr st ins = some st') :
    memFramePreserved st.mem st'.mem st.writable ∧ st'.writable = st.writable := by
  unfold execUnifiedInstr at h
  split at h
  · split at h
    · cases h; exact ⟨memFramePreserved_refl _ _, rfl⟩
    · cases h
  · split at h
    · cases h
      rename_i dst _
      exact ⟨fun _ _ => by cases dst <;> rfl, by cases dst <;> rfl⟩
    · cases h
  · exact execMemInstr_frame_preserved st st' _ h

private theorem execUnifiedLoop_frame_aux (prog : List DecodedMemInstr) (retAddr : BitVec 64) :
    ∀ (fuel pc : Nat) (st : MemState) (post : MemAbiPostState),
      execUnifiedLoop fuel prog pc retAddr st = some post →
      memFramePreserved st.mem post.mem st.writable := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ f ih =>
      intro pc st post h
      unfold execUnifiedLoop at h
      cases hfind : findInstr prog pc with
      | none => rw [hfind] at h; cases h
      | some di =>
          rw [hfind] at h; dsimp only at h
          split at h
          · split at h
            · cases h; exact memFramePreserved_refl _ _
            · cases h
          · exact ih _ st post h
          · split at h
            · exact ih _ st post h
            · exact ih _ st post h
            · cases h
          · cases hstep : execUnifiedInstr st _ with
            | none => rw [hstep] at h; cases h
            | some st' =>
                rw [hstep] at h
                have ⟨hfr1, hwr⟩ := execUnifiedInstr_mem_frame st st' _ hstep
                have hfr2 := ih di.nextPc st' post h
                rw [hwr] at hfr2
                exact memFramePreserved_trans hfr1 hfr2

/-- Universal caller-memory frame preservation for `execUnifiedMemAbi`:
    every address outside `writable` is preserved bit-for-bit. -/
theorem execUnifiedMemAbi_frame_preserved (bs : List UInt8) (writable : List MemRange)
    (fuel : Nat) (init : MemAbiInitState) (stackMem0 : Mem) (post : MemAbiPostState)
    (h : execUnifiedMemAbi bs writable fuel init stackMem0 = some post) :
    memFramePreserved init.mem0 post.mem writable := by
  unfold execUnifiedMemAbi at h
  cases hdec : decodeProgram bs with
  | none => rw [hdec] at h; cases h
  | some prog =>
      rw [hdec] at h
      exact execUnifiedLoop_frame_aux prog init.retAddr fuel 0 _ post h

/-! ============================================================================
    SECTION 3: Direct Simulation into `X86_64MemSem.execMemInstr`
    ============================================================================ -/

/-- True iff `ins` is `.push _` or `.pop _`. -/
def isPushOrPop : X86MemInstr → Bool
  | .push _ => true
  | .pop _  => true
  | _       => false

/-- True iff every decoded instruction in `prog` is neither `.push _` nor `.pop _`. -/
def progNoPushPop (prog : List DecodedMemInstr) : Bool :=
  prog.all (fun di => !isPushOrPop di.instr)

private theorem findInstr_all_prop (prog : List DecodedMemInstr) (p : DecodedMemInstr → Bool)
    (hall : prog.all p = true) (pc : Nat) (di : DecodedMemInstr)
    (hfind : findInstr prog pc = some di) : p di = true := by
  induction prog with
  | nil => cases hfind
  | cons d rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      unfold findInstr at hfind
      cases hbeq : Nat.beq d.offset pc with
      | true =>
          rw [hbeq] at hfind
          cases hfind
          exact hall.1
      | false =>
          rw [hbeq] at hfind
          exact ih hall.2 hfind

/-- Single-step agreement: for every non-`push`/non-`pop` instruction, `execUnifiedInstr`
    equals `X86_64MemSem.execMemInstr` definitionally. -/
theorem execUnifiedInstr_eq_execMemInstr_of_non_push_pop (st : MemState) (ins : X86MemInstr)
    (hno : isPushOrPop ins = false) :
    execUnifiedInstr st ins = execMemInstr st ins := by
  cases ins <;> first | rfl | (simp [isPushOrPop] at hno)

private theorem ret_branch_unified_eq_mem (retAddr : BitVec 64) (st : MemState) :
    (if !st.rspDirty && st.stack.isEmpty && st.stackAlloc == 0 && !st.fault then
      some ({ rax := st.rax, rbx := st.rbx, rbp := st.rbp,
              r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
              rsp := st.rsp + 8#64, retPc := retAddr, flags := st.flags, mem := st.mem }
            : MemAbiPostState)
     else none) =
    (match st.rspDirty, st.stack, st.stackAlloc with
     | false, [], 0 =>
         cond st.fault none
           (some { rax := st.rax, rbx := st.rbx, rbp := st.rbp,
                   r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                   rsp := st.rsp + 8#64, retPc := retAddr, flags := st.flags, mem := st.mem })
     | _, _, _ => none) := by
  cases st.rspDirty <;> cases st.stack <;> cases st.stackAlloc <;> cases st.fault <;> rfl

/-- Loop simulation: for any decoded program without `push`/`pop`, `execUnifiedLoop`
    equals `X86_64MemSem.execMemLoop` identically for every fuel, pc, and state. -/
theorem execUnifiedLoop_eq_execMemLoop_of_no_push_pop
    (prog : List DecodedMemInstr) (hno : progNoPushPop prog = true) (retAddr : BitVec 64) :
    ∀ (fuel pc : Nat) (st : MemState),
      execUnifiedLoop fuel prog pc retAddr st = execMemLoop fuel prog pc retAddr st := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ f ih =>
      intro pc st
      unfold execUnifiedLoop execMemLoop
      cases hfind : findInstr prog pc with
      | none => rfl
      | some di =>
          dsimp only
          have hdi : isPushOrPop di.instr = false := by
            have h1 := findInstr_all_prop prog (fun d => !isPushOrPop d.instr) hno pc di hfind
            cases hpp : isPushOrPop di.instr <;> simp_all
          split
          · rename_i heq
            rw [heq]
            exact ret_branch_unified_eq_mem retAddr st
          · rename_i tgt heq
            rw [heq]
            exact ih tgt st
          · rename_i cc tgt heq
            rw [heq]
            dsimp only
            cases evalCond cc st.flags with
            | none => rfl
            | some b =>
                cases b
                · exact ih di.nextPc st
                · exact ih tgt st
          · rename_i ins hneRet hneJmp hneJcc
            have hmem :
                (match di.instr with
                 | .ret =>
                     match st.rspDirty, st.stack, st.stackAlloc with
                     | false, [], 0 =>
                         cond st.fault none
                           (some { rax := st.rax, rbx := st.rbx, rbp := st.rbp,
                                   r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
                                   rsp := st.rsp + 8#64, retPc := retAddr, flags := st.flags, mem := st.mem })
                     | _, _, _ => none
                 | .jmp target => execMemLoop f prog target retAddr st
                 | .jcc cc target =>
                     match evalCond cc st.flags with
                     | none => none
                     | some b =>
                         cond b
                           (execMemLoop f prog target retAddr st)
                           (execMemLoop f prog di.nextPc retAddr st)
                 | other =>
                     match execMemInstr st other with
                     | none => none
                     | some st' => execMemLoop f prog di.nextPc retAddr st') =
                (match execMemInstr st di.instr with
                 | none => none
                 | some st' => execMemLoop f prog di.nextPc retAddr st') := by
              cases hI : di.instr <;>
                first
                | exact absurd hI hneRet
                | exact absurd hI (hneJmp _)
                | exact absurd hI (hneJcc _ _)
                | rfl
            refine Eq.trans ?_ hmem.symm
            have hstep := execUnifiedInstr_eq_execMemInstr_of_non_push_pop st di.instr hdi
            rw [hstep]
            cases execMemInstr st di.instr with
            | none => rfl
            | some st' => exact ih di.nextPc st'

/-- **Direct Simulation into `X86_64MemSem` (`canonical_abi_agrees_with_execMemInstr`)**:
    For every byte image `bs` decoding to `prog` with `progNoPushPop prog = true`,
    `execUnifiedMemAbi` agrees identically with `(X86_64MemSem.execX86MemAbiWithStack ...).map Prod.fst`
    for ALL `writable`, `fuel`, `init`, and arbitrary `(stackMem0 : Mem)`. -/
theorem canonical_abi_agrees_with_execMemInstr (bs : List UInt8) (prog : List DecodedMemInstr)
    (hdec : decodeProgram bs = some prog) (hno : progNoPushPop prog = true)
    (writable : List MemRange) (fuel : Nat) (init : MemAbiInitState) (stackMem0 : Mem) :
    execUnifiedMemAbi bs writable fuel init stackMem0 =
    (execX86MemAbiWithStack bs writable fuel stackMem0 init).map Prod.fst := by
  unfold execUnifiedMemAbi execX86MemAbiWithStack
  simp only [hdec, X86_64MemSem.execDecodedMemAbiWithStack, X86_64MemSem.execMemLoopWithPeak]
  rw [execMemLoopWithPeakAux_fst_eq_execMemLoop]
  exact execUnifiedLoop_eq_execMemLoop_of_no_push_pop prog hno init.retAddr fuel 0
    (initMemStateFromAbiWithStack writable stackMem0 init)

/-! ============================================================================
    SECTION 4: Universal Leaf Stack Invariant (`canonical_abi_leaf_stack_invariant`)
    ============================================================================ -/

/-- Exact local stack-frame invariant maintained across every step of `execUnifiedInstr`:
    whenever `rspDirty = false`, `stack = []`, `stackAlloc ≤ 4096`, and
    `rsp = rsp0 - BitVec.ofNat 64 stackAlloc`. -/
def StackPointerInv (st : MemState) : Prop :=
  st.rspDirty = false →
    st.stack = [] ∧ st.stackAlloc ≤ 4096 ∧ st.rsp = st.rsp0 - BitVec.ofNat 64 st.stackAlloc

private theorem setReg64_preserves_stack_inv (st : MemState) (r : Reg) (v : BitVec 64)
    (hinv : StackPointerInv st) :
    StackPointerInv (setReg64 st r v) ∧
    (setReg64 st r v).rsp0 = st.rsp0 ∧
    (setReg64 st r v).stackAlloc = st.stackAlloc := by
  cases r with
  | rsp =>
      exact ⟨(fun hd => by cases hd), rfl, rfl⟩
  | rax | rcx | rdx | rbx | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15 =>
      exact ⟨hinv, rfl, rfl⟩

private theorem setReg32_preserves_stack_inv (st : MemState) (r : Reg) (v : BitVec 32)
    (hinv : StackPointerInv st) :
    StackPointerInv (setReg32 st r v) ∧
    (setReg32 st r v).rsp0 = st.rsp0 ∧
    (setReg32 st r v).stackAlloc = st.stackAlloc :=
  setReg64_preserves_stack_inv st r _ hinv

private theorem setReg16_preserves_stack_inv (st : MemState) (r : Reg) (v : BitVec 16)
    (hinv : StackPointerInv st) :
    StackPointerInv (setReg16 st r v) ∧
    (setReg16 st r v).rsp0 = st.rsp0 ∧
    (setReg16 st r v).stackAlloc = st.stackAlloc :=
  setReg64_preserves_stack_inv st r _ hinv

private theorem setReg8_preserves_stack_inv (st : MemState) (r : Reg8) (v : BitVec 8)
    (hinv : StackPointerInv st) :
    StackPointerInv (setReg8 st r v) ∧
    (setReg8 st r v).rsp0 = st.rsp0 ∧
    (setReg8 st r v).stackAlloc = st.stackAlloc := by
  cases r <;> exact setReg64_preserves_stack_inv st _ _ hinv

private theorem withFlags_preserves_stack_inv (st : MemState) (fl : Flags)
    (hinv : StackPointerInv st) :
    StackPointerInv { st with flags := fl } ∧
    ({ st with flags := fl }).rsp0 = st.rsp0 ∧
    ({ st with flags := fl }).stackAlloc = st.stackAlloc :=
  ⟨hinv, rfl, rfl⟩

private theorem readMem8_preserves_stack_inv (st : MemState) (addr : BitVec 64)
    (hinv : StackPointerInv st) :
    StackPointerInv (readMem8Checked st addr).2 ∧
    (readMem8Checked st addr).2.rsp0 = st.rsp0 ∧
    (readMem8Checked st addr).2.stackAlloc = st.stackAlloc := by
  unfold readMem8Checked
  cases ha : st.stackAlloc <;> refine ⟨?_, rfl, rfl⟩ <;> intro hd <;> have h1 := hinv hd <;> simpa [ha] using h1

private theorem readMem16_preserves_stack_inv (st : MemState) (addr : BitVec 64)
    (hinv : StackPointerInv st) :
    StackPointerInv (readMem16Checked st addr).2 ∧
    (readMem16Checked st addr).2.rsp0 = st.rsp0 ∧
    (readMem16Checked st addr).2.stackAlloc = st.stackAlloc := by
  unfold readMem16Checked
  cases ha : st.stackAlloc <;> refine ⟨?_, rfl, rfl⟩ <;> intro hd <;> have h1 := hinv hd <;> simpa [ha] using h1

private theorem readMem32_preserves_stack_inv (st : MemState) (addr : BitVec 64)
    (hinv : StackPointerInv st) :
    StackPointerInv (readMem32Checked st addr).2 ∧
    (readMem32Checked st addr).2.rsp0 = st.rsp0 ∧
    (readMem32Checked st addr).2.stackAlloc = st.stackAlloc := by
  unfold readMem32Checked
  cases ha : st.stackAlloc <;> refine ⟨?_, rfl, rfl⟩ <;> intro hd <;> have h1 := hinv hd <;> simpa [ha] using h1

private theorem readMem64_preserves_stack_inv (st : MemState) (addr : BitVec 64)
    (hinv : StackPointerInv st) :
    StackPointerInv (readMem64Checked st addr).2 ∧
    (readMem64Checked st addr).2.rsp0 = st.rsp0 ∧
    (readMem64Checked st addr).2.stackAlloc = st.stackAlloc := by
  unfold readMem64Checked
  cases ha : st.stackAlloc <;> refine ⟨?_, rfl, rfl⟩ <;> intro hd <;> have h1 := hinv hd <;> simpa [ha] using h1

private theorem writeMem8_preserves_stack_inv (st : MemState) (addr : BitVec 64) (v : BitVec 8)
    (hinv : StackPointerInv st) :
    StackPointerInv (writeMem8Checked st addr v) ∧
    (writeMem8Checked st addr v).rsp0 = st.rsp0 ∧
    (writeMem8Checked st addr v).stackAlloc = st.stackAlloc := by
  unfold writeMem8Checked
  cases ha : st.stackAlloc <;> refine ⟨?_, rfl, rfl⟩ <;> intro hd <;> have h1 := hinv hd <;> simpa [ha] using h1

private theorem writeMem16_preserves_stack_inv (st : MemState) (addr : BitVec 64) (v : BitVec 16)
    (hinv : StackPointerInv st) :
    StackPointerInv (writeMem16Checked st addr v) ∧
    (writeMem16Checked st addr v).rsp0 = st.rsp0 ∧
    (writeMem16Checked st addr v).stackAlloc = st.stackAlloc := by
  unfold writeMem16Checked
  cases ha : st.stackAlloc <;> refine ⟨?_, rfl, rfl⟩ <;> intro hd <;> have h1 := hinv hd <;> simpa [ha] using h1

private theorem writeMem32_preserves_stack_inv (st : MemState) (addr : BitVec 64) (v : BitVec 32)
    (hinv : StackPointerInv st) :
    StackPointerInv (writeMem32Checked st addr v) ∧
    (writeMem32Checked st addr v).rsp0 = st.rsp0 ∧
    (writeMem32Checked st addr v).stackAlloc = st.stackAlloc := by
  unfold writeMem32Checked
  cases ha : st.stackAlloc <;> refine ⟨?_, rfl, rfl⟩ <;> intro hd <;> have h1 := hinv hd <;> simpa [ha] using h1

private theorem writeMem64_preserves_stack_inv (st : MemState) (addr : BitVec 64) (v : BitVec 64)
    (hinv : StackPointerInv st) :
    StackPointerInv (writeMem64Checked st addr v) ∧
    (writeMem64Checked st addr v).rsp0 = st.rsp0 ∧
    (writeMem64Checked st addr v).stackAlloc = st.stackAlloc := by
  unfold writeMem64Checked
  cases ha : st.stackAlloc <;> refine ⟨?_, rfl, rfl⟩ <;> intro hd <;> have h1 := hinv hd <;> simpa [ha] using h1

private theorem setReg64_stack_bound (st : MemState) (r : Reg) (v : BitVec 64)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv (setReg64 st r v) ∧
    (setReg64 st r v).rsp0 = st.rsp0 ∧
    (setReg64 st r v).stackAlloc ≤ 4096 := by
  have hs := setReg64_preserves_stack_inv st r v hinv
  exact ⟨hs.1, hs.2.1, by rw [hs.2.2]; exact hbd⟩

private theorem setReg32_stack_bound (st : MemState) (r : Reg) (v : BitVec 32)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv (setReg32 st r v) ∧
    (setReg32 st r v).rsp0 = st.rsp0 ∧
    (setReg32 st r v).stackAlloc ≤ 4096 :=
  setReg64_stack_bound st r _ hinv hbd

private theorem setReg16_stack_bound (st : MemState) (r : Reg) (v : BitVec 16)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv (setReg16 st r v) ∧
    (setReg16 st r v).rsp0 = st.rsp0 ∧
    (setReg16 st r v).stackAlloc ≤ 4096 :=
  setReg64_stack_bound st r _ hinv hbd

private theorem setReg8_stack_bound (st : MemState) (r : Reg8) (v : BitVec 8)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv (setReg8 st r v) ∧
    (setReg8 st r v).rsp0 = st.rsp0 ∧
    (setReg8 st r v).stackAlloc ≤ 4096 := by
  have hs := setReg8_preserves_stack_inv st r v hinv
  exact ⟨hs.1, hs.2.1, by rw [hs.2.2]; exact hbd⟩

private theorem setReg64_flags_stack_bound (st : MemState) (r : Reg) (v : BitVec 64) (fl : Flags)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv { setReg64 st r v with flags := fl } ∧
    ({ setReg64 st r v with flags := fl }).rsp0 = st.rsp0 ∧
    ({ setReg64 st r v with flags := fl }).stackAlloc ≤ 4096 :=
  setReg64_stack_bound st r v hinv hbd

private theorem setReg32_flags_stack_bound (st : MemState) (r : Reg) (v : BitVec 32) (fl : Flags)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv { setReg32 st r v with flags := fl } ∧
    ({ setReg32 st r v with flags := fl }).rsp0 = st.rsp0 ∧
    ({ setReg32 st r v with flags := fl }).stackAlloc ≤ 4096 :=
  setReg32_stack_bound st r v hinv hbd

private theorem setReg16_flags_stack_bound (st : MemState) (r : Reg) (v : BitVec 16) (fl : Flags)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv { setReg16 st r v with flags := fl } ∧
    ({ setReg16 st r v with flags := fl }).rsp0 = st.rsp0 ∧
    ({ setReg16 st r v with flags := fl }).stackAlloc ≤ 4096 :=
  setReg16_stack_bound st r v hinv hbd

private theorem setReg8_flags_stack_bound (st : MemState) (r : Reg8) (v : BitVec 8) (fl : Flags)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv { setReg8 st r v with flags := fl } ∧
    ({ setReg8 st r v with flags := fl }).rsp0 = st.rsp0 ∧
    ({ setReg8 st r v with flags := fl }).stackAlloc ≤ 4096 :=
  setReg8_stack_bound st r v hinv hbd

private theorem readMem8_stack_bound (st : MemState) (addr : BitVec 64)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv (readMem8Checked st addr).2 ∧
    (readMem8Checked st addr).2.rsp0 = st.rsp0 ∧
    (readMem8Checked st addr).2.stackAlloc ≤ 4096 := by
  have hr := readMem8_preserves_stack_inv st addr hinv
  exact ⟨hr.1, hr.2.1, by rw [hr.2.2]; exact hbd⟩

private theorem readMem16_stack_bound (st : MemState) (addr : BitVec 64)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv (readMem16Checked st addr).2 ∧
    (readMem16Checked st addr).2.rsp0 = st.rsp0 ∧
    (readMem16Checked st addr).2.stackAlloc ≤ 4096 := by
  have hr := readMem16_preserves_stack_inv st addr hinv
  exact ⟨hr.1, hr.2.1, by rw [hr.2.2]; exact hbd⟩

private theorem readMem32_stack_bound (st : MemState) (addr : BitVec 64)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv (readMem32Checked st addr).2 ∧
    (readMem32Checked st addr).2.rsp0 = st.rsp0 ∧
    (readMem32Checked st addr).2.stackAlloc ≤ 4096 := by
  have hr := readMem32_preserves_stack_inv st addr hinv
  exact ⟨hr.1, hr.2.1, by rw [hr.2.2]; exact hbd⟩

private theorem readMem64_stack_bound (st : MemState) (addr : BitVec 64)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv (readMem64Checked st addr).2 ∧
    (readMem64Checked st addr).2.rsp0 = st.rsp0 ∧
    (readMem64Checked st addr).2.stackAlloc ≤ 4096 := by
  have hr := readMem64_preserves_stack_inv st addr hinv
  exact ⟨hr.1, hr.2.1, by rw [hr.2.2]; exact hbd⟩

private theorem writeMem8_stack_bound (st : MemState) (addr : BitVec 64) (v : BitVec 8)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv (writeMem8Checked st addr v) ∧
    (writeMem8Checked st addr v).rsp0 = st.rsp0 ∧
    (writeMem8Checked st addr v).stackAlloc ≤ 4096 := by
  have hw := writeMem8_preserves_stack_inv st addr v hinv
  exact ⟨hw.1, hw.2.1, by rw [hw.2.2]; exact hbd⟩

private theorem writeMem16_stack_bound (st : MemState) (addr : BitVec 64) (v : BitVec 16)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv (writeMem16Checked st addr v) ∧
    (writeMem16Checked st addr v).rsp0 = st.rsp0 ∧
    (writeMem16Checked st addr v).stackAlloc ≤ 4096 := by
  have hw := writeMem16_preserves_stack_inv st addr v hinv
  exact ⟨hw.1, hw.2.1, by rw [hw.2.2]; exact hbd⟩

private theorem writeMem32_stack_bound (st : MemState) (addr : BitVec 64) (v : BitVec 32)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv (writeMem32Checked st addr v) ∧
    (writeMem32Checked st addr v).rsp0 = st.rsp0 ∧
    (writeMem32Checked st addr v).stackAlloc ≤ 4096 := by
  have hw := writeMem32_preserves_stack_inv st addr v hinv
  exact ⟨hw.1, hw.2.1, by rw [hw.2.2]; exact hbd⟩

private theorem writeMem64_stack_bound (st : MemState) (addr : BitVec 64) (v : BitVec 64)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv (writeMem64Checked st addr v) ∧
    (writeMem64Checked st addr v).rsp0 = st.rsp0 ∧
    (writeMem64Checked st addr v).stackAlloc ≤ 4096 := by
  have hw := writeMem64_preserves_stack_inv st addr v hinv
  exact ⟨hw.1, hw.2.1, by rw [hw.2.2]; exact hbd⟩

private theorem step_stack_bound_trans {s0 s1 s2 : MemState}
    (h1 : StackPointerInv s1 ∧ s1.rsp0 = s0.rsp0 ∧ s1.stackAlloc ≤ 4096)
    (h2 : StackPointerInv s2 ∧ s2.rsp0 = s1.rsp0 ∧ s2.stackAlloc ≤ 4096) :
    StackPointerInv s2 ∧ s2.rsp0 = s0.rsp0 ∧ s2.stackAlloc ≤ 4096 :=
  ⟨h2.1, h2.2.1.trans h1.2.1, h2.2.2⟩

private theorem writeMem8_flags_stack_bound (st : MemState) (addr : BitVec 64) (v : BitVec 8)
    (fl : Flags) (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv { writeMem8Checked st addr v with flags := fl } ∧
    ({ writeMem8Checked st addr v with flags := fl }).rsp0 = st.rsp0 ∧
    ({ writeMem8Checked st addr v with flags := fl }).stackAlloc ≤ 4096 :=
  writeMem8_stack_bound st addr v hinv hbd

private theorem writeMem32_flags_stack_bound (st : MemState) (addr : BitVec 64) (v : BitVec 32)
    (fl : Flags) (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv { writeMem32Checked st addr v with flags := fl } ∧
    ({ writeMem32Checked st addr v with flags := fl }).rsp0 = st.rsp0 ∧
    ({ writeMem32Checked st addr v with flags := fl }).stackAlloc ≤ 4096 :=
  writeMem32_stack_bound st addr v hinv hbd

private theorem writeMem64_flags_stack_bound (st : MemState) (addr : BitVec 64) (v : BitVec 64)
    (fl : Flags) (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv { writeMem64Checked st addr v with flags := fl } ∧
    ({ writeMem64Checked st addr v with flags := fl }).rsp0 = st.rsp0 ∧
    ({ writeMem64Checked st addr v with flags := fl }).stackAlloc ≤ 4096 :=
  writeMem64_stack_bound st addr v hinv hbd

private theorem readMem8_flags_stack_bound (st : MemState) (addr : BitVec 64) (fl : Flags)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv { (readMem8Checked st addr).2 with flags := fl } ∧
    ({ (readMem8Checked st addr).2 with flags := fl }).rsp0 = st.rsp0 ∧
    ({ (readMem8Checked st addr).2 with flags := fl }).stackAlloc ≤ 4096 :=
  readMem8_stack_bound st addr hinv hbd

private theorem readMem32_flags_stack_bound (st : MemState) (addr : BitVec 64) (fl : Flags)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv { (readMem32Checked st addr).2 with flags := fl } ∧
    ({ (readMem32Checked st addr).2 with flags := fl }).rsp0 = st.rsp0 ∧
    ({ (readMem32Checked st addr).2 with flags := fl }).stackAlloc ≤ 4096 :=
  readMem32_stack_bound st addr hinv hbd

private theorem readMem64_flags_stack_bound (st : MemState) (addr : BitVec 64) (fl : Flags)
    (hinv : StackPointerInv st) (hbd : st.stackAlloc ≤ 4096) :
    StackPointerInv { (readMem64Checked st addr).2 with flags := fl } ∧
    ({ (readMem64Checked st addr).2 with flags := fl }).rsp0 = st.rsp0 ∧
    ({ (readMem64Checked st addr).2 with flags := fl }).stackAlloc ≤ 4096 :=
  readMem64_stack_bound st addr hinv hbd

private theorem bv64_ofNat_toNat_eq (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem bv64_sub_sub_ofNat (rsp0 : BitVec 64) (a b : Nat) :
    rsp0 - BitVec.ofNat 64 a - BitVec.ofNat 64 b = rsp0 - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add, BitVec.sub_sub]

private theorem bv64_sub_add_ofNat (rsp0 : BitVec 64) (a b : Nat) (hle : b ≤ a) :
    rsp0 - BitVec.ofNat 64 a + BitVec.ofNat 64 b = rsp0 - BitVec.ofNat 64 (a - b) := by
  have ha : a = (a - b) + b := by omega
  rw [ha, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel, Nat.add_sub_cancel]

private theorem execUnifiedInstr_push_stack_inv (st st' : MemState) (src : Reg)
    (hinv : StackPointerInv st) (h : execUnifiedInstr st (.push src) = some st') :
    StackPointerInv st' ∧ st'.rsp0 = st.rsp0 ∧ st'.stackAlloc ≤ 4096 := by
  simp only [execUnifiedInstr] at h
  split at h
  · rename_i hcond
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, Nat.ble_eq] at hcond
    have ⟨⟨hd, hst⟩, hle⟩ := hcond
    have ⟨_, _, hrsp⟩ := hinv hd
    refine ⟨fun _ => ⟨hst, hle, ?_⟩, rfl, hle⟩
    rw [hrsp]
    exact bv64_sub_sub_ofNat st.rsp0 st.stackAlloc 8
  · cases h

private theorem execUnifiedInstr_pop_stack_inv (st st' : MemState) (dst : Reg)
    (hinv : StackPointerInv st) (h : execUnifiedInstr st (.pop dst) = some st') :
    StackPointerInv st' ∧ st'.rsp0 = st.rsp0 ∧ st'.stackAlloc ≤ 4096 := by
  simp only [execUnifiedInstr] at h
  split at h
  · rename_i hcond
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, Nat.ble_eq] at hcond
    have ⟨⟨hd, hst⟩, hle⟩ := hcond
    have ⟨_, hbound, hrsp⟩ := hinv hd
    have hinv1 : StackPointerInv { st with rsp := st.rsp + 8#64, stackAlloc := st.stackAlloc - 8 } := by
      intro _
      refine ⟨hst, by dsimp only; omega, ?_⟩
      rw [hrsp]
      exact bv64_sub_add_ofNat st.rsp0 st.stackAlloc 8 hle
    exact setReg64_stack_bound
      { st with rsp := st.rsp + 8#64, stackAlloc := st.stackAlloc - 8 }
      dst (readU64 st.stackMem st.rsp) hinv1 (by dsimp only; omega)
  · cases h

private theorem execMemInstr_aluRI_stack_inv (st st' : MemState)
    (sz : OpSize) (op : AluOp) (dst : Reg) (imm : BitVec 64)
    (hinv : StackPointerInv st) (hbound0 : st.stackAlloc ≤ 4096)
    (h : execMemInstr st (.aluRI sz op dst imm) = some st') :
    StackPointerInv st' ∧ st'.rsp0 = st.rsp0 ∧ st'.stackAlloc ≤ 4096 := by
  cases sz with
  | w32 =>
      cases op with
      | cmp =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact ⟨hinv, rfl, hbound0⟩
      | add | or | and | sub | xor =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact setReg32_flags_stack_bound st dst _ _ hinv hbound0
  | w64 =>
      cases op with
      | sub =>
          cases dst with
          | rsp =>
              simp only [execMemInstr] at h
              split at h
              · rename_i hcond
                cases h
                simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, Nat.ble_eq] at hcond
                have ⟨⟨hd, hst⟩, hle⟩ := hcond
                have ⟨_, _, hrsp⟩ := hinv hd
                refine ⟨fun _ => ⟨hst, hle, ?_⟩, rfl, hle⟩
                dsimp only [X86_64MemSem.aluEval]
                calc
                  st.rsp - imm = st.rsp0 - BitVec.ofNat 64 st.stackAlloc - BitVec.ofNat 64 imm.toNat := by
                    rw [hrsp]; exact congrArg (st.rsp0 - BitVec.ofNat 64 st.stackAlloc - ·) (bv64_ofNat_toNat_eq imm)
                  _ = st.rsp0 - BitVec.ofNat 64 (st.stackAlloc + imm.toNat) :=
                    bv64_sub_sub_ofNat st.rsp0 st.stackAlloc imm.toNat
              · cases h
                exact ⟨(fun hd => by cases hd), rfl, hbound0⟩
          | rax | rcx | rdx | rbx | rbp | rsi | rdi
          | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15 =>
              simp only [execMemInstr, Option.some.injEq] at h; subst h
              exact ⟨hinv, rfl, hbound0⟩
      | add =>
          cases dst with
          | rsp =>
              simp only [execMemInstr] at h
              split at h
              · rename_i hcond
                cases h
                simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, Nat.ble_eq] at hcond
                have ⟨⟨hd, hst⟩, hle⟩ := hcond
                have ⟨_, hbd, hrsp⟩ := hinv hd
                refine ⟨fun _ => ⟨hst, by dsimp only; omega, ?_⟩, rfl, by dsimp only; omega⟩
                dsimp only [X86_64MemSem.aluEval]
                calc
                  st.rsp + imm = st.rsp0 - BitVec.ofNat 64 st.stackAlloc + BitVec.ofNat 64 imm.toNat := by
                    rw [hrsp]; exact congrArg (st.rsp0 - BitVec.ofNat 64 st.stackAlloc + ·) (bv64_ofNat_toNat_eq imm)
                  _ = st.rsp0 - BitVec.ofNat 64 (st.stackAlloc - imm.toNat) :=
                    bv64_sub_add_ofNat st.rsp0 st.stackAlloc imm.toNat hle
              · cases h
                exact ⟨(fun hd => by cases hd), rfl, hbound0⟩
          | rax | rcx | rdx | rbx | rbp | rsi | rdi
          | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15 =>
              simp only [execMemInstr, Option.some.injEq] at h; subst h
              exact ⟨hinv, rfl, hbound0⟩
      | cmp =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact ⟨hinv, rfl, hbound0⟩
      | or | and | xor =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact setReg64_flags_stack_bound st dst _ _ hinv hbound0

private theorem execMemInstr_aluRR_stack_inv (st st' : MemState)
    (sz : OpSize) (op : AluOp) (dst src : Reg)
    (hinv : StackPointerInv st) (hbound0 : st.stackAlloc ≤ 4096)
    (h : execMemInstr st (.aluRR sz op dst src) = some st') :
    StackPointerInv st' ∧ st'.rsp0 = st.rsp0 ∧ st'.stackAlloc ≤ 4096 := by
  cases sz with
  | w32 =>
      cases op with
      | cmp =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact ⟨hinv, rfl, hbound0⟩
      | xor | sub =>
          simp only [execMemInstr] at h
          cases hEq : X86_64MemSem.regEqb dst src with
          | true => rw [hEq] at h; cases h; exact setReg64_flags_stack_bound st dst _ _ hinv hbound0
          | false => rw [hEq] at h; cases h; exact setReg32_flags_stack_bound st dst _ _ hinv hbound0
      | add | or | and =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact setReg32_flags_stack_bound st dst _ _ hinv hbound0
  | w64 =>
      cases op with
      | cmp =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact ⟨hinv, rfl, hbound0⟩
      | xor | sub =>
          simp only [execMemInstr] at h
          cases hEq : X86_64MemSem.regEqb dst src with
          | true => rw [hEq] at h; cases h; exact setReg64_flags_stack_bound st dst _ _ hinv hbound0
          | false => rw [hEq] at h; cases h; exact setReg64_flags_stack_bound st dst _ _ hinv hbound0
      | add | or | and =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact setReg64_flags_stack_bound st dst _ _ hinv hbound0

private theorem execUnifiedInstr_preserves_stack_inv (st st' : MemState) (ins : X86MemInstr)
    (hinv : StackPointerInv st) (hbound0 : st.stackAlloc ≤ 4096)
    (h : execUnifiedInstr st ins = some st') :
    StackPointerInv st' ∧ st'.rsp0 = st.rsp0 ∧ st'.stackAlloc ≤ 4096 := by
  cases ins with
  | push src => exact execUnifiedInstr_push_stack_inv st st' src hinv h
  | pop dst => exact execUnifiedInstr_pop_stack_inv st st' dst hinv h
  | aluRI sz op dst imm => exact execMemInstr_aluRI_stack_inv st st' sz op dst imm hinv hbound0 h
  | aluRR sz op dst src => exact execMemInstr_aluRR_stack_inv st st' sz op dst src hinv hbound0 h
  | movRR sz dst src =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · exact setReg32_stack_bound st dst _ hinv hbound0
      · exact setReg64_stack_bound st dst _ hinv hbound0
  | movImm sz dst imm =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · exact setReg32_stack_bound st dst _ hinv hbound0
      · exact setReg64_stack_bound st dst _ hinv hbound0
  | mov8RR dst _ | mov8Imm dst _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact setReg8_stack_bound st dst _ hinv hbound0
  | movzx8 dst _ | movzx16 dst _ | movsxd dst _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact setReg64_stack_bound st dst _ hinv hbound0
  | movsx8 sz dst _ | movsx16 sz dst _ | lea sz dst _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · exact setReg32_stack_bound st dst _ hinv hbound0
      · exact setReg64_stack_bound st dst _ hinv hbound0
  | alu8RR op dst _ | alu8RI op dst _ =>
      cases op <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals first
        | exact setReg8_flags_stack_bound st dst _ _ hinv hbound0
        | exact ⟨hinv, rfl, hbound0⟩
  | testRR sz _ _ | testRI sz _ _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals exact ⟨hinv, rfl, hbound0⟩
  | test8RR _ _ | test8RI _ _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact ⟨hinv, rfl, hbound0⟩
  | imul2 sz dst _ | imul3 sz dst _ _ | neg sz dst | not sz dst | inc sz dst | dec sz dst =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · first | exact setReg32_flags_stack_bound st dst _ _ hinv hbound0 | exact setReg32_stack_bound st dst _ hinv hbound0
      · first | exact setReg64_flags_stack_bound st dst _ _ hinv hbound0 | exact setReg64_stack_bound st dst _ hinv hbound0
  | neg8 dst | not8 dst | inc8 dst | dec8 dst =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      first | exact setReg8_flags_stack_bound st dst _ _ hinv hbound0 | exact setReg8_stack_bound st dst _ hinv hbound0
  | shift sz _ dst _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · exact setReg16_flags_stack_bound st dst _ _ hinv hbound0
      · exact setReg32_flags_stack_bound st dst _ _ hinv hbound0
      · exact setReg64_flags_stack_bound st dst _ _ hinv hbound0
  | cmov sz cc dst _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr] at h
      · cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at h
        · cases h
        · subst h; exact setReg32_stack_bound st dst _ hinv hbound0
      · cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at h
        · cases h
        · subst h; exact setReg64_stack_bound st dst _ hinv hbound0
  | setcc cc dst =>
      simp only [execUnifiedInstr, execMemInstr] at h
      cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at h
      · cases h
      · subst h; exact setReg8_stack_bound st dst _ hinv hbound0
  | load sz dst ea =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem32_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
        exact step_stack_bound_trans hr (setReg32_stack_bound _ dst _ hr.1 hr.2.2)
      · have hr := readMem64_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
        exact step_stack_bound_trans hr (setReg64_stack_bound _ dst _ hr.1 hr.2.2)
  | load16 dst ea =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem16_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
      exact step_stack_bound_trans hr (setReg16_stack_bound _ dst _ hr.1 hr.2.2)
  | load8 dst ea =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem8_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
      exact step_stack_bound_trans hr (setReg8_stack_bound _ dst _ hr.1 hr.2.2)
  | loadZx8 dst ea =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem8_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
      exact step_stack_bound_trans hr (setReg64_stack_bound _ dst _ hr.1 hr.2.2)
  | loadZx16 dst ea =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem16_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
      exact step_stack_bound_trans hr (setReg64_stack_bound _ dst _ hr.1 hr.2.2)
  | loadSx8 sz dst ea =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem8_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
        exact step_stack_bound_trans hr (setReg32_stack_bound _ dst _ hr.1 hr.2.2)
      · have hr := readMem8_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
        exact step_stack_bound_trans hr (setReg64_stack_bound _ dst _ hr.1 hr.2.2)
  | loadSx16 sz dst ea =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem16_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
        exact step_stack_bound_trans hr (setReg32_stack_bound _ dst _ hr.1 hr.2.2)
      · have hr := readMem16_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
        exact step_stack_bound_trans hr (setReg64_stack_bound _ dst _ hr.1 hr.2.2)
  | loadSxd dst ea =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem32_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
      exact step_stack_bound_trans hr (setReg64_stack_bound _ dst _ hr.1 hr.2.2)
  | store sz ea _ | storeImm sz ea _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · exact writeMem32_stack_bound st (X86_64MemSem.evalMemAddr st ea) _ hinv hbound0
      · exact writeMem64_stack_bound st (X86_64MemSem.evalMemAddr st ea) _ hinv hbound0
  | store16 ea _ | store16Imm ea _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact writeMem16_stack_bound st (X86_64MemSem.evalMemAddr st ea) _ hinv hbound0
  | store8 ea _ | store8Imm ea _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact writeMem8_stack_bound st (X86_64MemSem.evalMemAddr st ea) _ hinv hbound0
  | aluRM sz op dst ea =>
      cases sz with
      | w32 =>
          cases op with
          | cmp =>
              simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
              exact readMem32_flags_stack_bound st (X86_64MemSem.evalMemAddr st ea) _ hinv hbound0
          | add | or | and | sub | xor =>
              simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
              have hr := readMem32_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
              exact step_stack_bound_trans hr (setReg32_flags_stack_bound _ dst _ _ hr.1 hr.2.2)
      | w64 =>
          cases op with
          | cmp =>
              simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
              exact readMem64_flags_stack_bound st (X86_64MemSem.evalMemAddr st ea) _ hinv hbound0
          | add | or | and | sub | xor =>
              simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
              have hr := readMem64_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
              exact step_stack_bound_trans hr (setReg64_flags_stack_bound _ dst _ _ hr.1 hr.2.2)
  | aluMR sz op ea _ | aluMI sz op ea _ =>
      cases sz with
      | w32 =>
          cases op with
          | cmp =>
              simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
              exact readMem32_flags_stack_bound st (X86_64MemSem.evalMemAddr st ea) _ hinv hbound0
          | add | or | and | sub | xor =>
              simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
              have hr := readMem32_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
              exact step_stack_bound_trans hr (writeMem32_flags_stack_bound _ _ _ _ hr.1 hr.2.2)
      | w64 =>
          cases op with
          | cmp =>
              simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
              exact readMem64_flags_stack_bound st (X86_64MemSem.evalMemAddr st ea) _ hinv hbound0
          | add | or | and | sub | xor =>
              simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
              have hr := readMem64_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
              exact step_stack_bound_trans hr (writeMem64_flags_stack_bound _ _ _ _ hr.1 hr.2.2)
  | alu8RM op dst ea =>
      cases op with
      | cmp =>
          simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
          exact readMem8_flags_stack_bound st (X86_64MemSem.evalMemAddr st ea) _ hinv hbound0
      | add | or | and | sub | xor =>
          simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
          have hr := readMem8_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
          exact step_stack_bound_trans hr (setReg8_flags_stack_bound _ dst _ _ hr.1 hr.2.2)
  | alu8MR op ea _ | alu8MI op ea _ =>
      cases op with
      | cmp =>
          simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
          exact readMem8_flags_stack_bound st (X86_64MemSem.evalMemAddr st ea) _ hinv hbound0
      | add | or | and | sub | xor =>
          simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
          have hr := readMem8_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
          exact step_stack_bound_trans hr (writeMem8_flags_stack_bound _ _ _ _ hr.1 hr.2.2)
  | testMR sz ea _ | testMI sz ea _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · exact readMem32_flags_stack_bound st (X86_64MemSem.evalMemAddr st ea) _ hinv hbound0
      · exact readMem64_flags_stack_bound st (X86_64MemSem.evalMemAddr st ea) _ hinv hbound0
  | test8MR ea _ | test8MI ea _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact readMem8_flags_stack_bound st (X86_64MemSem.evalMemAddr st ea) _ hinv hbound0
  | incM sz ea | decM sz ea | negM sz ea | notM sz ea =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem32_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
        first
        | exact step_stack_bound_trans hr (writeMem32_flags_stack_bound _ _ _ _ hr.1 hr.2.2)
        | exact step_stack_bound_trans hr (writeMem32_stack_bound _ _ _ hr.1 hr.2.2)
      · have hr := readMem64_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
        first
        | exact step_stack_bound_trans hr (writeMem64_flags_stack_bound _ _ _ _ hr.1 hr.2.2)
        | exact step_stack_bound_trans hr (writeMem64_stack_bound _ _ _ hr.1 hr.2.2)
  | inc8M ea | dec8M ea | neg8M ea | not8M ea =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem8_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
      first
      | exact step_stack_bound_trans hr (writeMem8_flags_stack_bound _ _ _ _ hr.1 hr.2.2)
      | exact step_stack_bound_trans hr (writeMem8_stack_bound _ _ _ hr.1 hr.2.2)
  | imul2M sz dst ea | imul3M sz dst ea _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem32_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
        exact step_stack_bound_trans hr (setReg32_flags_stack_bound _ dst _ _ hr.1 hr.2.2)
      · have hr := readMem64_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
        exact step_stack_bound_trans hr (setReg64_flags_stack_bound _ dst _ _ hr.1 hr.2.2)
  | cmovM sz cc dst ea =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr] at h
      · have hr := readMem32_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
        cases hc : evalCond cc (readMem32Checked st (X86_64MemSem.evalMemAddr st ea)).2.flags with
        | none => rw [hc] at h; cases h
        | some b =>
            rw [hc] at h; cases h
            exact step_stack_bound_trans hr (setReg32_stack_bound _ dst _ hr.1 hr.2.2)
      · have hr := readMem64_stack_bound st (X86_64MemSem.evalMemAddr st ea) hinv hbound0
        cases hc : evalCond cc (readMem64Checked st (X86_64MemSem.evalMemAddr st ea)).2.flags with
        | none => rw [hc] at h; cases h
        | some b =>
            rw [hc] at h; cases h
            exact step_stack_bound_trans hr (setReg64_stack_bound _ dst _ hr.1 hr.2.2)
  | setccM cc ea =>
      simp only [execUnifiedInstr, execMemInstr] at h
      cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at h
      · cases h
      · subst h; exact writeMem8_stack_bound st (X86_64MemSem.evalMemAddr st ea) _ hinv hbound0
  | nop | jcc _ _ | jmp _ | ret =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact ⟨hinv, rfl, hbound0⟩

private theorem execUnifiedLoopWithPeak_stack_inv_aux (prog : List DecodedMemInstr) (retAddr : BitVec 64) :
    ∀ (fuel pc : Nat) (st : MemState) (curPeak : Nat) (post : MemAbiPostState) (peak : Nat),
      StackPointerInv st →
      st.stackAlloc ≤ 4096 →
      curPeak ≤ 4096 →
      execUnifiedLoopWithPeak fuel prog pc retAddr st curPeak = some (post, peak) →
      post.rsp = st.rsp0 + 8#64 ∧ post.retPc = retAddr ∧ peak ≤ 4096 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ f ih =>
      intro pc st curPeak post peak hinv hbd hpk h
      unfold execUnifiedLoopWithPeak at h
      cases hfind : findInstr prog pc with
      | none => rw [hfind] at h; cases h
      | some di =>
          rw [hfind] at h; dsimp only at h
          split at h
          · split at h
            · rename_i hcond
              cases h
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
              have hd : st.rspDirty = false := hcond.1.1.1
              have halloc : st.stackAlloc = 0 := hcond.1.2
              have ⟨_, _, hrsp⟩ := hinv hd
              rw [halloc] at hrsp
              have hzero : st.rsp0 - BitVec.ofNat 64 0 = st.rsp0 := BitVec.sub_zero st.rsp0
              rw [hzero] at hrsp
              exact ⟨by rw [hrsp], rfl, hpk⟩
            · cases h
          · exact ih _ st curPeak post peak hinv hbd hpk h
          · split at h
            · exact ih _ st curPeak post peak hinv hbd hpk h
            · exact ih _ st curPeak post peak hinv hbd hpk h
            · cases h
          · cases hstep : execUnifiedInstr st _ with
            | none => rw [hstep] at h; cases h
            | some st' =>
                rw [hstep] at h
                have ⟨hinv', hrsp0', hbd'⟩ := execUnifiedInstr_preserves_stack_inv st st' _ hinv hbd hstep
                have hpk' : Nat.max curPeak st'.stackAlloc ≤ 4096 := Nat.max_le.mpr ⟨hpk, hbd'⟩
                have ⟨h1, h2, h3⟩ := ih di.nextPc st' (Nat.max curPeak st'.stackAlloc) post peak hinv' hbd' hpk' h
                rw [hrsp0'] at h1
                exact ⟨h1, h2, h3⟩

/-- **Universal Leaf Stack Invariant (`canonical_abi_leaf_stack_invariant`)**:
    For EVERY byte image `bs`, EVERY `writable` list, EVERY `fuel`, EVERY `init`, and EVERY
    arbitrary initial stack memory `(stackMem0 : Mem)`:
    any clean return from `execUnifiedMemAbiWithPeak` guarantees:
    1. Balanced caller stack pointer `post.rsp = init.rsp0 + 8#64`,
    2. Unmodified return address `post.retPc = init.retAddr`,
    3. Bounded peak local stack `peak ≤ 4096`, and
    4. Caller-memory frame preservation `memFramePreserved init.mem0 post.mem writable`. -/
theorem canonical_abi_leaf_stack_invariant (bs : List UInt8) (writable : List MemRange)
    (fuel : Nat) (init : MemAbiInitState) (stackMem0 : Mem)
    (post : MemAbiPostState) (peak : Nat)
    (h : execUnifiedMemAbiWithPeak bs writable fuel init stackMem0 = some (post, peak)) :
    post.rsp = init.rsp0 + 8#64 ∧
    post.retPc = init.retAddr ∧
    peak ≤ 4096 ∧
    memFramePreserved init.mem0 post.mem writable := by
  have hplain : execUnifiedMemAbi bs writable fuel init stackMem0 = some post := by
    have hf := execUnifiedMemAbiWithPeak_fst_eq bs writable fuel init stackMem0
    rw [h] at hf
    exact hf.symm
  have hframe := execUnifiedMemAbi_frame_preserved bs writable fuel init stackMem0 post hplain
  unfold execUnifiedMemAbiWithPeak at h
  cases hdec : decodeProgram bs with
  | none => rw [hdec] at h; cases h
  | some prog =>
      rw [hdec] at h
      have hinv0 : StackPointerInv (initMemStateFromAbiWithStack writable stackMem0 init) := by
        intro _
        refine ⟨rfl, Nat.zero_le 4096, ?_⟩
        dsimp only [initMemStateFromAbiWithStack, X86_64MemSem.initMemStateFromAbi]
        exact (BitVec.sub_zero init.rsp0).symm
      have ⟨hrsp, hret, hpk⟩ := execUnifiedLoopWithPeak_stack_inv_aux prog init.retAddr
        fuel 0 (initMemStateFromAbiWithStack writable stackMem0 init) 0 post peak
        hinv0 (Nat.zero_le 4096) (Nat.zero_le 4096) h
      exact ⟨hrsp, hret, hpk, hframe⟩

/-- Corollary for `execUnifiedMemAbi`: clean return always satisfies `post.rsp = init.rsp0 + 8#64`
    and `post.retPc = init.retAddr`. -/
theorem canonical_abi_rsp_and_retPc_of_exec (bs : List UInt8) (writable : List MemRange)
    (fuel : Nat) (init : MemAbiInitState) (stackMem0 : Mem) (post : MemAbiPostState)
    (h : execUnifiedMemAbi bs writable fuel init stackMem0 = some post) :
    post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr := by
  have hf := execUnifiedMemAbiWithPeak_fst_eq bs writable fuel init stackMem0
  rw [h] at hf
  cases hp : execUnifiedMemAbiWithPeak bs writable fuel init stackMem0 with
  | none => rw [hp] at hf; cases hf
  | some res =>
      rw [hp] at hf
      cases hf
      have ⟨hrsp, hret, _, _⟩ :=
        canonical_abi_leaf_stack_invariant bs writable fuel init stackMem0 res.1 res.2 hp
      exact ⟨hrsp, hret⟩

/-! ============================================================================
    SECTION 5: Callee-Saved & Caller-Frame Preservation
    ============================================================================ -/

/-- True iff `r` is one of the 6 System V AMD64 callee-saved registers (`rbx, rbp, r12..r15`). -/
def isCalleeSavedReg : Reg → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- True iff byte register `r` aliases a System V AMD64 callee-saved register. -/
def isCalleeSavedReg8 : Reg8 → Bool
  | .lo r => isCalleeSavedReg r
  | .hi r => isCalleeSavedReg r

/-- Decidable static check: true iff `ins` never writes to any System V callee-saved register. -/
def instrPreservesCalleeSaved : X86MemInstr → Bool
  | .movRR _ dst _ | .movImm _ dst _ | .movzx8 dst _ | .movzx16 dst _
  | .movsx8 _ dst _ | .movsx16 _ dst _ | .movsxd dst _ | .lea _ dst _
  | .imul2 _ dst _ | .imul3 _ dst _ _ | .neg _ dst | .not _ dst
  | .inc _ dst | .dec _ dst | .shift _ _ dst _ | .cmov _ _ dst _
  | .load _ dst _ | .load16 dst _ | .loadZx8 dst _ | .loadZx16 dst _
  | .loadSx8 _ dst _ | .loadSx16 _ dst _ | .loadSxd dst _
  | .imul2M _ dst _ | .imul3M _ dst _ _ | .cmovM _ _ dst _
  | .pop dst => !isCalleeSavedReg dst
  | .aluRR _ .cmp _ _ | .aluRI _ .cmp _ _ | .alu8RR .cmp _ _ | .alu8RI .cmp _ _
  | .aluRM _ .cmp _ _ | .alu8RM .cmp _ _ => true
  | .aluRR _ _ dst _ | .aluRI _ _ dst _ | .aluRM _ _ dst _ => !isCalleeSavedReg dst
  | .mov8RR dst _ | .mov8Imm dst _ | .alu8RR _ dst _ | .alu8RI _ dst _
  | .neg8 dst | .not8 dst | .inc8 dst | .dec8 dst | .setcc _ dst
  | .load8 dst _ | .alu8RM _ dst _ => !isCalleeSavedReg8 dst
  | .testRR _ _ _ | .testRI _ _ _ | .test8RR _ _ | .test8RI _ _
  | .store _ _ _ | .store16 _ _ | .store8 _ _
  | .storeImm _ _ _ | .store16Imm _ _ | .store8Imm _ _
  | .aluMR _ _ _ _ | .aluMI _ _ _ _ | .alu8MR _ _ _ | .alu8MI _ _ _
  | .testMR _ _ _ | .testMI _ _ _ | .test8MR _ _ | .test8MI _ _
  | .incM _ _ | .decM _ _ | .inc8M _ | .dec8M _
  | .negM _ _ | .neg8M _ | .notM _ _ | .not8M _ | .setccM _ _
  | .jcc _ _ | .jmp _ | .push _ | .nop | .ret => true

/-- Decidable whole-program static check that every decoded instruction preserves all 6
    System V callee-saved GPRs (`rbx, rbp, r12..r15`). -/
def progPreservesCalleeSaved (prog : List DecodedMemInstr) : Bool :=
  prog.all (fun di => instrPreservesCalleeSaved di.instr)

/-- Equality on all 6 System V callee-saved GPRs between two `MemState`s. -/
def calleeSavedEq (s1 s2 : MemState) : Prop :=
  s1.rbx = s2.rbx ∧ s1.rbp = s2.rbp ∧ s1.r12 = s2.r12 ∧
  s1.r13 = s2.r13 ∧ s1.r14 = s2.r14 ∧ s1.r15 = s2.r15

private theorem calleeSavedEq_refl (s : MemState) : calleeSavedEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem calleeSavedEq_trans {s1 s2 s3 : MemState}
    (h1 : calleeSavedEq s1 s2) (h2 : calleeSavedEq s2 s3) : calleeSavedEq s1 s3 :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1, h1.2.2.2.2.2.trans h2.2.2.2.2.2⟩

private theorem setReg64_callee_saved (st : MemState) (r : Reg) (v : BitVec 64)
    (h : !isCalleeSavedReg r = true) : calleeSavedEq st (setReg64 st r v) := by
  cases r <;> first | exact calleeSavedEq_refl st | (simp [isCalleeSavedReg] at h)

private theorem setReg32_callee_saved (st : MemState) (r : Reg) (v : BitVec 32)
    (h : !isCalleeSavedReg r = true) : calleeSavedEq st (setReg32 st r v) :=
  setReg64_callee_saved st r _ h

private theorem setReg16_callee_saved (st : MemState) (r : Reg) (v : BitVec 16)
    (h : !isCalleeSavedReg r = true) : calleeSavedEq st (setReg16 st r v) :=
  setReg64_callee_saved st r _ h

private theorem setReg8_callee_saved (st : MemState) (r : Reg8) (v : BitVec 8)
    (h : !isCalleeSavedReg8 r = true) : calleeSavedEq st (setReg8 st r v) := by
  cases r with
  | lo reg => exact setReg64_callee_saved st reg _ h
  | hi reg => exact setReg64_callee_saved st reg _ h

private theorem readMem8_callee_saved (st : MemState) (a : BitVec 64) :
    calleeSavedEq st (readMem8Checked st a).2 := by
  unfold readMem8Checked; cases st.stackAlloc <;> exact calleeSavedEq_refl st

private theorem readMem16_callee_saved (st : MemState) (a : BitVec 64) :
    calleeSavedEq st (readMem16Checked st a).2 := by
  unfold readMem16Checked; cases st.stackAlloc <;> exact calleeSavedEq_refl st

private theorem readMem32_callee_saved (st : MemState) (a : BitVec 64) :
    calleeSavedEq st (readMem32Checked st a).2 := by
  unfold readMem32Checked; cases st.stackAlloc <;> exact calleeSavedEq_refl st

private theorem readMem64_callee_saved (st : MemState) (a : BitVec 64) :
    calleeSavedEq st (readMem64Checked st a).2 := by
  unfold readMem64Checked; cases st.stackAlloc <;> exact calleeSavedEq_refl st

private theorem writeMem8_callee_saved (st : MemState) (a : BitVec 64) (v : BitVec 8) :
    calleeSavedEq st (writeMem8Checked st a v) := by
  unfold writeMem8Checked; cases st.stackAlloc <;> exact calleeSavedEq_refl st

private theorem writeMem16_callee_saved (st : MemState) (a : BitVec 64) (v : BitVec 16) :
    calleeSavedEq st (writeMem16Checked st a v) := by
  unfold writeMem16Checked; cases st.stackAlloc <;> exact calleeSavedEq_refl st

private theorem writeMem32_callee_saved (st : MemState) (a : BitVec 64) (v : BitVec 32) :
    calleeSavedEq st (writeMem32Checked st a v) := by
  unfold writeMem32Checked; cases st.stackAlloc <;> exact calleeSavedEq_refl st

private theorem writeMem64_callee_saved (st : MemState) (a : BitVec 64) (v : BitVec 64) :
    calleeSavedEq st (writeMem64Checked st a v) := by
  unfold writeMem64Checked; cases st.stackAlloc <;> exact calleeSavedEq_refl st

private theorem execMemInstr_aluRI_callee_saved (st st' : MemState)
    (sz : OpSize) (op : AluOp) (dst : Reg) (imm : BitVec 64)
    (hcs : instrPreservesCalleeSaved (.aluRI sz op dst imm) = true)
    (h : execMemInstr st (.aluRI sz op dst imm) = some st') : calleeSavedEq st st' := by
  cases sz with
  | w32 =>
      cases op with
      | cmp =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact calleeSavedEq_refl st
      | add | or | and | sub | xor =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact setReg32_callee_saved st dst _ hcs
  | w64 =>
      cases op with
      | cmp =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact calleeSavedEq_refl st
      | sub =>
          cases dst with
          | rsp =>
              simp only [execMemInstr] at h
              split at h
              · cases h; exact calleeSavedEq_refl st
              · cases h; exact calleeSavedEq_refl st
          | rax | rcx | rdx | rbx | rbp | rsi | rdi
          | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15 =>
              simp only [execMemInstr, Option.some.injEq] at h; subst h
              exact setReg64_callee_saved st _ _ hcs
      | add =>
          cases dst with
          | rsp =>
              simp only [execMemInstr] at h
              split at h
              · cases h; exact calleeSavedEq_refl st
              · cases h; exact calleeSavedEq_refl st
          | rax | rcx | rdx | rbx | rbp | rsi | rdi
          | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15 =>
              simp only [execMemInstr, Option.some.injEq] at h; subst h
              exact setReg64_callee_saved st _ _ hcs
      | or | and | xor =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact setReg64_callee_saved st dst _ hcs

private theorem execMemInstr_aluRR_callee_saved (st st' : MemState)
    (sz : OpSize) (op : AluOp) (dst src : Reg)
    (hcs : instrPreservesCalleeSaved (.aluRR sz op dst src) = true)
    (h : execMemInstr st (.aluRR sz op dst src) = some st') : calleeSavedEq st st' := by
  cases sz with
  | w32 =>
      cases op with
      | cmp =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact calleeSavedEq_refl st
      | xor | sub =>
          simp only [execMemInstr] at h
          cases hEq : X86_64MemSem.regEqb dst src with
          | true => rw [hEq] at h; cases h; exact setReg64_callee_saved st dst _ hcs
          | false => rw [hEq] at h; cases h; exact setReg32_callee_saved st dst _ hcs
      | add | or | and =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact setReg32_callee_saved st dst _ hcs
  | w64 =>
      cases op with
      | cmp =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact calleeSavedEq_refl st
      | xor | sub =>
          simp only [execMemInstr] at h
          cases hEq : X86_64MemSem.regEqb dst src with
          | true => rw [hEq] at h; cases h; exact setReg64_callee_saved st dst _ hcs
          | false => rw [hEq] at h; cases h; exact setReg64_callee_saved st dst _ hcs
      | add | or | and =>
          simp only [execMemInstr, Option.some.injEq] at h; subst h
          exact setReg64_callee_saved st dst _ hcs

private theorem execUnifiedInstr_preserves_callee_saved (st st' : MemState) (ins : X86MemInstr)
    (hcs : instrPreservesCalleeSaved ins = true)
    (h : execUnifiedInstr st ins = some st') : calleeSavedEq st st' := by
  cases ins with
  | push _ =>
      simp only [execUnifiedInstr] at h
      split at h
      · cases h; exact calleeSavedEq_refl st
      · cases h
  | pop dst =>
      simp only [execUnifiedInstr] at h
      split at h
      · cases h
        exact setReg64_callee_saved
          { st with rsp := st.rsp + 8#64, stackAlloc := st.stackAlloc - 8 } dst _ hcs
      · cases h
  | aluRI sz op dst imm =>
      exact execMemInstr_aluRI_callee_saved st st' sz op dst imm hcs h
  | movRR sz dst _ | movImm sz dst _ | movsx8 sz dst _ | movsx16 sz dst _ | lea sz dst _
  | imul2 sz dst _ | imul3 sz dst _ _ | neg sz dst | not sz dst | inc sz dst | dec sz dst =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · exact setReg32_callee_saved st dst _ hcs
      · exact setReg64_callee_saved st dst _ hcs
  | mov8RR dst _ | mov8Imm dst _ | neg8 dst | not8 dst | inc8 dst | dec8 dst =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact setReg8_callee_saved st dst _ hcs
  | movzx8 dst _ | movzx16 dst _ | movsxd dst _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact setReg64_callee_saved st dst _ hcs
  | aluRR sz op dst src =>
      exact execMemInstr_aluRR_callee_saved st st' sz op dst src hcs h
  | alu8RR op dst _ | alu8RI op dst _ =>
      cases op <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals first
        | exact setReg8_callee_saved st dst _ hcs
        | exact calleeSavedEq_refl st
  | testRR sz _ _ | testRI sz _ _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals exact calleeSavedEq_refl st
  | test8RR _ _ | test8RI _ _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact calleeSavedEq_refl st
  | shift sz _ dst _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · exact setReg16_callee_saved st dst _ hcs
      · exact setReg32_callee_saved st dst _ hcs
      · exact setReg64_callee_saved st dst _ hcs
  | cmov sz cc dst _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr] at h
      · cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at h
        · cases h
        · subst h; exact setReg32_callee_saved st dst _ hcs
      · cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at h
        · cases h
        · subst h; exact setReg64_callee_saved st dst _ hcs
  | setcc cc dst =>
      simp only [execUnifiedInstr, execMemInstr] at h
      cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at h
      · cases h
      · subst h; exact setReg8_callee_saved st dst _ hcs
  | load sz dst _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · exact calleeSavedEq_trans (readMem32_callee_saved st _) (setReg32_callee_saved _ dst _ hcs)
      · exact calleeSavedEq_trans (readMem64_callee_saved st _) (setReg64_callee_saved _ dst _ hcs)
  | load16 dst _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact calleeSavedEq_trans (readMem16_callee_saved st _) (setReg16_callee_saved _ dst _ hcs)
  | load8 dst _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact calleeSavedEq_trans (readMem8_callee_saved st _) (setReg8_callee_saved _ dst _ hcs)
  | loadZx8 dst _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact calleeSavedEq_trans (readMem8_callee_saved st _) (setReg64_callee_saved _ dst _ hcs)
  | loadZx16 dst _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact calleeSavedEq_trans (readMem16_callee_saved st _) (setReg64_callee_saved _ dst _ hcs)
  | loadSx8 sz dst _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · exact calleeSavedEq_trans (readMem8_callee_saved st _) (setReg32_callee_saved _ dst _ hcs)
      · exact calleeSavedEq_trans (readMem8_callee_saved st _) (setReg64_callee_saved _ dst _ hcs)
  | loadSx16 sz dst _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · exact calleeSavedEq_trans (readMem16_callee_saved st _) (setReg32_callee_saved _ dst _ hcs)
      · exact calleeSavedEq_trans (readMem16_callee_saved st _) (setReg64_callee_saved _ dst _ hcs)
  | loadSxd dst _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact calleeSavedEq_trans (readMem32_callee_saved st _) (setReg64_callee_saved _ dst _ hcs)
  | store sz _ _ | storeImm sz _ _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · exact writeMem32_callee_saved st _ _
      · exact writeMem64_callee_saved st _ _
  | store16 _ _ | store16Imm _ _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact writeMem16_callee_saved st _ _
  | store8 _ _ | store8Imm _ _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact writeMem8_callee_saved st _ _
  | aluRM sz op dst _ =>
      cases sz <;> cases op <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals first
        | exact calleeSavedEq_trans (readMem32_callee_saved st _) (setReg32_callee_saved _ dst _ hcs)
        | exact calleeSavedEq_trans (readMem64_callee_saved st _) (setReg64_callee_saved _ dst _ hcs)
        | exact readMem32_callee_saved st _
        | exact readMem64_callee_saved st _
  | aluMR sz op _ _ | aluMI sz op _ _ =>
      cases sz <;> cases op <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals first
        | exact calleeSavedEq_trans (readMem32_callee_saved st _) (writeMem32_callee_saved _ _ _)
        | exact calleeSavedEq_trans (readMem64_callee_saved st _) (writeMem64_callee_saved _ _ _)
        | exact readMem32_callee_saved st _
        | exact readMem64_callee_saved st _
  | alu8RM op dst _ =>
      cases op <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals first
        | exact calleeSavedEq_trans (readMem8_callee_saved st _) (setReg8_callee_saved _ dst _ hcs)
        | exact readMem8_callee_saved st _
  | alu8MR op _ _ | alu8MI op _ _ =>
      cases op <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals first
        | exact calleeSavedEq_trans (readMem8_callee_saved st _) (writeMem8_callee_saved _ _ _)
        | exact readMem8_callee_saved st _
  | testMR sz _ _ | testMI sz _ _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · exact readMem32_callee_saved st _
      · exact readMem64_callee_saved st _
  | test8MR _ _ | test8MI _ _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact readMem8_callee_saved st _
  | incM sz _ | decM sz _ | negM sz _ | notM sz _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · exact calleeSavedEq_trans (readMem32_callee_saved st _) (writeMem32_callee_saved _ _ _)
      · exact calleeSavedEq_trans (readMem64_callee_saved st _) (writeMem64_callee_saved _ _ _)
  | inc8M _ | dec8M _ | neg8M _ | not8M _ =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact calleeSavedEq_trans (readMem8_callee_saved st _) (writeMem8_callee_saved _ _ _)
  | imul2M sz dst _ | imul3M sz dst _ _ =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h <;> subst h
      · exact calleeSavedEq_trans (readMem32_callee_saved st _) (setReg32_callee_saved _ dst _ hcs)
      · exact calleeSavedEq_trans (readMem64_callee_saved st _) (setReg64_callee_saved _ dst _ hcs)
  | cmovM sz cc dst ea =>
      cases sz <;> simp only [execUnifiedInstr, execMemInstr] at h
      · cases hc : evalCond cc (readMem32Checked st (X86_64MemSem.evalMemAddr st ea)).2.flags with
        | none => rw [hc] at h; cases h
        | some b =>
            rw [hc] at h; cases h
            exact calleeSavedEq_trans (readMem32_callee_saved st _) (setReg32_callee_saved _ dst _ hcs)
      · cases hc : evalCond cc (readMem64Checked st (X86_64MemSem.evalMemAddr st ea)).2.flags with
        | none => rw [hc] at h; cases h
        | some b =>
            rw [hc] at h; cases h
            exact calleeSavedEq_trans (readMem64_callee_saved st _) (setReg64_callee_saved _ dst _ hcs)
  | setccM cc _ =>
      simp only [execUnifiedInstr, execMemInstr] at h
      cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at h
      · cases h
      · subst h; exact writeMem8_callee_saved st _ _
  | nop | jcc _ _ | jmp _ | ret =>
      simp only [execUnifiedInstr, execMemInstr, Option.some.injEq] at h; subst h
      exact calleeSavedEq_refl st

private theorem execUnifiedLoop_callee_saved_aux (prog : List DecodedMemInstr)
    (hcs : progPreservesCalleeSaved prog = true) (retAddr : BitVec 64) :
    ∀ (fuel pc : Nat) (st : MemState) (post : MemAbiPostState),
      execUnifiedLoop fuel prog pc retAddr st = some post →
      post.rbx = st.rbx ∧ post.rbp = st.rbp ∧ post.r12 = st.r12 ∧
      post.r13 = st.r13 ∧ post.r14 = st.r14 ∧ post.r15 = st.r15 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ f ih =>
      intro pc st post h
      unfold execUnifiedLoop at h
      cases hfind : findInstr prog pc with
      | none => rw [hfind] at h; cases h
      | some di =>
          rw [hfind] at h; dsimp only at h
          have hdi : instrPreservesCalleeSaved di.instr = true :=
            findInstr_all_prop prog (fun d => instrPreservesCalleeSaved d.instr) hcs pc di hfind
          split at h
          · split at h
            · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            · cases h
          · exact ih _ st post h
          · split at h
            · exact ih _ st post h
            · exact ih _ st post h
            · cases h
          · cases hstep : execUnifiedInstr st di.instr with
            | none => rw [hstep] at h; cases h
            | some st' =>
                rw [hstep] at h
                have h1 := execUnifiedInstr_preserves_callee_saved st st' di.instr hdi hstep
                have h2 := ih di.nextPc st' post h
                exact ⟨h2.1.trans h1.1.symm, h2.2.1.trans h1.2.1.symm,
                       h2.2.2.1.trans h1.2.2.1.symm, h2.2.2.2.1.trans h1.2.2.2.1.symm,
                       h2.2.2.2.2.1.trans h1.2.2.2.2.1.symm, h2.2.2.2.2.2.trans h1.2.2.2.2.2.symm⟩

/-- **Callee-Saved & Caller-Frame Preservation (`canonical_abi_preserves_callee_saved_and_frame`)**:
    For every byte image `bs` decoding to `prog` with `progPreservesCalleeSaved prog = true`,
    every `writable`, `fuel`, `init`, and arbitrary `(stackMem0 : Mem)`:
    any clean return preserves caller memory outside `writable`, preserves all 6 System V
    callee-saved registers (`rbx, rbp, r12..r15`), restores `rsp = init.rsp0 + 8#64`, and
    returns to `init.retAddr`. -/
theorem canonical_abi_preserves_callee_saved_and_frame (bs : List UInt8)
    (prog : List DecodedMemInstr)
    (hdec : decodeProgram bs = some prog) (hcs : progPreservesCalleeSaved prog = true)
    (writable : List MemRange) (fuel : Nat) (init : MemAbiInitState) (stackMem0 : Mem)
    (post : MemAbiPostState)
    (h : execUnifiedMemAbi bs writable fuel init stackMem0 = some post) :
    memFramePreserved init.mem0 post.mem writable ∧
    post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
    post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
    post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
    post.rsp = init.rsp0 + 8#64 ∧
    post.retPc = init.retAddr := by
  have hframe := execUnifiedMemAbi_frame_preserved bs writable fuel init stackMem0 post h
  have ⟨hrsp, hret⟩ := canonical_abi_rsp_and_retPc_of_exec bs writable fuel init stackMem0 post h
  unfold execUnifiedMemAbi at h
  rw [hdec] at h
  have hregs := execUnifiedLoop_callee_saved_aux prog hcs init.retAddr fuel 0
    (initMemStateFromAbiWithStack writable stackMem0 init) post h
  exact ⟨hframe, hregs.1, hregs.2.1, hregs.2.2.1, hregs.2.2.2.1,
         hregs.2.2.2.2.1, hregs.2.2.2.2.2, hrsp, hret⟩

/-! ============================================================================
    SECTION 6: Canonical Region Call-Contract View (`NobleRegionMachine` Bridge)
    ============================================================================ -/

/-- Caller-described memory region unifying `NobleRegionMachine.Region` with `X86_64MemSem.MemRange`. -/
structure CanonicalRegion where
  base     : BitVec 64
  size     : BitVec 64
  writable : Bool
  deriving Repr, DecidableEq

/-- Canonical call contract bundling initial registers, explicit non-default `stackMem0 : Mem`,
    and caller-described memory regions. -/
structure CanonicalCallContract where
  init      : MemAbiInitState
  stackMem0 : Mem
  regions   : List CanonicalRegion

/-- Project all readable regions (`readable` = all declared regions) to `MemRange`s. -/
def canonicalReadableRanges (rs : List CanonicalRegion) : List MemRange :=
  rs.map (fun r => (r.base, r.size))

/-- Project writable regions (`r.writable = true`) to `MemRange`s. -/
def canonicalWritableRanges (rs : List CanonicalRegion) : List MemRange :=
  (rs.filter (fun r => r.writable)).map (fun r => (r.base, r.size))

/-- Derive the `MemAbiInitState` with `readable` populated from `c.regions`. -/
def canonicalContractInitState (c : CanonicalCallContract) : MemAbiInitState :=
  { c.init with readable := canonicalReadableRanges c.regions }

/-- Execute `bs` directly under a `CanonicalCallContract` using `execUnifiedMemAbi`. -/
def execCanonicalX86Abi (bs : List UInt8) (fuel : Nat) (c : CanonicalCallContract) :
    Option MemAbiPostState :=
  execUnifiedMemAbi bs (canonicalWritableRanges c.regions) fuel
    (canonicalContractInitState c) c.stackMem0

/-- Every address outside `canonicalWritableRanges c.regions` (including all read-only regions
    disjoint from writable regions) is preserved bit-for-bit across `execCanonicalX86Abi`. -/
theorem canonical_call_contract_readonly_preserved (bs : List UInt8) (fuel : Nat)
    (c : CanonicalCallContract) (post : MemAbiPostState)
    (h : execCanonicalX86Abi bs fuel c = some post) :
    memFramePreserved c.init.mem0 post.mem (canonicalWritableRanges c.regions) :=
  execUnifiedMemAbi_frame_preserved bs (canonicalWritableRanges c.regions) fuel
    (canonicalContractInitState c) c.stackMem0 post h

/-! ============================================================================
    SECTION 7: Canonical SQLite (`stepX86Sql`) Flag & Condition Bridge
    ============================================================================ -/

/-- The 6 condition codes used by `stepX86Sql` (`NobleSqliteBehavioralRefineProof`). -/
inductive SqlCondView where
  | b | ae | e | ne | l | ge
  deriving Repr, DecidableEq

/-- Defined 4-flag architectural bundle matching `stepX86Sql`'s `SqlFlags`. -/
structure SqlFlagsView where
  zf : Bool
  sf : Bool
  of : Bool
  cf : Bool
  deriving Repr, DecidableEq

def sqlCondViewEval (f : SqlFlagsView) : SqlCondView → Bool
  | .b  => f.cf
  | .ae => !f.cf
  | .e  => f.zf
  | .ne => !f.zf
  | .l  => f.sf != f.of
  | .ge => f.sf == f.of

def sqlCondViewToMemCond : SqlCondView → CondCode
  | .b  => .b
  | .ae => .ae
  | .e  => .e
  | .ne => .ne
  | .l  => .l
  | .ge => .ge

def sqlFlagsViewToMemFlags (f : SqlFlagsView) : Flags :=
  { zf := some f.zf, sf := some f.sf, of := some f.of, cf := some f.cf }

def canonicalSqlPow63 : Nat := 2 ^ 63
def canonicalSqlPow64 : Nat := 2 ^ 64

def sqlCmpFlags64View (a b : UInt64) : SqlFlagsView :=
  let d := a - b
  let ma := decide (canonicalSqlPow63 ≤ a.toNat)
  let mb := decide (canonicalSqlPow63 ≤ b.toNat)
  let md := decide (canonicalSqlPow63 ≤ d.toNat)
  { zf := d == 0
    sf := md
    of := (ma != mb) && (ma != md)
    cf := decide (a.toNat < b.toNat) }

def sqlAddFlags64View (a b : UInt64) : SqlFlagsView :=
  let s := a + b
  let ma := decide (canonicalSqlPow63 ≤ a.toNat)
  let mb := decide (canonicalSqlPow63 ≤ b.toNat)
  let ms := decide (canonicalSqlPow63 ≤ s.toNat)
  { zf := s == 0
    sf := ms
    of := (ma == mb) && (ms != ma)
    cf := decide (canonicalSqlPow64 ≤ a.toNat + b.toNat) }

def sqlLogicFlags64View (r : UInt64) : SqlFlagsView :=
  { zf := r == 0
    sf := decide (canonicalSqlPow63 ≤ r.toNat)
    of := false
    cf := false }

private theorem bv64_msb_eq_pow63 (x : BitVec 64) :
    x.msb = decide (canonicalSqlPow63 ≤ x.toNat) := by
  rw [BitVec.msb_eq_decide]
  rfl

private theorem uint64_beq_zero_eq_bv (x : UInt64) :
    (x == 0) = (x.toBitVec == 0#64) := by
  cases x with | ofBitVec _ => rfl

private theorem uint64_sub_toBitVec (a b : UInt64) :
    (a - b).toBitVec = a.toBitVec - b.toBitVec := by
  cases a; cases b; rfl

private theorem uint64_add_toBitVec (a b : UInt64) :
    (a + b).toBitVec = a.toBitVec + b.toBitVec := by
  cases a; cases b; rfl

/-- Exact condition-evaluation equivalence between `SqlCondView` and `X86_64MemSem.evalCond`. -/
theorem canonical_sql_evalCond_eq_x86MemSem (f : SqlFlagsView) (c : SqlCondView) :
    evalCond (sqlCondViewToMemCond c) (sqlFlagsViewToMemFlags f) = some (sqlCondViewEval f c) := by
  cases c <;> rfl

/-- Universal `cmp`/`sub` 64-bit flag equivalence across all `2^128` `(a, b) : UInt64 × UInt64`. -/
theorem canonical_sql_cmpFlags64_eq_x86MemSem (a b : UInt64) :
    sqlFlagsViewToMemFlags (sqlCmpFlags64View a b) = subFlags a.toBitVec b.toBitVec := by
  unfold sqlFlagsViewToMemFlags sqlCmpFlags64View subFlags
  dsimp only
  have hsub := uint64_sub_toBitVec a b
  have hzf : (a - b == 0) = (a.toBitVec - b.toBitVec == 0#64) := by
    rw [uint64_beq_zero_eq_bv, hsub]
  have hma : a.toBitVec.msb = decide (canonicalSqlPow63 ≤ a.toNat) := bv64_msb_eq_pow63 a.toBitVec
  have hmb : b.toBitVec.msb = decide (canonicalSqlPow63 ≤ b.toNat) := bv64_msb_eq_pow63 b.toBitVec
  have hmd : (a.toBitVec - b.toBitVec).msb = decide (canonicalSqlPow63 ≤ (a - b).toNat) := by
    rw [← hsub]; exact bv64_msb_eq_pow63 (a - b).toBitVec
  have hcf : decide (a.toNat < b.toNat) = BitVec.ult a.toBitVec b.toBitVec := by
    simp only [BitVec.ult, UInt64.toNat]
  rw [hzf, hma, hmb, hmd, hcf]
  congr 1
  exact congrArg some (by
    cases decide (canonicalSqlPow63 ≤ a.toNat) <;>
    cases decide (canonicalSqlPow63 ≤ b.toNat) <;>
    cases decide (canonicalSqlPow63 ≤ (a - b).toNat) <;> rfl)

/-- Universal `add` 64-bit flag equivalence across all `2^128` `(a, b) : UInt64 × UInt64`. -/
theorem canonical_sql_addFlags64_eq_x86MemSem (a b : UInt64) :
    sqlFlagsViewToMemFlags (sqlAddFlags64View a b) = addFlags a.toBitVec b.toBitVec := by
  unfold sqlFlagsViewToMemFlags sqlAddFlags64View addFlags
  dsimp only
  have hadd := uint64_add_toBitVec a b
  have hzf : (a + b == 0) = (a.toBitVec + b.toBitVec == 0#64) := by
    rw [uint64_beq_zero_eq_bv, hadd]
  have hma : a.toBitVec.msb = decide (canonicalSqlPow63 ≤ a.toNat) := bv64_msb_eq_pow63 a.toBitVec
  have hmb : b.toBitVec.msb = decide (canonicalSqlPow63 ≤ b.toNat) := bv64_msb_eq_pow63 b.toBitVec
  have hms : (a.toBitVec + b.toBitVec).msb = decide (canonicalSqlPow63 ≤ (a + b).toNat) := by
    rw [← hadd]; exact bv64_msb_eq_pow63 (a + b).toBitVec
  have hcf : decide (canonicalSqlPow64 ≤ a.toNat + b.toNat) =
      BitVec.ult (a.toBitVec + b.toBitVec) a.toBitVec := by
    simp only [BitVec.ult, BitVec.toNat_add, UInt64.toNat]
    have ha : a.toBitVec.toNat < 2 ^ 64 := a.toBitVec.isLt
    have hb : b.toBitVec.toNat < 2 ^ 64 := b.toBitVec.isLt
    have hp : canonicalSqlPow64 = 2 ^ 64 := rfl
    rw [hp]
    by_cases hge : 2 ^ 64 ≤ a.toBitVec.toNat + b.toBitVec.toNat
    · have hlt : (a.toBitVec.toNat + b.toBitVec.toNat) % 2 ^ 64 < a.toBitVec.toNat := by omega
      rw [decide_eq_true hge, decide_eq_true hlt]
    · have hnlt : ¬ ((a.toBitVec.toNat + b.toBitVec.toNat) % 2 ^ 64 < a.toBitVec.toNat) := by omega
      rw [decide_eq_false hge, decide_eq_false hnlt]
  rw [hzf, hma, hmb, hms, hcf]

/-- Universal bitwise logical 64-bit flag equivalence across all `2^64` values of `r : UInt64`. -/
theorem canonical_sql_logicFlags64_eq_x86MemSem (r : UInt64) :
    sqlFlagsViewToMemFlags (sqlLogicFlags64View r) = logicFlags r.toBitVec := by
  unfold sqlFlagsViewToMemFlags sqlLogicFlags64View logicFlags
  dsimp only
  rw [uint64_beq_zero_eq_bv, bv64_msb_eq_pow63 r.toBitVec]
  rfl

/-! ============================================================================
    SECTION 8: Positive Witness & Fail-Closed Negative Controls
    ============================================================================ -/

/-- Concrete leaf x86-64 machine-code witness: `lea rax, [rdi + rsi]; ret` (`48 8D 04 37 C3`). -/
def leafAddX86Bytes : List UInt8 := [0x48, 0x8D, 0x04, 0x37, 0xC3]

private theorem leafAdd_decode_eq :
    decodeProgram leafAddX86Bytes =
      some [⟨0, 4, .lea .w64 .rax ⟨some .rdi, some (.rsi, 0), none⟩⟩, ⟨4, 5, .ret⟩] := rfl

/-- Positive witness: `lea rax, [rdi + rsi]; ret` satisfies `progNoPushPop`,
    `progPreservesCalleeSaved`, agrees with `X86_64MemSem.execX86MemAbiWithStack`, returns
    `init.rdi + init.rsi`, preserves all 6 callee-saved GPRs and caller memory, and restores
    `rsp = init.rsp0 + 8#64` for ALL `writable`, `init`, and arbitrary `(stackMem0 : Mem)`. -/
theorem pos_canonical_abi_leaf_add_verified (writable : List MemRange)
    (init : MemAbiInitState) (stackMem0 : Mem) :
    ∃ post,
      execUnifiedMemAbi leafAddX86Bytes writable 8 init stackMem0 = some post ∧
      (execX86MemAbiWithStack leafAddX86Bytes writable 8 stackMem0 init).map Prod.fst = some post ∧
      post.rax = init.rdi + init.rsi ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr := by
  have hno : progNoPushPop
      [⟨0, 4, .lea .w64 .rax ⟨some .rdi, some (.rsi, 0), none⟩⟩, ⟨4, 5, .ret⟩] = true := rfl
  have hcs : progPreservesCalleeSaved
      [⟨0, 4, .lea .w64 .rax ⟨some .rdi, some (.rsi, 0), none⟩⟩, ⟨4, 5, .ret⟩] = true := rfl
  have hsim := canonical_abi_agrees_with_execMemInstr leafAddX86Bytes _
    leafAdd_decode_eq hno writable 8 init stackMem0
  have hex : ∃ post, execUnifiedMemAbi leafAddX86Bytes writable 8 init stackMem0 = some post ∧
      post.rax = init.rdi + init.rsi := by
    refine ⟨{ rax := init.rdi + init.rsi, rbx := init.rbx0, rbp := init.rbp0,
              r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
              rsp := init.rsp0 + 8#64, retPc := init.retAddr,
              flags := { zf := init.zf0, sf := init.sf0, of := init.of0, cf := init.cf0 },
              mem := init.mem0 }, ?_, rfl⟩
    unfold execUnifiedMemAbi
    rw [leafAdd_decode_eq]
    simp only [execUnifiedLoop, findInstr, execUnifiedInstr, execMemInstr,
      initMemStateFromAbiWithStack, X86_64MemSem.initMemStateFromAbi,
      X86_64MemSem.evalMemAddr, getReg64, setReg64, List.isEmpty]
    rfl
  rcases hex with ⟨post, hU, hRax⟩
  have hPres := canonical_abi_preserves_callee_saved_and_frame leafAddX86Bytes _
    leafAdd_decode_eq hcs writable 8 init stackMem0 post hU
  exact ⟨post, hU, hsim.symm.trans hU, hRax, hPres.1,
         hPres.2.1, hPres.2.2.1, hPres.2.2.2.1, hPres.2.2.2.2.1,
         hPres.2.2.2.2.2.1, hPres.2.2.2.2.2.2.1, hPres.2.2.2.2.2.2.2.1, hPres.2.2.2.2.2.2.2.2⟩

/-- Negative control 1: concrete x86-64 image `add rbx, 1; ret` (`48 83 C3 01 C3`)
    that unconditionally clobbers callee-saved register `rbx`. -/
def clobberRbxX86Bytes : List UInt8 := [0x48, 0x83, 0xC3, 0x01, 0xC3]

private theorem clobberRbx_decode_eq :
    decodeProgram clobberRbxX86Bytes =
      some [⟨0, 4, .aluRI .w64 .add .rbx 1#64⟩, ⟨4, 5, .ret⟩] := rfl

/-- **Negative Control (`neg_canonical_abi_clobber_refuted`)**:
    `add rbx, 1; ret` is statically rejected by `progPreservesCalleeSaved` (`= some false`) AND
    provably mutates `rbx` (`post.rbx ≠ init.rbx0`) for ALL `writable`, `init`, and `stackMem0`. -/
theorem neg_canonical_abi_clobber_refuted (writable : List MemRange)
    (init : MemAbiInitState) (stackMem0 : Mem) :
    (decodeProgram clobberRbxX86Bytes).map progPreservesCalleeSaved = some false ∧
    ∃ post,
      execUnifiedMemAbi clobberRbxX86Bytes writable 8 init stackMem0 = some post ∧
      post.rbx ≠ init.rbx0 := by
  refine ⟨by rw [clobberRbx_decode_eq]; rfl, ?_⟩
  refine ⟨{ rax := init.rax0, rbx := init.rbx0 + 1#64, rbp := init.rbp0,
            r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
            rsp := init.rsp0 + 8#64, retPc := init.retAddr,
            flags := addFlags init.rbx0 1#64, mem := init.mem0 }, ?_, ?_⟩
  · unfold execUnifiedMemAbi
    rw [clobberRbx_decode_eq]
    simp only [execUnifiedLoop, findInstr, execUnifiedInstr, execMemInstr,
      initMemStateFromAbiWithStack, X86_64MemSem.initMemStateFromAbi,
      X86_64MemSem.aluEval, getReg64, setReg64, List.isEmpty]
    rfl
  · intro hEq
    have hNat := congrArg BitVec.toNat hEq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hNat
    have hLt := init.rbx0.isLt
    omega

/-- Negative control 2: concrete x86-64 image `sub rsp, 16; ret` (`48 83 EC 10 C3`)
    that leaves an unbalanced 16-byte stack pointer drift before `ret`. -/
def rspDriftX86Bytes : List UInt8 := [0x48, 0x83, 0xEC, 0x10, 0xC3]

private theorem rspDrift_decode_eq :
    decodeProgram rspDriftX86Bytes =
      some [⟨0, 4, .aluRI .w64 .sub .rsp 16#64⟩, ⟨4, 5, .ret⟩] := rfl

/-- **Negative Control (`neg_canonical_abi_rsp_drift_refuted`)**:
    `sub rsp, 16; ret` decodes cleanly, yet `execUnifiedMemAbi` fails closed (`= none`)
    for EVERY `writable`, EVERY `fuel`, EVERY `init`, and EVERY arbitrary `(stackMem0 : Mem)`. -/
theorem neg_canonical_abi_rsp_drift_refuted (writable : List MemRange)
    (fuel : Nat) (init : MemAbiInitState) (stackMem0 : Mem) :
    (decodeProgram rspDriftX86Bytes).isSome = true ∧
    execUnifiedMemAbi rspDriftX86Bytes writable fuel init stackMem0 = none := by
  refine ⟨by rw [rspDrift_decode_eq]; rfl, ?_⟩
  unfold execUnifiedMemAbi
  rw [rspDrift_decode_eq]
  cases fuel with
  | zero => rfl
  | succ f1 =>
      cases f1 with
      | zero =>
          simp only [execUnifiedLoop, findInstr, execUnifiedInstr, execMemInstr,
            initMemStateFromAbiWithStack, X86_64MemSem.initMemStateFromAbi,
            X86_64MemSem.aluEval, List.isEmpty]
          rfl
      | succ f2 =>
          simp only [execUnifiedLoop, findInstr, execUnifiedInstr, execMemInstr,
            initMemStateFromAbiWithStack, X86_64MemSem.initMemStateFromAbi,
            X86_64MemSem.aluEval, List.isEmpty]
          rfl

end NobleCanonicalX86Sem

#print axioms NobleCanonicalX86Sem.execUnifiedLoopWithPeak_fst_eq_loop
#print axioms NobleCanonicalX86Sem.execUnifiedMemAbiWithPeak_fst_eq
#print axioms NobleCanonicalX86Sem.execUnifiedMemAbi_fuel_mono
#print axioms NobleCanonicalX86Sem.execUnifiedMemAbi_frame_preserved
#print axioms NobleCanonicalX86Sem.execUnifiedInstr_eq_execMemInstr_of_non_push_pop
#print axioms NobleCanonicalX86Sem.execUnifiedLoop_eq_execMemLoop_of_no_push_pop
#print axioms NobleCanonicalX86Sem.canonical_abi_agrees_with_execMemInstr
#print axioms NobleCanonicalX86Sem.canonical_abi_leaf_stack_invariant
#print axioms NobleCanonicalX86Sem.canonical_abi_rsp_and_retPc_of_exec
#print axioms NobleCanonicalX86Sem.canonical_abi_preserves_callee_saved_and_frame
#print axioms NobleCanonicalX86Sem.canonical_call_contract_readonly_preserved
#print axioms NobleCanonicalX86Sem.canonical_sql_evalCond_eq_x86MemSem
#print axioms NobleCanonicalX86Sem.canonical_sql_cmpFlags64_eq_x86MemSem
#print axioms NobleCanonicalX86Sem.canonical_sql_addFlags64_eq_x86MemSem
#print axioms NobleCanonicalX86Sem.canonical_sql_logicFlags64_eq_x86MemSem
#print axioms NobleCanonicalX86Sem.pos_canonical_abi_leaf_add_verified
#print axioms NobleCanonicalX86Sem.neg_canonical_abi_clobber_refuted
#print axioms NobleCanonicalX86Sem.neg_canonical_abi_rsp_drift_refuted
